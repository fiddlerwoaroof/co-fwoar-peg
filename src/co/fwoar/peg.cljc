(ns co.fwoar.peg
  "A small parsing expression grammar: patterns written as data, matched at an
  index of a string. For what a regular expression is used for where one is
  wanted that reads the same on the JVM and in JavaScript, can be read by a
  person, and can count (a rule may name itself: balanced brackets).

  A grammar is a map of rule name -> expression. An expression is

    \"abc\"               the text itself
    :name               the rule of that name; or one of the built-ins
                        :any (one character) and :end (the end of the text)
    [:cat e ...]        each in turn
    [:alt e ...]        the first that matches (ordered: no ambiguity)
    [:* e] [:+ e] [:? e] zero or more, one or more, at most one (greedy, and
                        never given back: a PEG does not backtrack into a
                        repetition)
    [:repeat e n m]     from n to m times (m nil: any number)
    [:& e] [:! e]       e matches here / does not match here; nothing is consumed
    [:in x ...]         one character that is among those of a string x, or in a
                        range [from to]:  [:in \"_-\" [\"a\" \"z\"] [\"0\" \"9\"]]
    [:not-in x ...]     one character that is not
    [:ci \"abc\"]         the text, whatever its case (ASCII)
    [:as k e]           e, its text kept under k in the captures

  A text is matched in UTF-16 units, as both hosts index a string.

    (def g (peg/grammar {:word [:+ [:in [\"a\" \"z\"]]]
                         :pair [:cat [:as :k :word] \"=\" [:as :v :word]]}))
    (peg/match g :pair \"a=b;\")    ;=> {:end 3 :caps {:k \"a\" :v \"b\"}}
    (peg/match g :pair \"x a=b\" 2) ;=> {:end 5 :caps {:k \"a\" :v \"b\"}}
    (peg/find g :pair \"x a=b\")    ;=> {:start 2 :end 5 :caps {...}}
    (peg/replace g :pair \"a=b c=d\" (fn [{:keys [caps]}] (:v caps)))  ;=> \"b d\"

  `grammar` checks what it is given (`check`): a rule that is not there, an
  expression that is not one, and a rule that could call itself without having
  consumed anything — which would never return."
  (:refer-clojure :exclude [find replace])
  (:require [clojure.string :as str]))

;; ------------------------------------------------------------------ characters

(defn- code
  "The UTF-16 unit at index i."
  [s i]
  #?(:clj (int (.charAt ^String s (int i))) :cljs (.charCodeAt s i)))

(defn- len
  "How many UTF-16 units a text holds."
  [s]
  #?(:clj (.length ^String s) :cljs (.-length s)))

(defn- starts?
  "Does `s` hold the text `lit` at index i?"
  [s lit i]
  #?(:clj (.startsWith ^String s ^String lit (int i)) :cljs (.startsWith s lit i)))

(defn- class-test
  "Items of [:in ...] -> a predicate of a character's code."
  [items]
  (let [singles (set (for [it items :when (string? it) k (range (count it))] (code it k)))
        ranges  (vec (for [it items :when (vector? it)] [(code (first it) 0) (code (second it) 0)]))]
    (fn [c]
      (or (contains? singles c)
          (loop [rs ranges]
            (if-let [[a b] (first rs)]
              (if (<= a c b) true (recur (rest rs)))
              false))))))

;; -------------------------------------------------------------------- checking

(def ^:private operators
  "Operator -> how many arguments it takes ([min max]; max nil: any number)."
  {:cat [0 nil] :alt [1 nil] :* [1 1] :+ [1 1] :? [1 1] :repeat [2 3] :& [1 1] :! [1 1]
   :in [1 nil] :not-in [1 nil] :ci [1 1] :as [2 2]})

(def ^:private built-in #{:any :end})

(defn- sub-expressions
  "The expressions an expression is made of."
  [e]
  (if (vector? e)
    (case (first e)
      (:cat :alt) (rest e)
      (:* :+ :? :& :! :repeat) [(second e)]
      :as [(nth e 2 nil)]
      [])
    []))

(defn- class-item? [x]
  (or (and (string? x) (pos? (count x)))
      (and (vector? x) (= 2 (count x)) (every? #(and (string? %) (= 1 (count %))) x))))

(defn- malformed
  "What is wrong with one expression (not its parts), or nil."
  [e]
  (cond
    (string? e) nil
    (keyword? e) nil
    (not (vector? e)) (str "not an expression: " (pr-str e))
    (not (contains? operators (first e))) (str "no operator " (pr-str (first e)) " in " (pr-str e))
    :else
    (let [[op & args] e
          [lo hi] (operators op)
          n (count args)]
      (cond
        (or (< n lo) (and hi (> n hi))) (str (pr-str op) " takes " lo (cond (nil? hi) " or more" (not= lo hi) (str " to " hi) :else "")
                                             " argument(s): " (pr-str e))
        (and (#{:in :not-in} op) (not (every? class-item? args)))
        (str (pr-str op) " takes strings of characters and [from to] ranges: " (pr-str e))
        (and (= :ci op) (not (string? (first args)))) (str ":ci takes a text: " (pr-str e))
        (and (= :repeat op) (not (and (nat-int? (nth args 1)) (or (nil? (nth args 2 nil)) (nat-int? (nth args 2))))))
        (str ":repeat takes an expression, a least and a most (or nil): " (pr-str e))
        (and (= :as op) (not (keyword? (first args)))) (str ":as takes a keyword and an expression: " (pr-str e))))))

(defn- nullable?
  "Can the expression match without consuming anything? `rules` says which rules can."
  [rules e]
  (cond
    (string? e) (zero? (count e))
    (keyword? e) (case e :any false :end true (boolean (get rules e)))
    :else
    (case (first e)
      :cat (every? #(nullable? rules %) (rest e))
      :alt (boolean (some #(nullable? rules %) (rest e)))
      (:* :? :& :!) true
      :+ (nullable? rules (second e))
      :repeat (or (zero? (nth e 2)) (nullable? rules (second e)))
      (:in :not-in) false
      :ci (zero? (count (second e)))
      :as (nullable? rules (nth e 2)))))

(defn- first-rules
  "The rules an expression may call before it has consumed anything."
  [nullable e]
  (cond
    (string? e) #{}
    (keyword? e) (if (built-in e) #{} #{e})
    :else
    (case (first e)
      :cat (loop [es (rest e) found #{}]
             (if-let [x (first es)]
               (let [found (into found (first-rules nullable x))]
                 (if (nullable? nullable x) (recur (rest es) found) found))
               found))
      :alt (into #{} (mapcat #(first-rules nullable %)) (rest e))
      (:* :+ :? :& :! :repeat) (first-rules nullable (second e))
      :as (first-rules nullable (nth e 2))
      #{})))

(defn check
  "What is wrong with a grammar (a map of rule name -> expression) ->
  [{:rule name :message text} ...], empty when it is sound."
  [rules]
  (let [all (fn all [e] (cons e (mapcat all (sub-expressions e))))
        formed (vec (for [[r e] rules
                          x (all e)
                          :let [m (or (malformed x)
                                      (when (and (keyword? x) (not (built-in x)) (not (contains? rules x)))
                                        (str "no rule " (pr-str x))))]
                          :when m]
                      {:rule r :message m}))]
    (if (seq formed)
      formed
      ;; which rules can match nothing: the least set closed under the definitions
      (let [nullable (loop [known {}]
                       (let [more (into {} (for [[r e] rules] [r (nullable? known e)]))]
                         (if (= more known) known (recur more))))
            calls    (into {} (for [[r e] rules] [r (first-rules nullable e)]))
            reaches  (fn [r]
                       (loop [seen #{} todo (vec (calls r))]
                         (if-let [x (peek todo)]
                           (if (seen x) (recur seen (pop todo)) (recur (conj seen x) (into (pop todo) (calls x))))
                           seen)))]
        (vec (for [r (keys rules) :when (contains? (reaches r) r)]
               {:rule r :message (str (pr-str r) " can call itself before consuming anything (left recursion): it would never return")}))))))

;; ------------------------------------------------------------------- compiling
;;
;; An expression becomes a function (fn [s i log]) -> the index after what it
;; matched, or nil. Captures are not threaded through: `log` is a volatile
;; holding a vector of [k start end], added to as an [:as …] matches, and put
;; back as it was by whatever goes on after a failure (an alternative, a
;; repetition, a lookahead). So a step that keeps nothing allocates nothing.

(defn- class-fn
  "Items of [:in ...] -> a predicate of a character's code, a table for ASCII."
  [items]
  (let [in?   (class-test items)
        ascii #?(:clj (boolean-array (map in? (range 128))) :cljs (to-array (map in? (range 128))))]
    (fn [c] (if (< c 128) #?(:clj (aget ^booleans ascii (int c)) :cljs (aget ascii c)) (in? c)))))

(defn- one-character
  "An expression that matches exactly one character whenever it matches (:any, a
  class, a text of one character, a choice among these, a rule that is one of
  them) -> a predicate of a character's code; nil for any other. `source` is
  the grammar's rules."
  [source e]
  (cond
    (and (string? e) (= 1 (count e))) (let [c (code e 0)] (fn [x] (== x c)))
    (= :any e) (fn [_] true)
    (keyword? e) (when (contains? source e) (one-character source (get source e)))
    (vector? e) (case (first e)
                  :in (class-fn (rest e))
                  :not-in (let [in? (class-fn (rest e))] (fn [x] (not (in? x))))
                  :alt (let [ps (map #(one-character source %) (rest e))]
                         (when (every? some? ps)
                           (let [ps (object-array ps) n (alength ^objects ps)]
                             (fn [x] (loop [k 0] (cond (>= k n) false
                                                       ((aget ^objects ps k) x) true
                                                       :else (recur (inc k))))))))
                  nil)
    :else nil))

(defn- compile-expression [source rules e]
  (cond
    (string? e)
    (let [n (count e)]
      (if (zero? n)
        (fn [_ i _] i)
        (fn [s i _] (when (starts? s e i) (+ i n)))))

    (keyword? e)
    (case e
      :any (fn [s i _] (when (< i (len s)) (inc i)))
      :end (fn [s i _] (when (>= i (len s)) i))
      ;; a rule is looked up when it is first called: it may be the one being compiled
      (let [f (volatile! nil)]
        (fn [s i log]
          ((or @f (vreset! f (get @rules e))) s i log))))

    :else
    (let [[op & args] e
          sub (fn [x] (compile-expression source rules x))]
      (case op
        :cat (let [fs (mapv sub args) n (count fs)]
               (case n
                 0 (fn [_ i _] i)
                 1 (first fs)
                 2 (let [a (nth fs 0) b (nth fs 1)]
                     (fn [s i log] (when-let [j (a s i log)] (b s j log))))
                 (let [fs (object-array fs)]
                   (fn [s i log]
                     (loop [k 0 i i]
                       (if (< k n)
                         (when-let [j ((aget ^objects fs k) s i log)] (recur (inc k) j))
                         i))))))
        :alt (let [fs (object-array (map sub args)) n (alength ^objects fs)]
               (fn [s i log]
                 (let [mark @log]
                   (loop [k 0]
                     (when (< k n)
                       (or ((aget ^objects fs k) s i log)
                           ;; what a failed alternative kept is put back
                           (do (when-not (identical? mark @log) (vreset! log mark))
                               (recur (inc k)))))))))
        (:* :+ :? :repeat)
        (let [f  (sub (first args))
              lo (case op :* 0 :+ 1 :? 0 :repeat (nth args 1))
              hi (case op :* nil :+ nil :? 1 :repeat (nth args 2 nil))
              one? (one-character source (first args))]
          (if one?
            ;; a run of single characters: counted where it stands, nothing kept
            (fn [s i _]
              (let [n    (len s)
                    stop (if (and hi (< (+ i hi) n)) (+ i hi) n)
                    j    (loop [j i] (if (and (< j stop) (one? (code s j))) (recur (inc j)) j))]
                (when (>= (- j i) lo) j)))
          (fn [s i log]
            (loop [n 0 i i]
              (let [mark @log
                    j    (when (or (nil? hi) (< n hi)) (f s i log))]
                (cond
                  ;; no more: what a failed try kept is put back
                  (nil? j) (do (when-not (identical? mark @log) (vreset! log mark)) (when (>= n lo) i))
                  ;; one that consumed nothing would match for ever
                  (and (= j i) (>= n lo)) i
                  :else (recur (inc n) j)))))))
        :& (let [f (sub (first args))]
             (fn [s i log] (let [mark @log j (f s i log)] (vreset! log mark) (when j i))))
        :! (let [f (sub (first args))]
             (fn [s i log] (let [mark @log j (f s i log)] (vreset! log mark) (when-not j i))))
        :in (let [in? (class-fn args)]
              (fn [s i _] (when (and (< i (len s)) (in? (code s i))) (inc i))))
        :not-in (let [in? (class-fn args)]
                  (fn [s i _] (when (and (< i (len s)) (not (in? (code s i)))) (inc i))))
        :ci (let [lit (str/lower-case (first args)) n (count lit)]
              (fn [s i _]
                (when (and (<= (+ i n) (len s)) (= lit (str/lower-case (subs s i (+ i n)))))
                  (+ i n))))
        :as (let [k (first args) f (sub (second args))]
              (fn [s i log]
                (when-let [j (f s i log)]
                  (vswap! log conj [k i j])
                  j)))))))

;; ---------------------------------------------------------------- beginnings
;;
;; What a rule can begin with is known from its expression, so a place where it
;; cannot match is passed over without running it: most lines are not headings,
;; most characters begin no link. A beginning is {:null? (the expression can
;; match without consuming anything) :ascii #{the ASCII codes it can begin with}
;; :hi? (it can begin with a character beyond ASCII)} — never less than the
;; truth, so nothing that would match is passed over.

(def ^:private nothing {:null? false :ascii #{} :hi? false})

(defn- beginning
  "What an expression can begin with; `known` says what each rule can."
  [known e]
  (cond
    (string? e) (if (zero? (count e))
                  (assoc nothing :null? true)
                  (let [c (code e 0)]
                    (if (< c 128) (assoc nothing :ascii #{c}) (assoc nothing :hi? true))))
    (keyword? e) (case e
                   :any {:null? false :ascii (set (range 128)) :hi? true}
                   :end (assoc nothing :null? true)
                   (get known e nothing))
    :else
    (let [args (rest e)
          either (fn [a b] {:null? (or (:null? a) (:null? b))
                            :ascii (into (:ascii a) (:ascii b))
                            :hi? (or (:hi? a) (:hi? b))})]
      (case (first e)
        ;; each in turn, as far as the first that must consume something
        :cat (loop [es args so-far (assoc nothing :null? true)]
               (if-let [x (first es)]
                 (let [b (beginning known x)
                       so-far (either so-far b)]
                   (if (:null? b) (recur (rest es) so-far) (assoc so-far :null? false)))
                 so-far))
        :alt (reduce either nothing (map #(beginning known %) args))
        (:* :?) (assoc (beginning known (first args)) :null? true)
        :+ (beginning known (first args))
        :repeat (cond-> (beginning known (first args)) (zero? (nth args 1)) (assoc :null? true))
        ;; a look consumes nothing: what follows it says what is begun with
        (:& :!) (assoc nothing :null? true)
        :in (let [in? (class-test args)]
              {:null? false :ascii (set (filter in? (range 128)))
               :hi? (boolean (some (fn [it] (if (string? it)
                                              (some #(>= (code it %) 128) (range (count it)))
                                              (>= (code (second it) 0) 128)))
                                   args))})
        :not-in (let [in? (class-test args)]
                  {:null? false :ascii (set (remove in? (range 128))) :hi? true})
        ;; (a character beyond ASCII may be an ASCII letter in lower case: the Kelvin sign)
        :ci (let [lit (first args)]
              (if (zero? (count lit))
                (assoc nothing :null? true)
                {:null? false :hi? true
                 :ascii (set (for [c [(str/lower-case (subs lit 0 1)) (str/upper-case (subs lit 0 1))]
                                   :when (and (= 1 (count c)) (< (code c 0) 128))]
                               (code c 0)))}))
        :as (beginning known (second args))))))

(defn- beginnings
  "What each rule can begin with: the least that the definitions agree on."
  [rules]
  (loop [known {}]
    (let [more (into {} (for [[r e] rules] [r (beginning known e)]))]
      (if (= more known) known (recur more)))))

(defn- guard
  "A beginning -> (fn [s i]): could the rule match at index i? nil for a rule
  that can match without consuming anything: it is always to be tried."
  [{:keys [null? ascii hi?]}]
  (when-not null?
    (let [table #?(:clj (boolean-array (map #(contains? ascii %) (range 128)))
                   :cljs (to-array (map #(contains? ascii %) (range 128))))]
      (fn [s i]
        (and (< i (len s))
             (let [c (code s i)]
               (if (< c 128) #?(:clj (aget ^booleans table (int c)) :cljs (aget table c)) hi?)))))))

;; ------------------------------------------------------------- what is needed
;;
;; As what a rule can begin with is known from its expression, so are texts it
;; cannot match without: every text a rule matches in holds each of them. So a
;; text that lacks one need not be searched for the rule at all — asked once of
;; the text, not at each index. Never more than the truth: a choice needs only
;; what all its alternatives do, a repetition that may be of none needs nothing.

(defn- needed
  "The texts that a text an expression matches in must hold; `known` says what
  each rule's are. (A look ahead reads the same text: what it must find is held.)"
  [known e]
  (cond
    (string? e) (if (zero? (count e)) #{} #{e})
    (keyword? e) (if (built-in e) #{} (get known e #{}))
    :else
    (let [args (rest e)]
      (case (first e)
        :cat (into #{} (mapcat #(needed known %)) args)
        :alt (let [each (map #(needed known %) args)]
               (into #{} (filter (fn [x] (every? #(contains? % x) each))) (first each)))
        :+ (needed known (first args))
        :repeat (if (pos? (nth args 1)) (needed known (first args)) #{})
        :& (needed known (first args))
        :as (needed known (second args))
        ;; (:* :? may match nothing; :! finds nothing; a class or a text in any
        ;; case is no one text)
        #{}))))

(defn- needs-of
  "What each rule needs: from nothing known, what the definitions add until they
  add no more (a rule that calls itself needs what its way out does)."
  [rules]
  (loop [known {}]
    (let [more (into {} (for [[r e] rules] [r (needed known e)]))]
      (if (= more known) known (recur more)))))

(defn- keeping
  "The rules that may keep something: one with an [:as …] in it, or that calls one
  that may. A match of any other has no captures to gather."
  [rules]
  (let [all   (fn all [e] (cons e (mapcat all (sub-expressions e))))
        parts (into {} (for [[r e] rules] [r (all e)]))]
    (loop [known (set (for [[r es] parts :when (some #(and (vector? %) (= :as (first %))) es)] r))]
      (let [more (into known (for [[r es] parts :when (some #(and (keyword? %) (known %)) es)] r))]
        (if (= more known) known (recur more))))))

;; A grammar ready to match with: `table` is rule name -> an array of the rule's
;; function, its guard (or nil) and whether it may keep anything. It is a table of
;; the host's (a rule is entered at every line and every character of a text, and
;; finding it must cost next to nothing): by the keyword on the JVM, by the
;; keyword's text in JavaScript.
(deftype Grammar [table source needing])

(defn grammar
  "A grammar ready to match with, from a map of rule name -> expression. Throws
  (ex-info, with the problems as :problems) when it is not sound: see `check`."
  [rules]
  (let [problems (check rules)]
    (when (seq problems)
      (throw (ex-info (str "not a grammar: " (str/join "; " (map :message problems))) {:problems problems})))
    (let [compiled (volatile! {})
          begins   (beginnings rules)
          keeps    (keeping rules)
          table    #?(:clj (java.util.HashMap.) :cljs (js-obj))]
      (vreset! compiled (into {} (for [[r e] rules] [r (compile-expression rules compiled e)])))
      ;; a rule as it is entered from outside
      (doseq [[r f] @compiled
              :let [entered (object-array [f (guard (get begins r)) (contains? keeps r)])]]
        #?(:clj (.put ^java.util.HashMap table r entered)
           :cljs (unchecked-set table (.-fqn ^cljs.core/Keyword r) entered)))
      (Grammar. table rules (needs-of rules)))))

;; -------------------------------------------------------------------- matching

(defn- entry
  "A rule as it is entered: an array of its function, its guard (or nil) and
  whether it may keep anything."
  ^objects [g rule]
  (or #?(:clj (.get ^java.util.HashMap (.-table ^Grammar g) rule)
         :cljs (when (keyword? rule) (unchecked-get (.-table ^Grammar g) (.-fqn rule))))
      (throw (ex-info (str "no rule " (pr-str rule) " in this grammar") {:rule rule}))))

(defn needs
  "The texts a rule cannot match without, in order: a text that does not hold
  every one of them holds no match of the rule, at any index — which is asked of a
  text once, where trying the rule is asked at every index.

    (peg/needs g :pair)   ;=> [\"=\"]"
  [g rule]
  (entry g rule)
  (vec (sort (get (.-needing ^Grammar g) rule))))

(def ^:private kept-nothing
  "The log of a rule that keeps nothing: read (an alternative marks where it
  stood), never written, so every such match may share it."
  (volatile! []))

(def ^:private no-captures {})

(defn- text
  "What is matched against, as a string."
  [s]
  (if (string? s) s (str s)))

(defn- captures
  "What a match kept, from its log: {k text}, a later capture of a name over an earlier."
  [s log]
  (if (zero? (count log))
    {}
    (reduce (fn [m kept] (assoc m (nth kept 0) (subs s (nth kept 1) (nth kept 2)))) {} log)))

(defn match
  "Match a rule of a grammar at index i of a text (0 when not given) ->
  {:end (the index after what matched) :caps {k text}}, or nil."
  ([g rule s] (match g rule s 0))
  ([g rule s i]
   (let [e (entry g rule) s (text s) ok? (aget e 1)]
     (when (or (nil? ok?) (ok? s i))
       (if (aget e 2)
         (let [log (volatile! [])]
           (when-let [end ((aget e 0) s i log)]
             {:end end :caps (captures s @log)}))
         (when-let [end ((aget e 0) s i kept-nothing)]
           {:end end :caps no-captures}))))))

(defn matches?
  "Does the rule match the whole of the text?"
  [g rule s]
  (= (count s) (:end (match g rule s 0))))

(defn find
  "The first place at or after index i (0 when not given) where the rule
  matches -> {:start :end :caps}, or nil."
  ([g rule s] (find g rule s 0))
  ([g rule s i]
   (let [e (entry g rule) f (aget e 0) ok? (aget e 1) s (text s) n (len s) log (volatile! [])]
     (loop [i i]
       (when (<= i n)
         (if (and ok? (not (ok? s i)))
           (recur (inc i))
           (do (vreset! log [])
               (if-let [end (f s i log)]
                 {:start i :end end :caps (captures s @log)}
                 (recur (inc i))))))))))

(defn replace
  "The text with every match of the rule replaced, left to right, by what `f`
  makes of it: (f {:text (what matched) :caps {k text}}) -> a string. A match of
  nothing is passed over."
  [g rule s f]
  (let [e (entry g rule) m (aget e 0) ok? (aget e 1) s (text s) n (len s) log (volatile! [])]
    (loop [i 0 from 0 out nil]
      (if (>= i n)
        ;; (nothing replaced: the text as it was)
        (if out (apply str (conj out (subs s from))) s)
        (let [end (when (or (nil? ok?) (ok? s i))
                    (vreset! log [])
                    (m s i log))]
          (if (and end (> end i))
            (recur end end (conj (or out []) (subs s from i) (f {:text (subs s i end) :caps (captures s @log)})))
            (recur (inc i) from out)))))))
