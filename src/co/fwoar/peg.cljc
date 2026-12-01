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
        ascii (mapv in? (range 128))]
    (fn [c] (if (< c 128) (nth ascii c) (in? c)))))

(defn- compile-expression [rules e]
  (cond
    (string? e)
    (let [n (count e)]
      (if (zero? n)
        (fn [_ i _] i)
        (fn [s i _] (when (starts? s e i) (+ i n)))))

    (keyword? e)
    (case e
      :any (fn [s i _] (when (< i (count s)) (inc i)))
      :end (fn [s i _] (when (>= i (count s)) i))
      ;; a rule is looked up when it is first called: it may be the one being compiled
      (let [f (volatile! nil)]
        (fn [s i log]
          ((or @f (vreset! f (get @rules e))) s i log))))

    :else
    (let [[op & args] e
          sub (fn [x] (compile-expression rules x))]
      (case op
        :cat (let [fs (mapv sub args) n (count fs)]
               (case n
                 0 (fn [_ i _] i)
                 1 (first fs)
                 2 (let [a (nth fs 0) b (nth fs 1)]
                     (fn [s i log] (when-let [j (a s i log)] (b s j log))))
                 (fn [s i log]
                   (loop [k 0 i i]
                     (if (< k n)
                       (when-let [j ((nth fs k) s i log)] (recur (inc k) j))
                       i)))))
        :alt (let [fs (mapv sub args) n (count fs)]
               (fn [s i log]
                 (let [mark @log]
                   (loop [k 0]
                     (when (< k n)
                       (or ((nth fs k) s i log)
                           (do (vreset! log mark) (recur (inc k)))))))))
        (:* :+ :? :repeat)
        (let [f  (sub (first args))
              lo (case op :* 0 :+ 1 :? 0 :repeat (nth args 1))
              hi (case op :* nil :+ nil :? 1 :repeat (nth args 2 nil))]
          (fn [s i log]
            (loop [n 0 i i]
              (let [mark @log
                    j    (when (or (nil? hi) (< n hi)) (f s i log))]
                (cond
                  ;; no more: what a failed try kept is put back
                  (nil? j) (do (vreset! log mark) (when (>= n lo) i))
                  ;; one that consumed nothing would match for ever
                  (and (= j i) (>= n lo)) i
                  :else (recur (inc n) j))))))
        :& (let [f (sub (first args))]
             (fn [s i log] (let [mark @log j (f s i log)] (vreset! log mark) (when j i))))
        :! (let [f (sub (first args))]
             (fn [s i log] (let [mark @log j (f s i log)] (vreset! log mark) (when-not j i))))
        :in (let [in? (class-fn args)]
              (fn [s i _] (when (and (< i (count s)) (in? (code s i))) (inc i))))
        :not-in (let [in? (class-fn args)]
                  (fn [s i _] (when (and (< i (count s)) (not (in? (code s i)))) (inc i))))
        :ci (let [lit (str/lower-case (first args)) n (count lit)]
              (fn [s i _]
                (when (and (<= (+ i n) (count s)) (= lit (str/lower-case (subs s i (+ i n)))))
                  (+ i n))))
        :as (let [k (first args) f (sub (second args))]
              (fn [s i log]
                (when-let [j (f s i log)]
                  (vswap! log conj [k i j])
                  j)))))))

(defn grammar
  "A grammar ready to match with, from a map of rule name -> expression. Throws
  (ex-info, with the problems as :problems) when it is not sound: see `check`."
  [rules]
  (let [problems (check rules)]
    (when (seq problems)
      (throw (ex-info (str "not a grammar: " (str/join "; " (map :message problems))) {:problems problems})))
    (let [compiled (volatile! {})]
      (vreset! compiled (into {} (for [[r e] rules] [r (compile-expression compiled e)])))
      {::rules @compiled ::source rules})))

;; -------------------------------------------------------------------- matching

(defn- rule-fn [g rule]
  (or (get (::rules g) rule)
      (throw (ex-info (str "no rule " (pr-str rule) " in this grammar") {:rule rule}))))

(defn- captures
  "What a match kept, from its log: {k text}, a later capture of a name over an earlier."
  [s log]
  (reduce (fn [m [k from to]] (assoc m k (subs s from to))) {} log))

(defn match
  "Match a rule of a grammar at index i of a text (0 when not given) ->
  {:end (the index after what matched) :caps {k text}}, or nil."
  ([g rule s] (match g rule s 0))
  ([g rule s i]
   (let [log (volatile! [])]
     (when-let [end ((rule-fn g rule) s i log)]
       {:end end :caps (captures s @log)}))))

(defn matches?
  "Does the rule match the whole of the text?"
  [g rule s]
  (= (count s) (:end (match g rule s 0))))

(defn find
  "The first place at or after index i (0 when not given) where the rule
  matches -> {:start :end :caps}, or nil."
  ([g rule s] (find g rule s 0))
  ([g rule s i]
   (let [f (rule-fn g rule) n (count s) log (volatile! [])]
     (loop [i i]
       (when (<= i n)
         (vreset! log [])
         (if-let [end (f s i log)]
           {:start i :end end :caps (captures s @log)}
           (recur (inc i))))))))

(defn replace
  "The text with every match of the rule replaced, left to right, by what `f`
  makes of it: (f {:text (what matched) :caps {k text}}) -> a string. A match of
  nothing is passed over."
  [g rule s f]
  (let [m (rule-fn g rule) n (count s) log (volatile! [])]
    (loop [i 0 from 0 out []]
      (if (>= i n)
        (apply str (conj out (subs s from)))
        (let [_   (vreset! log [])
              end (m s i log)]
          (if (and end (> end i))
            (recur end end (conj out (subs s from i) (f {:text (subs s i end) :caps (captures s @log)})))
            (recur (inc i) from out)))))))
