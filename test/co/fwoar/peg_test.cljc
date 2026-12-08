(ns co.fwoar.peg-test
  "co.fwoar.peg: patterns as data, matched at an index. Runs on the JVM and on node,
  with the same expectations."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [co.fwoar.peg :as peg]))

(def words
  (peg/grammar {:word [:+ [:in ["a" "z"]]]
                :pair [:cat [:as :k :word] "=" [:as :v :word]]}))

(deftest the-expressions
  (let [m (fn [e s] (:end (peg/match (peg/grammar {:x e}) :x s)))]
    (testing "a text, each in turn, the first that matches"
      (is (= 3 (m "abc" "abcd")))
      (is (nil? (m "abc" "abd")))
      (is (= 0 (m "" "abc")))
      (is (= 2 (m [:cat "a" "b"] "abc")))
      (is (= 0 (m [:cat] "abc")))
      (is (= 1 (m [:alt "a" "ab"] "abc")) "ordered: the first alternative that matches is taken")
      (is (= 2 (m [:alt "ab" "a"] "abc")))
      (is (nil? (m [:cat [:alt "a" "ab"] "c"] "abc")) "and an alternative taken is not gone back on"))
    (testing "repetition is greedy and is never given back"
      (is (= 3 (m [:* "a"] "aaab")))
      (is (= 0 (m [:* "a"] "b")))
      (is (nil? (m [:+ "a"] "b")))
      (is (= 1 (m [:? "a"] "aa")))
      (is (= 0 (m [:? "a"] "b")))
      (is (= 2 (m [:repeat "a" 1 2] "aaa")))
      (is (nil? (m [:repeat "a" 2 3] "ab")))
      (is (= 4 (m [:repeat "a" 2 nil] "aaaab")))
      (is (nil? (m [:cat [:* "a"] "a"] "aaa")) "the last a is not given back")
      (is (= 0 (m [:* ""] "abc")) "a repetition of nothing stops"))
    (testing "looking without consuming"
      (is (= 1 (m [:cat "a" [:& "b"]] "ab")))
      (is (nil? (m [:cat "a" [:& "b"]] "ac")))
      (is (= 1 (m [:cat "a" [:! "b"]] "ac")))
      (is (nil? (m [:cat "a" [:! "b"]] "ab"))))
    (testing "one character: any, of a class, not of a class; the end"
      (is (= 1 (m :any "x")))
      (is (nil? (m :any "")))
      (is (= 0 (m :end "")))
      (is (nil? (m :end "x")))
      (is (= 3 (m [:+ [:in "_-" ["a" "z"] ["0" "9"]]] "a-9 ")))
      (is (nil? (m [:in ["a" "z"]] "A")))
      (is (= 2 (m [:+ [:not-in " \t"]] "ab cd")))
      (is (nil? (m [:not-in "a"] "")) "not at the end: there is no character there")
      (is (= 1 (m [:in "é"] "é"))))
    (testing "a text whatever its case"
      (is (= 3 (m [:ci "PrE"] "pRe>")))
      (is (nil? (m [:ci "pre"] "pr"))))))

(deftest matching-at-an-index
  (is (= {:end 3 :caps {:k "a" :v "b"}} (peg/match words :pair "a=b;")))
  (is (= {:end 5 :caps {:k "a" :v "b"}} (peg/match words :pair "x a=b" 2)))
  (is (nil? (peg/match words :pair "x a=b")))
  (is (nil? (peg/match words :pair "a=b" 3)) "at the end")
  (is (= {:start 2 :end 5 :caps {:k "a" :v "b"}} (peg/find words :pair "x a=b")))
  (is (= {:start 6 :end 9 :caps {:k "c" :v "d"}} (peg/find words :pair "x a=b c=d" 3)))
  (is (nil? (peg/find words :pair "nothing here")))
  (is (true? (peg/matches? words :pair "ab=cd")))
  (is (false? (peg/matches? words :pair "ab=cd;")))
  (testing "a capture inside a repetition keeps the last; one inside a failed alternative is dropped"
    (let [g (peg/grammar {:x [:cat [:* [:cat [:as :last [:in ["a" "z"]]] ","]]
                              [:alt [:cat [:as :lost "1"] "!"] [:as :kept [:in ["0" "9"]]]]]})]
      (is (= {:end 5 :caps {:last "b" :kept "1"}} (peg/match g :x "a,b,1")))))
  (testing "every match replaced, left to right"
    (is (= "b d" (peg/replace words :pair "a=b c=d" (fn [{:keys [caps]}] (:v caps)))))
    (is (= "[a=b]; [c=d]." (peg/replace words :pair "a=b; c=d." (fn [{:keys [text]}] (str "[" text "]")))))
    (is (= "nothing" (peg/replace words :pair "nothing" (constantly "X"))))
    (is (= "" (peg/replace words :pair "" (constantly "X"))))
    (is (= "abc" (peg/replace (peg/grammar {:x [:* "z"]}) :x "abc" (constantly "X"))) "a match of nothing is passed over"))
  (testing "a rule that is not there"
    (is (thrown? #?(:clj Exception :cljs js/Error) (peg/match words :nope "a")))))

;; what a regular expression cannot do: count
(def brackets
  (peg/grammar {:balanced [:* [:alt [:cat "(" :balanced ")"] [:not-in "()"]]]
                :whole    [:cat :balanced :end]}))

(deftest a-rule-may-name-itself
  (is (some? (peg/match brackets :whole "a(b(c)(d(e)))f")))
  (is (nil? (peg/match brackets :whole "a(b(c)")))
  (is (nil? (peg/match brackets :whole "a)b(")))
  (testing "to a depth no hand-unrolled pattern reaches"
    (let [deep (str (apply str (repeat 200 "(")) "x" (apply str (repeat 200 ")")))]
      (is (some? (peg/match brackets :whole deep)))
      (is (nil? (peg/match brackets :whole (str deep ")")))))))

;; a Markdown link's destination and title, as CommonMark has them: the pattern
;; this was first wanted for (the engine's regular expression for it unrolls the
;; parentheses three deep by hand)
(def link
  (peg/grammar
   {:ws      [:* [:in " \t\n"]]
    :escape  [:cat "\\" :any]
    :pointy  [:cat "<" [:as :dest [:* [:alt :escape [:not-in "<>\n\\"]]]] ">"]
    :dest-ch [:alt :escape [:cat "(" [:* :dest-ch] ")"] [:not-in " \t\n\r\f()\\"]]
    :bare    [:as :dest [:+ :dest-ch]]
    :title   [:alt [:cat "\"" [:as :title [:* [:alt :escape [:not-in "\"\\"]]]] "\""]
                   [:cat "'" [:as :title [:* [:alt :escape [:not-in "'\\"]]]] "'"]
                   [:cat "(" [:as :title [:* [:alt :escape [:not-in "()\\"]]]] ")"]]
    :inline  [:cat "(" :ws [:? [:alt :pointy :bare]] [:? [:cat [:+ [:in " \t\n"]] :title]] :ws ")"]}))

(deftest a-links-destination
  (let [m (fn [s] (peg/match link :inline s))]
    (is (= {:end 6 :caps {:dest "/url"}} (m "(/url)")))
    (is (= {:end 14 :caps {:dest "/url" :title "title"}} (m "(/url \"title\")")))
    (is (= {:end 14 :caps {:dest "/url" :title "title"}} (m "(/url 'title')")))
    (is (= {:end 14 :caps {:dest "/url" :title "title"}} (m "(/url (title))")))
    (is (= {:end 7 :caps {:dest "a b"}} (m "(<a b>) x")) "in angle brackets a destination may hold a space")
    (is (= {:end 2 :caps {}} (m "()")))
    (is (= {:end 15 :caps {:dest "a(b(c(d(e))))"}} (m "(a(b(c(d(e)))))")) "parentheses nest to any depth")
    (is (= {:end 6 :caps {:dest "a\\(b"}} (m "(a\\(b) xx")) "an escaped parenthesis does not count")
    (is (nil? (m "(a(b)")) "unbalanced")
    (is (nil? (m "(/url \"title)")))
    (is (nil? (m "(/a b)")) "a bare destination holds no space")))

(deftest a-grammar-is-checked
  (let [says (fn [rules] (mapv :message (peg/check rules)))]
    (is (= [] (says {:a "x" :b [:cat :a :any :end]})))
    (testing "a rule that is not there; what is not an expression"
      (is (= ["no rule :nope"] (says {:a [:cat "x" :nope]})))
      (is (= ["not an expression: 3"] (says {:a [:cat "x" 3]})))
      (is (= ["no operator :star in [:star \"x\"]"] (says {:a [:star "x"]})))
      (is (= [":* takes 1 argument(s): [:* \"x\" \"y\"]"] (says {:a [:* "x" "y"]})))
      (is (= 1 (count (says {:a [:in]}))))
      (is (= 1 (count (says {:a [:in ["a" "zz"]]}))))
      (is (= 1 (count (says {:a [:repeat "x" 1 "2"]}))))
      (is (= 1 (count (says {:a [:as "k" "x"]})))))
    (testing "a rule that could call itself before consuming anything"
      (is (= 1 (count (says {:a [:cat :a "x"]}))))
      (is (= 2 (count (says {:a [:alt :b "x"] :b [:cat [:? "y"] :a]}))) "through another rule, past what may match nothing")
      (is (= [] (says {:a [:cat "(" :a ")"]})) "after consuming, a rule may call itself")
      (is (= [] (says {:a [:alt [:cat "x" :a] ""]}))))
    (testing "a grammar that is not sound is not made"
      (is (thrown? #?(:clj Exception :cljs js/Error) (peg/grammar {:a [:cat :a "x"]}))))))

(deftest a-place-a-rule-cannot-begin-is-passed-over
  ;; a rule is not run where its first character cannot stand; what it matches
  ;; is what it would have matched had it been run everywhere
  (let [g (peg/grammar {:word    [:+ [:in ["a" "z"]]]
                        :tag     [:cat "<" [:ci "PRE"] [:alt ">" :end]]
                        :look    [:cat [:! "x"] :any]
                        :maybe   [:cat [:? "a"] :end]
                        :accent  [:cat [:in "é"] "t"]
                        :other   [:cat [:not-in "a"] "b"]
                        :nested  [:alt :word [:cat "(" :nested ")"]]})]
    (is (nil? (peg/match g :word "Abc")))
    (is (= 3 (:end (peg/match g :word "abc"))))
    (is (nil? (peg/match g :word "abc" 3)) "at the end there is no character to begin with")
    (is (= 5 (:end (peg/match g :tag "<pRe>"))))
    (is (= 4 (:end (peg/match g :tag "<PRE"))))
    (is (nil? (peg/match g :tag "pre>")))
    (is (= 1 (:end (peg/match g :look "y"))) "a look says nothing of what is begun with")
    (is (nil? (peg/match g :look "x")))
    (is (= 0 (:end (peg/match g :maybe ""))) "a rule that may match nothing is tried anywhere")
    (is (= 1 (:end (peg/match g :maybe "a"))))
    (is (= 2 (:end (peg/match g :accent "ét"))) "a character beyond ASCII")
    (is (= 2 (:end (peg/match g :other "éb"))))
    (is (nil? (peg/match g :other "ab")))
    (is (= 5 (:end (peg/match g :nested "((a))"))) "a rule that names itself")
    (is (= {:start 3 :end 6 :caps {}} (peg/find g :word "12 abc 34")))
    (is (= "12 [abc] 34 [d]" (peg/replace g :word "12 abc 34 d" (fn [{:keys [text]}] (str "[" text "]")))))
    (is (= "12 34" (peg/replace g :word "12 34" (constantly "x"))) "nothing to replace: the text as it was")))

(deftest what-a-rule-cannot-match-without
  ;; known from the rule: a text lacking one of these holds no match of it
  (let [g (peg/grammar {:word   [:+ [:in ["a" "z"]]]
                        :pair   [:cat :word "=" :word]
                        :email  [:cat :word "@" :word [:+ [:cat "." :word]]]
                        :either [:alt [:cat "a" "=" "b"] [:cat "c" "=" "d"]]
                        :maybe  [:cat [:? "!"] [:* "-"] [:repeat "+" 0 2] :word]
                        :twice  [:cat [:repeat "ab" 2 nil] [:as :k ";"]]
                        :ahead  [:cat [:& [:cat :word ":"]] :word [:! "#"]]
                        :case   [:cat [:ci "pre"] ">"]
                        :nested [:alt "x" [:cat "(" :nested ")"]]
                        :deep   [:cat "[" :nested "]"]})]
    (is (= [] (peg/needs g :word)) "a class is no one text")
    (is (= ["="] (peg/needs g :pair)))
    (is (= ["." "@"] (peg/needs g :email)))
    (is (= ["="] (peg/needs g :either)) "only what every alternative needs")
    (is (= [] (peg/needs g :maybe)) "what may be absent is not needed")
    (is (= [";" "ab"] (peg/needs g :twice)))
    (is (= [":"] (peg/needs g :ahead)) "what a look ahead must find is in the text; what it must not is nothing")
    (is (= [">"] (peg/needs g :case)))
    (is (= [] (peg/needs g :nested)) "a rule that calls itself needs what its way out does")
    (is (= ["[" "]"] (peg/needs g :deep)))
    (is (thrown? #?(:clj Exception :cljs js/Error) (peg/needs g :no-such)))
    ;; and it is so: wherever a rule matches, the text holds what it needs
    (doseq [[rule text] [[:pair "a=b"] [:email "a@b.c"] [:either "c=d"] [:twice "abab;"] [:ahead "ab:"] [:deep "[((x))]"]]]
      (is (peg/find g rule text))
      (is (every? #(str/includes? text %) (peg/needs g rule))))))

(deftest a-run-of-single-characters
  ;; a repetition of one character at a time — a class, any, a text of one
  ;; character, a choice among them, a rule that is one — counts as any other
  (let [m (fn [e s] (:end (peg/match (peg/grammar {:x e :sp [:in " \t"] :d [:alt [:in ["0" "9"]] "_"]}) :x s)))]
    (is (= 3 (m [:* :any] "abc")))
    (is (= 0 (m [:* :any] "")))
    (is (= 2 (m [:repeat :any 1 2] "abc")))
    (is (nil? (m [:repeat :any 4 nil] "abc")))
    (is (= 2 (m [:* :sp] " \tx")) "through a rule")
    (is (= 4 (m [:+ :d] "1_2_x")) "a choice of single characters")
    (is (nil? (m [:+ :d] "x")))
    (is (= 1 (m [:? "a"] "aa")))
    (is (= 3 (m [:repeat "a" 0 3] "aaaa")))
    (is (= 4 (m [:cat [:* [:not-in "]"]] "]"] "abc]")))
    (is (= {:end 5 :caps {:k "ab" :v "cd"}}
           (peg/match (peg/grammar {:x [:cat [:as :k [:+ [:in ["a" "z"]]]] "=" [:as :v [:* :any]]]}) :x "ab=cd"))
        "what is kept around a run is kept")))
