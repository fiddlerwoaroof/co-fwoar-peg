# co.fwoar/peg

A small parsing expression grammar for Clojure and ClojureScript: patterns
written as data, matched at an index of a string.

Use it where you would reach for a regular expression but want something that

- reads the same on the JVM and in JavaScript (`\s`, `.`, `$` do not),
- a person can read and take apart, because a pattern is a vector, and
- can count: a rule may name itself, so balanced brackets are one line.

It is one portable file (`.cljc`) with no dependencies.

## Add it

```clojure
;; deps.edn
{:deps {co.fwoar/peg {:git/url "https://github.com/fiddlerwoaroof/co-fwoar-peg"
                      :git/sha "<the commit you want>"}}}
```

## A first grammar

A grammar is a map from a rule's name to an expression.

```clojure
(require '[co.fwoar.peg :as peg])

(def g
  (peg/grammar
   {:word [:+ [:in ["a" "z"]]]
    :pair [:cat [:as :k :word] "=" [:as :v :word]]}))

(peg/match g :pair "a=b;")
;=> {:end 3, :caps {:k "a", :v "b"}}

(peg/find g :pair "x a=b")
;=> {:start 2, :end 5, :caps {:k "a", :v "b"}}

(peg/replace g :pair "a=b c=d" (fn [{:keys [caps]}] (:v caps)))
;=> "b d"
```

`match` tries a rule at an index (0 unless you give one) and answers where it
ended and what it captured, or `nil`. `matches?` asks whether the whole text
is the rule. `find` looks for the first place a rule matches; `replace`
rewrites every match.

`needs` says what a rule cannot match without — the texts that any text it
matches in must hold, worked out from the rule (`(peg/needs g :pair)` → `["="]`).
A text that lacks one holds no match at any index: one question of the whole
text, where trying the rule is a question at every index.

## Expressions

| Expression | Matches |
|---|---|
| `"abc"` | the text itself |
| `:name` | the rule of that name |
| `:any`, `:end` | one character; the end of the text |
| `[:cat e ...]` | each in turn |
| `[:alt e ...]` | the first that matches (ordered, so never ambiguous) |
| `[:* e]` `[:+ e]` `[:? e]` | zero or more, one or more, at most one |
| `[:repeat e n m]` | from `n` to `m` times (`m` nil: any number) |
| `[:& e]` `[:! e]` | `e` matches here / does not; nothing is consumed |
| `[:in x ...]` | one character among those of a string, or in a range `["a" "z"]` |
| `[:not-in x ...]` | one character that is not |
| `[:ci "abc"]` | the text, whatever its case (ASCII) |
| `[:as k e]` | `e`, its text kept under `k` in the captures |

Repetition is greedy and is never given back: a PEG does not backtrack into a
repetition the way a regular expression does. Say what should stop it:

```clojure
;; everything up to a closing quote
[:cat "\"" [:* [:not-in "\""]] "\""]
```

## A rule may name itself

```clojure
(def brackets
  (peg/grammar
   {:group [:cat "(" [:* [:alt :group [:not-in "()"]]] ")"]}))

(peg/match brackets :group "(a(b)c)d")   ;=> {:end 7, :caps {}}
(peg/matches? brackets :group "(a(b)")   ;=> false
```

## What `grammar` checks

`grammar` refuses, when it is made, what would otherwise fail later or never
return: a rule that is not there, an expression that is not one, and a rule
that could call itself without having consumed anything.

## What matching costs

A rule is not run where it cannot begin. `grammar` works out, for each rule,
the characters it can begin with, and `match`, `find` and `replace` pass over
a place whose character is not one of them — so asking of every line "is this a
heading?" costs one look at the line's first character for most lines. A
repetition of single characters (`[:* :any]`, `[:+ [:in …]]`, a choice among
such, a rule that is one) is a plain loop over the text. Neither changes what
matches. It matters most where there is no compiler behind the interpreter
(JavaScriptCore inside an iOS app).

## Ideas

- Recognise the lines of a file format (a header, a key and a value, a fence).
- Tokenise a small language where the JVM and the browser must agree.
- Replace a regular expression that has grown past reading.

[co.fwoar/markdown](https://github.com/fiddlerwoaroof/co-fwoar-markdown) is
built on it: what a line or a span of Markdown looks like is a rule of a
grammar.

## Tests

```
clojure -M:test -e "(require 'co.fwoar.peg-test) (clojure.test/run-tests 'co.fwoar.peg-test)"
```
