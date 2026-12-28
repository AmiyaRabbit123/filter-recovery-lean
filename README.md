# Recovering filters from finite-index language classes

PeiFeng Zeng. Lean 4.36.0 and Mathlib v4.36.0. Code license: Apache-2.0.

Source of the questions: 郭聿琦、王守峰，关于半群上一类重要同余的一个系列推广模式，
《10000 个科学难题·数学卷》，科学出版社，2009，pp. 61-63, questions 2 and 3
on printed p. 62. The criteria below are proposed answers, not statements
attributed to the book. Priority is unknown.

## Why compare filters?

Ordinary Nerode equivalence tests whether two prefixes of a language agree
on every continuation. Replacing the full set of continuations by a filter
can change the equivalence relation without changing the class of languages
for which the relation has finite index. The questions ask how to recognize
this phenomenon, both for regularity and for equality between two classes.
The two-language test recovers the greatest ordinary filter defining a
class from just two membership queries per candidate, without assuming
that the given filters are computable. Its converse characterizes exactly
which length tests work, even if the only available alphabet is unary.

The framework goes back to [Prodinger (1980)](https://doi.org/10.1016/S0019-9958(80)90123-0).
See [Guo, Wang and Shum (2010)](https://lxbwk.njournal.sdu.edu.cn/CN/Y2010/V45/I6/1),
especially the suffix-code case in Theorem 3.4. S.-F. Wang's *On Languages
Defined by Generalized Principal Right Congruences* (2021) has not been
compared in full. A general finite-presentation argument also gives a route
to the transfer theorem (compare [Crawley-Boevey, Lemma 3.1(i)](https://arxiv.org/abs/2301.04941));
the formal proof instead uses finite transition errors.

## Statements

Words are lists, including the empty word. Languages are arbitrary sets of words.
A semifilter contains the full language and is closed under left quotients
`D_u A = {z | uz in A}` and pointwise agreement `A * B = {z | z in A iff z in B}`.
Two prefixes `u,v` of the input monoid are related for `T` exactly when
`D_u T * D_v T` belongs to the semifilter. An ordinary filter also has upward and binary intersection
closure; it need not be proper. `L.R` means finite index of the right congruence
defined by agreement of left quotients modulo `L`. For the family containing
only the full language this is finite Nerode index (`Regular`; see `nerode`).
`L.Tail A` means that every sufficiently long prefix has its left quotient of
`A` in `L`, with one depth bound for all such prefixes.

The eleven targets are in `Prodinger.Semi`. Unless noted below, the alphabet
is finite, possibly empty. No decision procedure for membership is assumed.

| Target | Mathematical content |
| --- | --- |
| `transfer` | Class inclusion is equivalent to the source semifilter being contained in the target class. |
| `question2` | A semifilter gives exactly the regular languages iff all its members are regular. |
| `question3` | Two semifilters give equal classes iff both directional finite transition table tests hold. |
| `two_language_test` | For ordinary filters, tail membership is equivalent to finite index for both the language and its union with the fixed length mask. |
| `color_tail` | For any alphabet, the uniform color-change bound suffices for the two finite-index tests to imply tail membership. |
| `color_tail_converse` | Validity of this implication for every ordinary filter and language over the unary alphabet already forces the bound. |
| `recovery` | For ordinary filters, tail membership means that every superlanguage has finite index. |
| `ordinary_transfer` | Class inclusion for ordinary filters is equivalent to all source members lying in the target tail. |
| `question3_ordinary` | Class equality for ordinary filters is equivalent to the two directional tail tests. |
| `canonical_iff` | Ordinary filters give equal classes iff their tail predicates coincide. |
| `question2_ordinary` | An ordinary filter gives exactly the regular languages iff every member is cofinite. |

The finite table test from `L` to `K` requires each `A` in `L` to be in
some finite subfamily of `L` where, for each member `P` and letter `a`,
`D_a P * Q` is in `K` for some member `Q`. The transfer proof follows a
finite table of representatives modulo `L` and accumulates translates of
one-letter errors modulo `K`. Each error has a finite orbit by hypothesis;
the finite union of these orbits generates a finite group under agreement.

A mask selects words with length in a set `C`. For each positive step `d`,
one bound `K` must work for every start `n`: some `k` at most `K` changes
membership in `C` between `n` and `n + k*d`. Necessity concerns a test valid
uniformly over instances, not a single filter. The fixed mask uses lengths
with even `floor(n * sqrt(2))`. Sufficiency uses a repeated pair of prefix
states. Necessity constructs a unary counterexample from arbitrarily long
constant-color progressions.

## Checking the project

Lean and Mathlib are pinned to `v4.36.0`. The manifest locks Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and eight transitive revisions.
The two modules intentionally declare the same names. Do not import both
into one environment. Only the eleven Challenge targets use `sorry`; all
definitions are complete, so `definition_names` is empty.

```sh
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
lake env lean Challenge.lean
```

Windows checks on 2026-12-28 used an isolated copy of the pinned dependencies.
Both targets built. Solution passed strictly; Challenge had only the eleven
expected warnings. The eleven targets and six additional results were checked
with `#print axioms`: only `propext`, `Classical.choice`, and `Quot.sound`.
Lake's `compareAt` and `checkAxioms` passed on the local exports. Both
`leanchecker` and Nanoda accepted the Solution export. These component checks
do not constitute a full sandboxed `lake comparator` run or registry review.

## Provenance

The project initiator supplied the problem collection and requested problem
selection, proof search and formal verification. OpenAI Codex agents selected
the questions, developed the proofs, wrote the Lean code and the manuscript,
and performed local checks. No part of this contribution has yet been checked
and understood by a human. See `formalization.yaml` for scope and attribution.

[Palomar submission guide](https://palomar-registry.org/how-to-submit)
