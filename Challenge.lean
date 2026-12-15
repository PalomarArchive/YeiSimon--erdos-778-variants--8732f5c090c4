/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 YEH LI WEI.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

/-!
# Erdős Problem 778: Solved Variants of the Clique-Building and Degree Games

This file states the six solved variant theorems of Erdős Problem 778, copied verbatim from
`FormalConjectures/ErdosProblems/778.lean` (with `Set.partialDensity` and `Set.lowerDensity`
copied verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`) in
`google-deepmind/formal-conjectures`.

Alice and Bob alternately colour the edges of the complete graph $K_n$, Alice red and Bob blue,
with Alice moving first, until every edge is coloured. In the biased game `Clique_{(p,q)}(n)` of
Malekshahian and Spiro [MaSp24], the first player claims `p` unclaimed edges per turn and the
second player claims `q`, claiming all remaining edges if fewer remain.

The six compared theorems establish:
1. `Erdos778.erdos_778.variants.clique_succ`: If Alice wins the unbiased clique game `Clique(n)`
   for some $n \ge 2$, then Bob wins `Clique(n + 1)` and `Clique(n + 2)` ([MaSp24, Propositions 5–6]).
2. `Erdos778.erdos_778.variants.clique_add_three`: If Alice wins `Clique(n)` for some $n \ge 25$,
   then Bob wins `Clique(n + 3)` ([MaSp24, Proposition 7 & Remark 8]).
3. `Erdos778.erdos_778.variants.clique_density`: The set of $n$ for which Bob wins `Clique(n)` has
   lower natural density at least $3/4$ ([MaSp24, Theorem 1]).
4. `Erdos778.erdos_778.variants.biased_four`: For all sufficiently large $n$, Bob wins the $(1, 4)$
   biased clique game `Clique_{(1,4)}(n)` ([MaSp24, Theorem 3], using Gebauer's clique builder [Ge12]).
5. `Erdos778.erdos_778.variants.star_succ`: If Alice wins the unbiased degree game `Star(n)` for
   some $n \ge 3$, then Bob wins `Star(n + 1)` and `Star(n + 2)` ([MaSp24, Propositions 9–10]).
6. `Erdos778.erdos_778.variants.star_density`: The set of $n$ for which Bob wins `Star(n)` has
   lower natural density at least $2/3$ ([MaSp24, Theorem 2]).

The three main open parts of Erdős Problem 778 (whether Bob wins `Clique(n)` for all $n \ge 3$,
whether Bob wins `Clique_{(1,2)}(n)` for all $n > 3$, and which player wins `Star(n)` for each $n$)
remain open and are not claimed here.

*References:*
- [erdosproblems.com/778](https://www.erdosproblems.com/778)
- [Gu83] Guy, R. K., *A miscellany of Erdős problems*. Amer. Math. Monthly 90 (1983), 118–120.
- [Ge12] Gebauer, H., *On the clique-game*. European J. Combin. 33 (2012), 8–19
  ([arXiv:0909.4362](https://arxiv.org/abs/0909.4362)).
- [MaSp24] Malekshahian, A. and Spiro, S., *On a clique-building game of Erdős*.
  [arXiv:2410.18304](https://arxiv.org/abs/2410.18304) (2024).
-/

@[expose] public section

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  Filter.atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

/--
`FirstWins n p q win fuel firstToMove red blue` says that the first player can force
`win red' blue'`, where `red'` and `blue'` are the final edge sets of the first and the second
player, starting from the position in which they have claimed `red` and `blue`.

On a turn of the first player (`firstToMove = true`) the first player chooses `min p k` of the
`k` unclaimed edges; on a turn of the second player they choose `min q k` of them. The first
player needs one choice that works, and must win against every choice of the second player.
The game ends when every edge is claimed. Starting with `fuel` equal to the number of edges is
enough when `1 ≤ p` and `1 ≤ q`, because every move then claims at least one edge.

The second player wins exactly when `FirstWins` fails: the game is finite, so the second player
then has a strategy that forces `¬ win red' blue'`.
-/
def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

/-- The graph on `Fin n` with edge set `s`. -/
abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

/-- Alice wins the clique game `Clique(n)`: one edge per turn each, and Alice wins if her
clique number is strictly larger than Bob's. -/
def AliceWinsClique (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum

/-- Alice wins the biased clique game `Clique_{(1,q)}(n)`: Bob claims `q` edges per turn, and
Bob wins if his clique number is strictly larger than Alice's. -/
def AliceWinsBiasedClique (q n : ℕ) : Prop :=
  BiasedFirstWins n 1 q fun red blue ↦ (graphOf blue).cliqueNum ≤ (graphOf red).cliqueNum

open scoped Classical in
/-- Alice wins the degree game `Star(n)`: one edge per turn each, and Alice wins if the maximum
degree of her graph is strictly larger than that of Bob's graph. -/
def AliceWinsStar (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).maxDegree < (graphOf red).maxDegree

/--
If Alice wins the clique game on $K_n$ for some $n \ge 2$, then Bob wins it on $K_{n+1}$ and on
$K_{n+2}$ [MaSp24, Propositions 5 and 6].
-/
theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) := by
  sorry

/--
If Alice wins the clique game on $K_n$ for some $n \ge 25$, then Bob wins it on $K_{n+3}$
[MaSp24, Proposition 7].
-/
theorem erdos_778.variants.clique_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) := by
  sorry

/--
The set of $n$ for which Bob wins the clique game on $K_n$ has lower density at least $3/4$
[MaSp24, Theorem 1].
-/
theorem erdos_778.variants.clique_density :
    3 / 4 ≤ {n | ¬ AliceWinsClique n}.lowerDensity := by
  sorry

/--
Bob wins the biased clique game in which he claims four edges per turn, for all sufficiently
large $n$ [MaSp24, Theorem 3].
-/
theorem erdos_778.variants.biased_four :
    ∀ᶠ n in Filter.atTop, ¬ AliceWinsBiasedClique 4 n := by
  sorry

/--
If Alice wins the degree game on $K_n$ for some $n \ge 3$, then Bob wins it on $K_{n+1}$ and on
$K_{n+2}$ [MaSp24, Propositions 9 and 10].
-/
theorem erdos_778.variants.star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2) := by
  sorry

/--
The set of $n$ for which Bob wins the degree game on $K_n$ has lower density at least $2/3$
[MaSp24, Theorem 2].
-/
theorem erdos_778.variants.star_density :
    2 / 3 ≤ {n | ¬ AliceWinsStar n}.lowerDensity := by
  sorry

end Erdos778
