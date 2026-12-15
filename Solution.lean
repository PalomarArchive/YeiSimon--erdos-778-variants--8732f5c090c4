/-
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

public import Erdos778Proof.CliqueSucc
public import Erdos778Proof.CliqueAddThree
public import Erdos778Proof.Density
public import Erdos778Proof.Builder
public import Erdos778Proof.StarSucc

/-!
# Proved solutions for Erdős Problem 778 variants

Re-exports the six proved variant theorems of Erdős Problem 778 under the exact names and types
from `Challenge.lean` and `FormalConjectures/ErdosProblems/778.lean`.
-/

@[expose] public section

namespace Erdos778

theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) :=
  clique_succ_proof hn h

theorem erdos_778.variants.clique_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 3) :=
  clique_add_three_proof hn h

theorem erdos_778.variants.clique_density :
    3 / 4 ≤ {n | ¬ AliceWinsClique n}.lowerDensity :=
  clique_density_proof

theorem erdos_778.variants.biased_four :
    ∀ᶠ n in Filter.atTop, ¬ AliceWinsBiasedClique 4 n :=
  biased_four_proof

theorem erdos_778.variants.star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2) :=
  star_succ_proof hn h

theorem erdos_778.variants.star_density :
    2 / 3 ≤ {n | ¬ AliceWinsStar n}.lowerDensity :=
  star_density_proof

end Erdos778
