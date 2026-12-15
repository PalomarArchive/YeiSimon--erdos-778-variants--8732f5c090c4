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

public import Erdos778Proof.Defs

/-!
# Numeric core of the Gebauer clique builder

The builder half of [MaSp24, Theorem 12] follows Gebauer's shrinking-pool recursion
[Gebauer, arXiv:0909.4362, Lemma 3.2, Proposition 3.4]: each phase claims a triangle on
three fresh pool vertices, attaches candidate vertices to it (one per turn), and deletes
attached vertices whose claimed internal degree grew too much.  With the constants fixed
in `Erdos778Proof/PLAN.md` (initial eligible supply `≥ ν - 3d - 4`, at least `(M - 1)/2`
attaches, deletions `D` with `75 * D ≤ T` where `T` is the number of attach turns plus
one), a phase run at pool size `ν` with degree budget `d` and phase index `i` satisfies

`100 * ν' + (443 * i + 8) * 100 ≥ 49 * ν`

whenever the phase is runnable (`4 * (d + 1) ≤ ν`), and the budget grows to `d + 302`.

This file isolates the pure arithmetic of that recursion; no game content appears here.
Main results: `pool_lower` (closed form of the pool size), `runnable_pow` (the runnability
staircase), `three_P0_ge` (the phase count `P0` yields a clique of `3 * P0 ≥ 2 * log₂ n + 3`
vertices) and `builder_phases` (all phases `i ≤ P0` run for `n ≥ 2^96`).
-/

@[expose] public section

namespace Erdos778Proof

/- The closed form of the shrinking-pool recurrence. -/

/-- Closed form of the pool recurrence: if every phase `j < i` is runnable and each run
phase satisfies `100 * ν (j+1) + (443 * j + 8) * 100 ≥ 49 * ν j`, then the pool after
`i` phases is at least `(49 / 100)^i * n - 900 * i - 16`, written without subtraction. -/
theorem pool_lower {ν d : ℕ → ℕ} {n : ℕ} (hν0 : ν 0 = n)
    (h2 : ∀ i, 4 * (d i + 1) ≤ ν i → 100 * ν (i + 1) + (443 * i + 8) * 100 ≥ 49 * ν i)
    (i : ℕ) : (∀ j, j < i → 4 * (d j + 1) ≤ ν j) →
    100 ^ i * ν i + (900 * i + 16) * 100 ^ i ≥ 49 ^ i * n := by
  induction i with
  | zero => intro _; simp only [Nat.pow_zero, hν0]; omega
  | succ i ih =>
    intro hrun
    have hrun' : ∀ j, j < i → 4 * (d j + 1) ≤ ν j := fun j hj => hrun j (by omega)
    have hd := h2 i (hrun i (by omega))
    have ih' := ih hrun'
    obtain ⟨g, hg1, hg2⟩ : ∃ g, 100 ^ i = g ∧ 100 ^ (i + 1) = g * 100 :=
      ⟨100 ^ i, rfl, by rw [Nat.pow_succ]⟩
    rw [hg2, Nat.mul_assoc, Nat.pow_succ]
    rw [hg1] at ih'
    have hds : g * (100 * ν (i + 1)) + 100 * ((443 * i + 8) * g) ≥ 49 * (g * ν i) := by
      have h1 := Nat.mul_le_mul_left g hd
      have eA : g * (100 * ν (i + 1) + (443 * i + 8) * 100)
          = g * (100 * ν (i + 1)) + 100 * ((443 * i + 8) * g) := by ring
      have eB : g * (49 * ν i) = 49 * (g * ν i) := by ring
      rw [eA, eB] at h1
      exact h1
    have e3 : 100 * ((443 * i + 8) * g) ≤ 51 * ((900 * i + 16) * g) + 90000 * g := by
      have hle : 100 * (443 * i + 8) ≤ 51 * (900 * i + 16) + 90000 := by omega
      calc 100 * ((443 * i + 8) * g) = (100 * (443 * i + 8)) * g := by ring
        _ ≤ (51 * (900 * i + 16) + 90000) * g := Nat.mul_le_mul_right g hle
        _ = 51 * ((900 * i + 16) * g) + 90000 * g := by ring
    have e4 : (900 * (i + 1) + 16) * (g * 100)
        = 100 * ((900 * i + 16) * g) + 90000 * g := by ring
    generalize hgy : g * (100 * ν (i + 1)) = gy at hds ⊢
    generalize hgw : g * ν i = w at hds ih'
    generalize hgc1 : (443 * i + 8) * g = c1 at hds e3
    generalize hgc2 : (900 * i + 16) * g = c2 at e3 e4 ih'
    generalize hgp : 49 ^ i * n = p at ih'
    have e5 : 49 ^ i * 49 * n = 49 * p := by rw [← hgp]; ring
    rw [e4, e5]
    clear hgy hgw hgc1 hgc2 hgp e4 e5 hg1 hg2
    omega

/-- Arithmetic core of the runnability extraction, with the pool scale `s`, the scaled
target `p`, the pool size `v` and the phase index `m` as opaque variables: if
`p ≤ s * v + (900 * m + 16) * s` and `(2108 * m + 24) * s ≤ p`, then `1208 * m + 8 ≤ v`. -/
private theorem extract_aux {s p v m : ℕ} (hs : 0 < s)
    (hcf : s * v + (900 * m + 16) * s ≥ p) (hstair : p ≥ (2108 * m + 24) * s) :
    1208 * m + 8 ≤ v := by
  have e : (v + 900 * m + 16) * s = s * v + (900 * m + 16) * s := by ring
  have key : (2108 * m + 24) * s ≤ (v + 900 * m + 16) * s := by
    rw [e]
    omega
  have hle := Nat.le_of_mul_le_mul_right key hs
  omega

/-- Extract the runnability margin from the closed form: if
`100 ^ i * ν i + (900 * i + 16) * 100 ^ i ≥ 49 ^ i * n` and
`49 ^ i * n ≥ (2108 * i + 24) * 100 ^ i`, then `ν i ≥ 1208 * i + 8`. -/
theorem pool_extract {ν : ℕ → ℕ} {n i : ℕ}
    (hcf : 100 ^ i * ν i + (900 * i + 16) * 100 ^ i ≥ 49 ^ i * n)
    (hstair : 49 ^ i * n ≥ (2108 * i + 24) * 100 ^ i) : 1208 * i + 8 ≤ ν i := by
  have hpos : 0 < (100 : ℕ) ^ i := by positivity
  exact extract_aux (s := 100 ^ i) (p := 49 ^ i * n) (v := ν i) (m := i) hpos hcf hstair

/- The runnability staircase. -/

/-- One phase costs at most `103/100` bits of pool: `100 ^ i ≤ 49 ^ i * 2 ^ ⌈103i/100⌉`,
a consequence of the single numeric check `49 ^ 100 * 2 ^ 103 ≥ 100 ^ 100`. -/
theorem pow_run_step (i : ℕ) : 100 ^ i ≤ 49 ^ i * 2 ^ ((103 * i + 99) / 100) := by
  have hmod : (103 * i + 99) % 100 < 100 := Nat.mod_lt _ (by omega)
  have hdm : 100 * ((103 * i + 99) / 100) + (103 * i + 99) % 100 = 103 * i + 99 :=
    Nat.div_add_mod _ _
  have hcge : 103 * i ≤ 100 * ((103 * i + 99) / 100) := by omega
  have hbase : 100 ^ 100 ≤ 49 ^ 100 * 2 ^ 103 := by norm_num
  by_contra hcon
  -- hcon : 49 ^ i * 2 ^ c < 100 ^ i; raise to the 100th power and contradict hbase
  have hcon' : 49 ^ i * 2 ^ ((103 * i + 99) / 100) < 100 ^ i := Nat.not_le.mp hcon
  have h100 := Nat.pow_lt_pow_left hcon' (by norm_num : (100 : ℕ) ≠ 0)
  have eL : (49 ^ i * 2 ^ ((103 * i + 99) / 100)) ^ 100
      = 49 ^ (100 * i) * 2 ^ (100 * ((103 * i + 99) / 100)) := by
    rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm i 100,
      Nat.mul_comm ((103 * i + 99) / 100) 100]
  have eR : (100 ^ i) ^ 100 = 100 ^ (100 * i) := by
    rw [← Nat.pow_mul, Nat.mul_comm i 100]
  rw [eL, eR] at h100
  have eL2 : (49 ^ 100 * 2 ^ 103) ^ i = 49 ^ (100 * i) * 2 ^ (103 * i) := by
    rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 100 i]
  have eR2 : (100 ^ 100) ^ i = 100 ^ (100 * i) := by
    rw [← Nat.pow_mul]
  have h1 := Nat.pow_le_pow_left hbase i
  rw [eR2, eL2] at h1
  -- h1 : 100 ^ (100 * i) ≤ 49 ^ (100 * i) * 2 ^ (103 * i)
  have h2' : 2 ^ (103 * i) ≤ 2 ^ (100 * ((103 * i + 99) / 100)) :=
    Nat.pow_le_pow_right (by norm_num) hcge
  have hchain : 100 ^ (100 * i) ≤ 49 ^ (100 * i) * 2 ^ (100 * ((103 * i + 99) / 100)) := by
    calc 100 ^ (100 * i) ≤ 49 ^ (100 * i) * 2 ^ (103 * i) := h1
      _ ≤ 49 ^ (100 * i) * 2 ^ (100 * ((103 * i + 99) / 100)) :=
          Nat.mul_le_mul_left _ h2'
  exact absurd h100 (not_lt.mpr hchain)

/-- For `k ≥ 7`, `2 * k + 14 ≤ 2 ^ k`. -/
theorem two_add_le_pow : ∀ k, 7 ≤ k → 2 * k + 14 ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (by omega)
  | succ k ih =>
    intro h
    rcases Nat.lt_or_ge k 7 with h7 | h7'
    · have heq : k + 1 = 7 := by omega
      rw [heq]; norm_num
    · have h1 := ih h7'
      calc 2 * (k + 1) + 14 = 2 * k + 16 := by ring
        _ ≤ 2 * (2 * k + 14) := by omega
        _ = (2 * k + 14) * 2 := by ring
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 h1
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]

/-- With `L ≥ 96` and `103 * i ≤ 100 * (L - 2 * (log₂ L + 1) - 12)`, the closed form plus
the staircase give `49 ^ i * n ≥ (2108 * i + 24) * 100 ^ i` for `n ≥ 2 ^ L`. -/
theorem runnable_pow {L i n : ℕ} (h96 : 96 ≤ L) (hn : 2 ^ L ≤ n)
    (hi : 103 * i ≤ 100 * (L - 2 * (Nat.log2 L + 1) - 12)) :
    49 ^ i * n ≥ (2108 * i + 24) * 100 ^ i := by
  have hlt : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
  have hlow : 2 ^ Nat.log2 L ≤ L := Nat.log2_self_le (by omega)
  have hX : L + 1 ≤ 2 ^ (Nat.log2 L + 1) := by omega
  have hcle : (103 * i + 99) / 100 ≤ L - 2 * (Nat.log2 L + 1) - 12 := by
    clear hn hlt hX hlow
    generalize he : (103 * i + 99) / 100 = e
    generalize hc : (L - 2 * (Nat.log2 L + 1) - 12) = c
    have he1 : 100 * e ≤ 103 * i + 99 := by omega
    have he2 : 103 * i ≤ 100 * e := by omega
    clear he
    omega
  have hcl : (103 * i + 99) / 100 ≤ L := by omega
  have hkey : 2108 * i + 24 ≤ 2 ^ (L - (103 * i + 99) / 100) := by
    have hiL : i ≤ L := by omega
    have hsq' : (L + 1) * (L + 1) ≤ 2 ^ (Nat.log2 L + 1) * 2 ^ (Nat.log2 L + 1) := by
      have h := Nat.pow_le_pow_left hX 2
      rwa [pow_two, pow_two] at h
    have hexp : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by ring
    have hLL : 96 * L ≤ L * L := Nat.mul_le_mul_right L h96
    have h1 : 2108 * L + 24 ≤ 4096 * (L * L + 2 * L + 1) := by
      have h2' : (4096 : ℕ) * (96 * L + 2 * L + 1) ≤ 4096 * (L * L + 2 * L + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have e : 4096 * (96 * L + 2 * L + 1) = 4096 * 98 * L + 4096 := by ring
      have h3 : 2108 * L + 24 ≤ 4096 * 98 * L + 4096 := by omega
      calc 2108 * L + 24 ≤ 4096 * 98 * L + 4096 := h3
        _ = 4096 * (96 * L + 2 * L + 1) := e.symm
        _ ≤ 4096 * (L * L + 2 * L + 1) := h2'
    have hexp2 : 2 ^ (Nat.log2 L + 1) * 2 ^ (Nat.log2 L + 1) * 2 ^ 12
        = 2 ^ (2 * (Nat.log2 L + 1) + 12) := by
      rw [Nat.two_mul, Nat.pow_add (2 : ℕ) ((Nat.log2 L + 1) + (Nat.log2 L + 1)) 12,
        Nat.pow_add (2 : ℕ) (Nat.log2 L + 1) (Nat.log2 L + 1)]
    have hmid : 2108 * L + 24 ≤ 2 ^ (Nat.log2 L + 1) * 2 ^ (Nat.log2 L + 1) * 2 ^ 12 := by
      rw [← hexp] at h1
      calc 2108 * L + 24 ≤ 4096 * ((L + 1) * (L + 1)) := h1
        _ ≤ 4096 * (2 ^ (Nat.log2 L + 1) * 2 ^ (Nat.log2 L + 1)) :=
            Nat.mul_le_mul_left _ hsq'
        _ = 2 ^ (Nat.log2 L + 1) * 2 ^ (Nat.log2 L + 1) * 2 ^ 12 := by
              rw [show (2 : ℕ) ^ 12 = 4096 by norm_num]; ring
    calc 2108 * i + 24 ≤ 2108 * L + 24 := by omega
      _ ≤ 2 ^ (Nat.log2 L + 1) * 2 ^ (Nat.log2 L + 1) * 2 ^ 12 := hmid
      _ = 2 ^ (2 * (Nat.log2 L + 1) + 12) := hexp2
      _ ≤ 2 ^ (L - (103 * i + 99) / 100) := by
          have hLg : 2 * Nat.log2 L + 14 ≤ L := by
            rcases Nat.lt_or_ge (Nat.log2 L) 7 with h7 | h7'
            · omega
            · have h1 := two_add_le_pow _ h7'
              omega
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : 2 ^ L = 2 ^ ((103 * i + 99) / 100) * 2 ^ (L - (103 * i + 99) / 100) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hcl]
  have h1 : (2108 * i + 24) * 2 ^ ((103 * i + 99) / 100) ≤ 2 ^ L := by
    rw [hsplit, Nat.mul_comm (2108 * i + 24) (2 ^ ((103 * i + 99) / 100))]
    exact Nat.mul_le_mul_left _ hkey
  calc 49 ^ i * n ≥ 49 ^ i * 2 ^ L := Nat.mul_le_mul_left _ hn
    _ ≥ 49 ^ i * ((2108 * i + 24) * 2 ^ ((103 * i + 99) / 100)) := Nat.mul_le_mul_left _ h1
    _ = (2108 * i + 24) * (49 ^ i * 2 ^ ((103 * i + 99) / 100)) := by ring
    _ ≥ (2108 * i + 24) * 100 ^ i := Nat.mul_le_mul_left _ (pow_run_step i)

/- The phase count. -/

/-- The number of builder phases guaranteed for log-size `L` (pool vertices `n ≥ 2 ^ L`). -/
def P0 (L : ℕ) : ℕ := 100 * (L - 2 * (Nat.log2 L + 1) - 12) / 103

/-- Every phase `i ≤ P0 L` satisfies the staircase inequality
`103 * i ≤ 100 * (L - 2 * clog - 12)`. -/
theorem P0_staircase {L i : ℕ} (hi : i ≤ P0 L) :
    103 * i ≤ 100 * (L - 2 * (Nat.log2 L + 1) - 12) := by
  have hdm : 103 * P0 L + 100 * (L - 2 * (Nat.log2 L + 1) - 12) % 103
      = 100 * (L - 2 * (Nat.log2 L + 1) - 12) := by
    unfold P0
    exact Nat.div_add_mod _ _
  have hmod : 100 * (L - 2 * (Nat.log2 L + 1) - 12) % 103 < 103 := Nat.mod_lt _ (by omega)
  omega

/-- For `L ≥ 96`, `3 * P0 L ≥ 2 * L + 3`: the builder's `3 * P0` clique vertices beat the
blocker's target `bk n = 2 * log₂ n + 3`. -/
theorem three_P0_ge {L : ℕ} (h96 : 96 ≤ L) : 3 * P0 L ≥ 2 * L + 3 := by
  have hdm : 103 * P0 L + 100 * (L - 2 * (Nat.log2 L + 1) - 12) % 103
      = 100 * (L - 2 * (Nat.log2 L + 1) - 12) := by
    unfold P0
    exact Nat.div_add_mod _ _
  have hmod : 100 * (L - 2 * (Nat.log2 L + 1) - 12) % 103 < 103 := Nat.mod_lt _ (by omega)
  have hlow : 2 ^ Nat.log2 L ≤ L := Nat.log2_self_le (by omega)
  have h94 : ∀ k, 7 ≤ k → 94 * 2 ^ k ≥ 600 * k + 4821 := by
    intro k
    induction k with
    | zero => intro h; exact absurd h (by omega)
    | succ k ih =>
      intro hk
      rcases Nat.lt_or_ge k 7 with h7 | h7'
      · have heq : k + 1 = 7 := by omega
        have h2k : 2 ^ (k + 1) = 2 ^ 7 := by rw [heq]
        have h27 : (2 : ℕ) ^ 7 = 128 := by norm_num
        omega
      · have h1 := ih h7'
        have h2 : 2 * (600 * k + 4821) ≥ 600 * (k + 1) + 4821 := by omega
        calc 94 * 2 ^ (k + 1) = 2 * (94 * 2 ^ k) := by rw [Nat.pow_succ]; ring
          _ ≥ 2 * (600 * k + 4821) := Nat.mul_le_mul_left 2 h1
          _ ≥ 600 * (k + 1) + 4821 := h2
  -- case split on m := log2 L
  rcases Nat.lt_or_ge (Nat.log2 L) 7 with h7 | h7'
  · -- m ≤ 6: then L < 2 ^ (m + 1) ≤ 128, and L ≥ 96 forces m = 6
    have hm7 : 7 ≤ Nat.log2 L + 1 := by
      by_contra hcon
      have h2m : 2 ^ (Nat.log2 L + 1) ≤ 2 ^ 6 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h64 : (2 : ℕ) ^ 6 = 64 := by norm_num
      have hlt : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
      omega
    have hmeq : Nat.log2 L = 6 := by omega
    have hlt : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
    rw [hmeq] at hlt hdm hmod
    norm_num at hlt hdm hmod
    omega
  · -- m ≥ 7: 94 * 2 ^ m ≥ 600 * m + 4821, 2 ^ m ≤ L, and L ≥ 2 * m + 14
    have hge : 2 * Nat.log2 L + 14 ≤ L := by
      have h1 := two_add_le_pow _ h7'
      omega
    have h1 : 94 * 2 ^ Nat.log2 L ≥ 600 * Nat.log2 L + 4821 := h94 _ h7'
    have h2 : 94 * L ≥ 94 * 2 ^ Nat.log2 L := Nat.mul_le_mul_left 94 hlow
    omega

/- All phases run. -/

/-- The degree budget grows by at most `302` per phase. -/
theorem d_budget {d : ℕ → ℕ} (hd : d 0 = 1) (hdstep : ∀ i, d (i + 1) ≤ d i + 302) :
    ∀ i, d i ≤ 1 + 302 * i := by
  intro i
  induction i with
  | zero => rw [hd]
  | succ k ihk =>
    calc d (k + 1) ≤ d k + 302 := hdstep k
      _ ≤ (1 + 302 * k) + 302 := Nat.add_le_add_right ihk 302
      _ = 1 + 302 * (k + 1) := by ring

/-- If `n ≥ 2 ^ 96` then `96 ≤ log₂ n`. -/
theorem log2_ge_of_le {n : ℕ} (hn : 2 ^ 96 ≤ n) : 96 ≤ Nat.log2 n := by
  by_contra hcon
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hle : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ 96 :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Master arithmetic theorem: for `n ≥ 2 ^ 96`, every phase `i ≤ P0 (log₂ n)` is runnable
(pool `ν i ≥ 4 * (d i + 1)` for all `j ≤ i`, with `d 0 = 1`, `d (i+1) ≤ d i + 302`), and the
closed-form pool bound holds.  The phase-local inequality `h2` is supplied by the game
layer. -/
theorem builder_phases {ν d : ℕ → ℕ} {n : ℕ} (hn : 2 ^ 96 ≤ n) (hν0 : ν 0 = n)
    (hd : d 0 = 1) (hdstep : ∀ i, d (i + 1) ≤ d i + 302)
    (h2 : ∀ i, 4 * (d i + 1) ≤ ν i → 100 * ν (i + 1) + (443 * i + 8) * 100 ≥ 49 * ν i) :
    ∀ i, i ≤ P0 (Nat.log2 n) →
      (∀ j, j ≤ i → 4 * (d j + 1) ≤ ν j) ∧
      100 ^ i * ν i + (900 * i + 16) * 100 ^ i ≥ 49 ^ i * n := by
  have h96L : 96 ≤ Nat.log2 n := log2_ge_of_le hn
  have h2n : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h8 : (8 : ℕ) ≤ 2 ^ 96 := by norm_num
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hν0, hd]
      omega
    · rw [hν0]; simp only [Nat.pow_zero]; omega
  | succ k ihk =>
    intro hi
    have hik : k ≤ P0 (Nat.log2 n) := by omega
    obtain ⟨hrunk, _hCk⟩ := ihk hik
    have hcf' : 100 ^ (k + 1) * ν (k + 1) + (900 * (k + 1) + 16) * 100 ^ (k + 1)
        ≥ 49 ^ (k + 1) * n :=
      pool_lower hν0 h2 (k + 1) (fun j hj => hrunk j (by omega))
    have hst : 103 * (k + 1) ≤ 100 * (Nat.log2 n - 2 * (Nat.log2 (Nat.log2 n) + 1) - 12) :=
      P0_staircase (L := Nat.log2 n) (by omega)
    have hrun_pow := runnable_pow (L := Nat.log2 n) h96L h2n hst
    have hlow : 1208 * (k + 1) + 8 ≤ ν (k + 1) := pool_extract hcf' hrun_pow
    have hdB : d (k + 1) ≤ 1 + 302 * (k + 1) := d_budget hd hdstep (k + 1)
    refine ⟨?_, hcf'⟩
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with hlt | heq
    · exact hrunk j (by omega)
    · have hje : j = k + 1 := by omega
      subst hje
      omega

/-- Runnability of the current phase, extracted from the closed form: if `n ≥ 2 ^ 96`
and `P ≤ P0 (log₂ n)`, the closed form at `P` forces the pool to size at least
`1208 * P + 8 = 4 * (302 * P + 2)`, the runnability margin for the phase budget
`d = 302 * P + 1`. -/
theorem pool_runnable {n : ℕ} (hn : 2 ^ 96 ≤ n) {P ν : ℕ} (hP : P ≤ P0 (Nat.log2 n))
    (hcf : 100 ^ P * ν + (900 * P + 16) * 100 ^ P ≥ 49 ^ P * n) :
    1208 * P + 8 ≤ ν := by
  have h96 : 96 ≤ Nat.log2 n := log2_ge_of_le hn
  have h2n : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hst : 103 * P ≤ 100 * (Nat.log2 n - 2 * (Nat.log2 (Nat.log2 n) + 1) - 12) :=
    P0_staircase (L := Nat.log2 n) hP
  have hpos : 0 < (100 : ℕ) ^ P := by positivity
  exact extract_aux (s := 100 ^ P) (p := 49 ^ P * n) (v := ν) (m := P) hpos hcf
    (runnable_pow (L := Nat.log2 n) h96 h2n hst)

/-- One phase-close lifts the closed form from phase `P` to phase `P + 1`: the step
inequality delivered by the survivor accounting is exactly the per-phase hypothesis of
`pool_lower`, so the closed form is preserved across a phase close. -/
theorem pool_step_closed {ν ν' P n : ℕ}
    (hcf : 100 ^ P * ν + (900 * P + 16) * 100 ^ P ≥ 49 ^ P * n)
    (hstep : 49 * ν ≤ 100 * ν' + (443 * P + 8) * 100) :
    100 ^ (P + 1) * ν' + (900 * (P + 1) + 16) * 100 ^ (P + 1) ≥ 49 ^ (P + 1) * n := by
  obtain ⟨g, hg1, hg2⟩ : ∃ g, 100 ^ P = g ∧ 100 ^ (P + 1) = g * 100 :=
    ⟨100 ^ P, rfl, by rw [Nat.pow_succ]⟩
  rw [hg2, Nat.mul_assoc, Nat.pow_succ]
  rw [hg1] at hcf
  have hds : g * (100 * ν') + 100 * ((443 * P + 8) * g) ≥ 49 * (g * ν) := by
    have h1 := Nat.mul_le_mul_left g hstep
    have eA : g * (100 * ν' + (443 * P + 8) * 100)
        = g * (100 * ν') + 100 * ((443 * P + 8) * g) := by ring
    have eB : g * (49 * ν) = 49 * (g * ν) := by ring
    rw [eA, eB] at h1
    exact h1
  have e3 : 100 * ((443 * P + 8) * g) ≤ 51 * ((900 * P + 16) * g) + 90000 * g := by
    have hle : 100 * (443 * P + 8) ≤ 51 * (900 * P + 16) + 90000 := by omega
    calc 100 * ((443 * P + 8) * g) = (100 * (443 * P + 8)) * g := by ring
      _ ≤ (51 * (900 * P + 16) + 90000) * g := Nat.mul_le_mul_right g hle
      _ = 51 * ((900 * P + 16) * g) + 90000 * g := by ring
  have e4 : (900 * (P + 1) + 16) * (g * 100) = 100 * ((900 * P + 16) * g) + 90000 * g := by
    ring
  generalize hgy : g * (100 * ν') = gy at hds ⊢
  generalize hgw : g * ν = w at hds hcf
  generalize hgc1 : (443 * P + 8) * g = c1 at hds e3
  generalize hgc2 : (900 * P + 16) * g = c2 at e3 e4 hcf
  generalize hgp : 49 ^ P * n = p at hcf
  have e5 : 49 ^ P * 49 * n = 49 * p := by rw [← hgp]; ring
  rw [e4, e5]
  omega

/- ## Board-fill counting -/

/-- `P0 L` never exceeds `L`: the numerator is at most `100 * L`. -/
theorem P0_le (L : ℕ) : P0 L ≤ L := by
  have h1 : 100 * (L - 2 * (Nat.log2 L + 1) - 12) ≤ 103 * L := by
    have h2 := Nat.log2_le_self L
    omega
  calc P0 L = 100 * (L - 2 * (Nat.log2 L + 1) - 12) / 103 := rfl
    _ ≤ 103 * L / 103 := Nat.div_le_div_right h1
    _ = L := Nat.mul_div_cancel_left L (by norm_num)

/-- For `k ≥ 7`, `10 * k + 46 ≤ 2 ^ k`. -/
theorem ten_mul_le_pow : ∀ k, 7 ≤ k → 10 * k + 46 ≤ 2 ^ k := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (by omega)
  | succ k ih =>
    intro h
    rcases Nat.lt_or_ge k 7 with h7 | h7'
    · have heq : k + 1 = 7 := by omega
      rw [heq]; norm_num
    · have h1 := ih h7'
      calc 10 * (k + 1) + 46 = 10 * k + 56 := by ring
        _ ≤ 2 * (10 * k + 46) := by omega
        _ = (10 * k + 46) * 2 := by ring
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 h1
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]

/-- Board-fill safety: with `n ≥ 2 ^ 96` and the machine's turn counter `t` within the
state budget, the board `n * (n - 1) / 2` holds the claimed edges (five per round pair
via `t`), a three-edge attach set per pool vertex, and four further free edges. -/
theorem board_fill {n t : ℕ} (hn : 2 ^ 96 ≤ n)
    (ht : t ≤ (P0 (Nat.log2 n) + 1) * (n + 2) + n + 2) :
    5 * t + 3 * n + 5 ≤ n * (n - 1) / 2 := by
  have hL : 96 ≤ Nat.log2 n := log2_ge_of_le hn
  have hP0 : P0 (Nat.log2 n) ≤ Nat.log2 n := P0_le _
  have hpow : 10 * Nat.log2 n + 46 ≤ 2 ^ Nat.log2 n := ten_mul_le_pow _ (by omega)
  have hnL : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hn46 : 10 * Nat.log2 n + 46 ≤ n := le_trans hpow hnL
  have hstep : (P0 (Nat.log2 n) + 1) * (n + 2) ≤ (Nat.log2 n + 1) * (n + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : (Nat.log2 n + 1) * (n + 2)
      = Nat.log2 n * n + 2 * Nat.log2 n + n + 2 := by ring
  have hkey : n * (10 * Nat.log2 n + 46) ≤ n * n := Nat.mul_le_mul_left n hn46
  rw [show n * (10 * Nat.log2 n + 46) = 10 * (Nat.log2 n * n) + 46 * n from by ring] at hkey
  rw [Nat.le_div_iff_mul_le (k := 2) (by norm_num)]
  have hmul1 : n * (n - 1) = n * n - n := by rw [Nat.mul_sub, Nat.mul_one]
  rw [hmul1]
  calc (5 * t + 3 * n + 5) * 2
      ≤ 10 * ((Nat.log2 n + 1) * (n + 2)) + 16 * n + 30 := by omega
    _ = 10 * (Nat.log2 n * n + 2 * Nat.log2 n + n + 2) + 16 * n + 30 := by rw [hexp]
    _ ≤ n * n - n := by omega
