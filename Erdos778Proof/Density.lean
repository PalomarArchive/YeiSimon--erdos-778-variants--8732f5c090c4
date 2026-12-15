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
public import Erdos778Proof.StarSucc
public import Erdos778Proof.CliqueAddThree

/-!
# Density corollaries for Erdős Problem 778

[MaSp24, Theorems 1 and 2]: the sets of board sizes on which Bob wins the clique game and the
degree game have lower density at least `3 / 4` and `2 / 3` respectively.

The succ proofs give gap conditions: for `n ≥ 25` at most one of any four consecutive integers is
a clique win (`not_alice_succ`, `not_alice_succ2`, `not_alice_add_three`), and for `n ≥ 3` at most
one of any three consecutive integers is a star win (`not_star_succ1`, `not_star_succ2`).  A
counting lemma turns a gap condition into a lower bound on the lower density of the complement;
the finitely many small `n` only lower the count by a constant and do not affect the lower
density.
-/

@[expose] public section

namespace Erdos778Proof

/-! ### Counting under a gap condition -/

/-- If from `s` on no two wins are closer than `k` apart, then fewer than `N` contain at most
`s + N / k + 1` wins. -/
lemma count_gap {P : ℕ → Prop} {s k : ℕ} (hk : 0 < k)
    (hgap : ∀ n, s ≤ n → P n → ∀ j, 0 < j → j < k → ¬ P (n + j)) (N : ℕ) :
    ({n | P n} ∩ Set.Iio N).ncard ≤ s + N / k + 1 := by
  rcases Nat.le_total s N with hs | hs
  · -- Split `[0, N)` at `s`; wins below `s` are at most `s`, wins in `[s, N)` are separated by
    -- at least `k`, so `w ↦ w / k` is injective on them and lands in `Iio (N / k + 1)`.
    have hsplit : ({n | P n} ∩ Set.Iio N : Set ℕ)
        = ({n | P n} ∩ Set.Iio s) ∪ ({n | P n} ∩ Set.Ico s N) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ico, Set.mem_union]
      constructor
      · rintro ⟨hxP, hxN⟩
        rcases Nat.lt_or_ge x s with hlt | hge
        · exact Or.inl ⟨hxP, hlt⟩
        · exact Or.inr ⟨hxP, hge, hxN⟩
      · rintro (⟨hxP, hlt⟩ | ⟨hxP, hge, hxN⟩)
        · exact ⟨hxP, lt_of_lt_of_le hlt hs⟩
        · exact ⟨hxP, hxN⟩
    have hdisj : Disjoint ({n | P n} ∩ Set.Iio s) ({n | P n} ∩ Set.Ico s N) := by
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Iio] at hx hy
      exact absurd hx.2 (Nat.not_lt.mpr hy.2.1)
    have hfinN : (Set.Iio N).Finite := Set.finite_Iio N
    have hfin1 : ({n | P n} ∩ Set.Iio s).Finite :=
      Set.Finite.subset hfinN ((Set.inter_subset_right).trans (Set.Iio_subset_Iio hs))
    have hfin2 : ({n | P n} ∩ Set.Ico s N).Finite := by
      refine Set.Finite.subset hfinN ?_
      intro x hx
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico] at hx ⊢
      exact hx.2.2
    have hcard := Set.ncard_union_eq hdisj hfin1 hfin2
    have hn1 : ({n | P n} ∩ Set.Iio s).ncard ≤ s := by
      have h := Set.ncard_le_ncard
        (Set.inter_subset_right : ({n | P n} ∩ Set.Iio s) ⊆ Set.Iio s) (Set.finite_Iio s)
      rwa [Set.ncard_Iio_nat] at h
    have hn2 : ({n | P n} ∩ Set.Ico s N).ncard ≤ N / k + 1 := by
      have hIio : (Set.Iio (N / k + 1)).ncard = N / k + 1 := Set.ncard_Iio_nat _
      rw [← hIio]
      refine Set.ncard_le_ncard_of_injOn (fun w : ℕ => w / k) ?mem ?inj (Set.finite_Iio _)
      · intro w hw
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico] at hw
        simp only [Set.mem_Iio]
        have h5 : w / k ≤ N / k := Nat.div_le_div_right (by omega)
        linarith
      · intro x hx y hy hxy
        have hxy' : x / k = y / k := hxy
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico] at hx hy
        rcases Nat.lt_trichotomy x y with hlt | heq | hgt
        · by_contra hcon
          have hylt : y < x + k := by
            by_contra hge
            push Not at hge
            have h1 : (x + k) / k = x / k + 1 := Nat.add_div_right x hk
            have h2 : (x + k) / k ≤ y / k := Nat.div_le_div_right hge
            linarith
          have h3 := hgap x hx.2.1 hx.1 (y - x) (by omega) (by omega)
          rw [show x + (y - x) = y by omega] at h3
          exact absurd hy.1 h3
        · exact heq
        · by_contra hcon
          have hxlt : x < y + k := by
            by_contra hge
            push Not at hge
            have h1 : (y + k) / k = y / k + 1 := Nat.add_div_right y hk
            have h2 : (y + k) / k ≤ x / k := Nat.div_le_div_right hge
            linarith
          have h3 := hgap y hy.2.1 hy.1 (x - y) (by omega) (by omega)
          rw [show y + (x - y) = x by omega] at h3
          exact absurd hx.1 h3
    rw [hsplit, hcard]
    linarith
  · have h1 : ({n | P n} ∩ Set.Iio N).ncard ≤ N := by
      have h := Set.ncard_le_ncard
        (Set.inter_subset_right : ({n | P n} ∩ Set.Iio N) ⊆ Set.Iio N) (Set.finite_Iio N)
      rwa [Set.ncard_Iio_nat] at h
    have h0k : 0 ≤ N / k := Nat.zero_le _
    linarith

/-! ### From gap condition to lower density -/

/-- If from `s` on no two wins are closer than `k` apart, the lower density of the complement is
at least `1 - 1 / k`. -/
lemma density_lowerBound {P : ℕ → Prop} {s k : ℕ} (hk : 0 < k)
    (hgap : ∀ n, s ≤ n → P n → ∀ j, 0 < j → j < k → ¬ P (n + j)) :
    (1 - 1 / (k : ℝ)) ≤ {n | ¬ P n}.lowerDensity := by
  have hcnt := count_gap hk hgap
  have hD : ∀ N : ℕ, 0 < N →
      (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N ≤
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N := by
    intro N hN
    have hkey : Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N
        = (((({n | ¬ P n} : Set ℕ) ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ)
          / (((Set.univ ∩ Set.Iio N).ncard : ℝ)) := rfl
    have hcomp : (({n | ¬ P n} : Set ℕ) ∩ Set.Iio N).ncard
        = N - ({n | P n} ∩ Set.Iio N).ncard := by
      have hdisj : Disjoint (({n | P n} : Set ℕ) ∩ Set.Iio N)
          (({n | ¬ P n} : Set ℕ) ∩ Set.Iio N) := by
        rw [Set.disjoint_left]
        intro x hx hy
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hy
        exact hy.1 hx.1
      have hunion : (({n | P n} : Set ℕ) ∩ Set.Iio N)
          ∪ (({n | ¬ P n} : Set ℕ) ∩ Set.Iio N) = Set.Iio N := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
        tauto
      have h2 := Set.ncard_union_eq hdisj
        (Set.Finite.subset (Set.finite_Iio N) Set.inter_subset_right)
        (Set.Finite.subset (Set.finite_Iio N) Set.inter_subset_right)
      rw [hunion, Set.ncard_Iio_nat] at h2
      omega
    have hcle : ({n | P n} ∩ Set.Iio N).ncard ≤ N := by
      have h := Set.ncard_le_ncard
        (Set.inter_subset_right : ({n | P n} ∩ Set.Iio N) ⊆ Set.Iio N) (Set.finite_Iio N)
      rwa [Set.ncard_Iio_nat] at h
    rw [hkey, Set.inter_univ, Set.univ_inter, hcomp, Nat.cast_sub hcle, Set.ncard_Iio_nat]
    have hcb : ((({n | P n} ∩ Set.Iio N).ncard : ℝ)) ≤ (s : ℝ) + ((N / k : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcnt N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hk0 : k ≠ 0 := by omega
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hNne : (N : ℝ) ≠ 0 := by
      have h : N ≠ 0 := by omega
      exact_mod_cast h
    have hNk : ((N / k : ℕ) : ℝ) * (k : ℝ) ≤ (N : ℝ) := by
      have h := Nat.div_mul_le_self N k
      have h2 : (((N / k) * k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_mul] at h2
    have hNk1 : ((N / k : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (k : ℝ) := by
      field_simp
      linarith
    have hmono : ((({n | P n} ∩ Set.Iio N).ncard : ℝ)) / (N : ℝ)
        ≤ ((s : ℝ) + ((N / k : ℕ) : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcb hNpos.le
    have hsplit : (((s : ℝ) + ((N / k : ℕ) : ℝ) + 1) / (N : ℝ))
        = (s : ℝ) / (N : ℝ) + ((N / k : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
    have hsum : ((s : ℝ) + 1) / (N : ℝ) = (s : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
    have hmove : ((N : ℝ) - (({n | P n} ∩ Set.Iio N).ncard : ℝ)) / (N : ℝ)
        = 1 - (({n | P n} ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) := by field_simp
    linarith
  have hB : ∀ᶠ N in Filter.atTop,
      (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N ≤
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hD N (by omega)
  have hu : Filter.IsBoundedUnder (fun x1 x2 : ℝ => x1 ≥ x2) Filter.atTop
      (fun N : ℕ => (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N) :=
    ⟨(1 - 1 / (k : ℝ)) - ((s : ℝ) + 1), Filter.eventually_map.mpr
      (Filter.eventually_ge_atTop 1 |>.mono fun N hN => by
        have h1 : ((s : ℝ) + 1) / N ≤ ((s : ℝ) + 1) :=
          div_le_self (by positivity) (by exact_mod_cast hN)
        linarith)⟩
  have hv : Filter.IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≥ x2) Filter.atTop
      (fun N : ℕ => Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N) := by
    refine ⟨1, fun a hav => ?_⟩
    have hav' : ∀ᶠ N : ℕ in Filter.atTop,
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N ≥ a :=
      Filter.eventually_map.mp hav
    have hle : ∀ᶠ N : ℕ in Filter.atTop,
        Set.partialDensity ({n | ¬ P n} : Set ℕ) Set.univ N ≤ 1 :=
      Filter.eventually_atTop.mpr ⟨0, fun N _ => Set.partialDensity_le_one _ _ N⟩
    obtain ⟨N, h1, h2⟩ := (hav'.and hle).exists
    exact h1.trans h2
  have h1 := Filter.liminf_le_liminf hB hu hv
  have ht : Filter.Tendsto (fun N : ℕ => (1 - 1 / (k : ℝ)) - ((s : ℝ) + 1) / N) Filter.atTop
      (nhds (1 - 1 / (k : ℝ))) := by
    have h0 : Filter.Tendsto (fun N : ℕ => ((s : ℝ) + 1) / N) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using Filter.Tendsto.const_sub _ h0
  have h2 := ht.liminf_eq
  rw [Set.lowerDensity]
  linarith

end Erdos778Proof

/-- Bob wins the clique game on $K_n$ for every $n$ in a set of board sizes of lower density
at least $3 / 4$ [MaSp24, Theorem 1]. -/
theorem clique_density_proof :
    3 / 4 ≤ {n | ¬ Erdos778.AliceWinsClique n}.lowerDensity := by
  have hgap : ∀ n : ℕ, 25 ≤ n → Erdos778.AliceWinsClique n →
      ∀ j : ℕ, 0 < j → j < 4 → ¬ Erdos778.AliceWinsClique (n + j) := by
    intro n hn hP j hj0 hj1
    rcases Nat.lt_or_ge j 1 with h0 | h0
    · exact absurd hj0 (by omega)
    rcases Nat.lt_or_ge j 2 with h1 | h1
    · rw [show j = 1 by omega]
      exact Erdos778Proof.not_alice_succ (by omega) hP
    rcases Nat.lt_or_ge j 3 with h2 | h2
    · rw [show j = 2 by omega]
      exact Erdos778Proof.not_alice_succ2 (by omega) hP
    · rw [show j = 3 by omega]
      exact Erdos778Proof.not_alice_add_three hn hP
  have h := Erdos778Proof.density_lowerBound (k := 4) (s := 25) (by omega) hgap
  rw [show (1 : ℝ) - 1 / ((4 : ℕ) : ℝ) = 3 / 4 by norm_num] at h
  exact h

/-- Bob wins the degree game on $K_n$ for every $n$ in a set of board sizes of lower density
at least $2 / 3$ [MaSp24, Theorem 2]. -/
theorem star_density_proof :
    2 / 3 ≤ {n | ¬ Erdos778.AliceWinsStar n}.lowerDensity := by
  have hgap : ∀ n : ℕ, 3 ≤ n → Erdos778.AliceWinsStar n →
      ∀ j : ℕ, 0 < j → j < 3 → ¬ Erdos778.AliceWinsStar (n + j) := by
    intro n hn hP j hj0 hj1
    rcases Nat.lt_or_ge j 1 with h0 | h0
    · exact absurd hj0 (by omega)
    rcases Nat.lt_or_ge j 2 with h1 | h1
    · rw [show j = 1 by omega]
      exact Erdos778Proof.not_star_succ1 hn hP
    · rw [show j = 2 by omega]
      exact Erdos778Proof.not_star_succ2 hn hP
  have h := Erdos778Proof.density_lowerBound (k := 3) (s := 3) (by omega) hgap
  rw [show (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) = 2 / 3 by norm_num] at h
  exact h
