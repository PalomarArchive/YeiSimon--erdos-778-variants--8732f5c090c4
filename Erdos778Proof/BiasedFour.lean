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
public import Erdos778Proof.GameCore
public import Erdos778Proof.CliqueAddThree

/-!
# Foundation for `erdos_778.variants.biased_four`

Work towards [MaSp24, Theorem 3]: Bob (the second player, claiming four edges per turn)
wins the biased clique game on `K_n` for all sufficiently large `n`.  Following [MaSp24,
Proposition 13] (with `p = 1`, `s = 1`, `t = 3`), Bob splits each turn into one
Erdos-Selfridge blocker edge (keeping Alice below a `K_k` for `k = 2*⌊log₂ n⌋ + 3`, via
the potential `esPhi`) and three builder edges (Gebauer's clique-building strategy).
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778
open scoped Nat

/- ## Unfolding the biased game (`p = 1`, `q = 4`) -/

/-- One-step unfolding of `FirstWins` for the biased game with `p = 1`, `q = 4`. -/
theorem bfirstwins_succ {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (b : Bool) (X Y : Finset (Sym2 (Fin n))) (j : ℕ) :
    FirstWins n 1 4 win (j + 1) b X Y =
      if boardEdges n \ (X ∪ Y) = ∅ then win X Y
      else if b then
        ∃ S ⊆ boardEdges n \ (X ∪ Y),
          S.card = min 1 (boardEdges n \ (X ∪ Y)).card ∧
            FirstWins n 1 4 win j false (X ∪ S) Y
      else
        ∀ S ⊆ boardEdges n \ (X ∪ Y),
          S.card = min 4 (boardEdges n \ (X ∪ Y)).card →
            FirstWins n 1 4 win j true X (Y ∪ S) := rfl

/-- If the board is full, the biased game value is just the win condition. -/
theorem bfirstwins_free_empty {n j : ℕ} {b : Bool} {X Y : Finset (Sym2 (Fin n))}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hfree : boardEdges n \ (X ∪ Y) = ∅) :
    FirstWins n 1 4 win j b X Y ↔ win X Y := by
  cases j with
  | zero => exact Iff.rfl
  | succ j =>
    rw [bfirstwins_succ, if_pos hfree]

/-- On Alice's turn every legal move is a single edge. -/
theorem bmove_card1 {n : ℕ} {free S : Finset (Sym2 (Fin n))} (hfree : 0 < free.card)
    (hS : S.card = min 1 free.card) : S.card = 1 := by
  rw [hS, Nat.min_eq_left (by omega)]

/-- Bob's legal move has either four edges or all remaining edges. -/
theorem bmove_card4 {n : ℕ} {free S : Finset (Sym2 (Fin n))}
    (hS : S.card = min 4 free.card) :
    S.card = 4 ∧ 4 ≤ free.card ∨ S.card = free.card ∧ free.card ≤ 4 := by
  rcases Nat.lt_or_ge free.card 4 with h | h
  · right
    rw [hS, Nat.min_eq_right (by omega)]
    exact ⟨by omega, by omega⟩
  · left
    rw [hS, Nat.min_eq_left h]
    exact ⟨rfl, h⟩

/- ## The edge set of a clique candidate -/

/-- The edges of the complete graph on the vertex set `K`, as edges of `Fin n`. -/
def KE {n : ℕ} (K : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((⊤ : SimpleGraph {x // x ∈ K}).edgeFinset).image (fun e => Sym2.map Subtype.val e)

/-- Membership in `KE K` in terms of endpoints. -/
theorem mem_KE_iff {n : ℕ} {K : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ KE K ↔ ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ e = s(a, b) := by
  constructor
  · intro h
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a, b, rfl⟩ := sym2_eq_pair e'
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he'
    exact ⟨a.val, a.2, b.val, b.2, fun h => he' (Subtype.ext h), by rw [Sym2.map_mk]⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine Finset.mem_image.mpr ⟨s((⟨a, ha⟩ : {x // x ∈ K}), (⟨b, hb⟩ : {x // x ∈ K})), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h => hab (congrArg Subtype.val h)
    · rw [Sym2.map_mk]

/-- The number of edges inside `K` is the binomial coefficient `C(|K|, 2)`. -/
theorem KE_card {n : ℕ} (K : Finset (Fin n)) :
    (KE K).card = (K.card).choose 2 := by
  rw [KE, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

/-- Clique edges are board edges. -/
theorem KE_subset_board {n : ℕ} (K : Finset (Fin n)) : KE K ⊆ boardEdges n := by
  intro e he
  rw [mem_KE_iff] at he
  obtain ⟨a, -, b, -, hab, rfl⟩ := he
  exact mem_boardEdges_iff.mpr ⟨a, b, hab, rfl⟩

/- ## The Erdős–Selfridge blocker potential -/

/-- The `k`-subsets of the vertex set of `K_n`. -/
abbrev esFam (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- The number of edges inside `K` not yet claimed by red. -/
def esMiss {n : ℕ} (red : Finset (Sym2 (Fin n))) (K : Finset (Fin n)) : ℕ :=
  (KE K \ red).card

/-- The Erdős–Selfridge blocker potential: over all `k`-subsets `K`, an alive clique
(no blue edge inside) contributes `(1/2)^(# edges of K not yet red)`. -/
def esPhi {n k : ℕ} (red blue : Finset (Sym2 (Fin n))) : ℚ :=
  (esFam n k).sum fun K => if (KE K ∩ blue = ∅) then (1 / 2 : ℚ) ^ (esMiss red K) else 0

/-- The number of vertices in the clique blocked by the Erdős–Selfridge strategy. -/
def bk (n : ℕ) : ℕ := 2 * Nat.log 2 n + 3

/-- The Erdős–Selfridge criterion `C(n,k) · (1/2)^{C(k,2)} < 1/2` for `k = bk n`. -/
theorem es_criterion (n : ℕ) :
    (n.choose (bk n) : ℚ) * (1 / 2 : ℚ) ^ ((bk n) * (bk n - 1) / 2) < 1 / 2 := by
  unfold bk
  obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 n = L := ⟨_, rfl⟩
  rw [hL]
  set k := 2 * L + 3 with hk
  have hk3 : 3 ≤ k := by omega
  have hexp : k * (k - 1) / 2 = k * (L + 1) := by
    have e1 : k - 1 = 2 * (L + 1) := by omega
    have h2 : k * (k - 1) = 2 * (k * (L + 1)) := by rw [e1]; ring
    omega
  rw [hexp]
  have hn2 : n < 2 ^ (L + 1) := by
    rw [← hL]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 : (n : ℚ) ^ k ≤ (2 : ℚ) ^ (k * (L + 1)) := by
    have h := Nat.pow_le_pow_left hn2.le k
    rw [← Nat.pow_mul, Nat.mul_comm (L + 1) k] at h
    exact_mod_cast h
  have hW1 : ∀ m : ℕ, ((2 : ℚ) ^ m) * ((1 / 2 : ℚ) ^ m) = 1 := by
    intro m
    rw [← mul_pow, one_div, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_pow]
  have hWpos : 0 ≤ (1 / 2 : ℚ) ^ (k * (L + 1)) := by positivity
  have hfac : (6 : ℚ) ≤ (k ! : ℚ) := by
    have h6 : (3 : ℕ)! = 6 := rfl
    have h := Nat.factorial_le hk3
    rw [h6] at h
    exact_mod_cast h
  have hkF0 : 0 < (k ! : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have hkF : (k ! : ℚ) ≠ 0 := ne_of_gt hkF0
  have h3 : ((n.choose k : ℚ)) ≤ (n : ℚ) ^ k / (k ! : ℚ) := Nat.choose_le_pow_div k n
  have hprod : (n : ℚ) ^ k / (k ! : ℚ) * (1 / 2 : ℚ) ^ (k * (L + 1)) ≤ (1 : ℚ) / (k ! : ℚ) := by
    have key : (n : ℚ) ^ k * (1 / 2 : ℚ) ^ (k * (L + 1)) ≤ 1 := by
      calc (n : ℚ) ^ k * (1 / 2 : ℚ) ^ (k * (L + 1))
          ≤ (2 : ℚ) ^ (k * (L + 1)) * (1 / 2 : ℚ) ^ (k * (L + 1)) :=
            mul_le_mul_of_nonneg_right h1 hWpos
        _ = 1 := hW1 _
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hkF0]
    exact key
  calc (n.choose k : ℚ) * (1 / 2 : ℚ) ^ (k * (L + 1))
      ≤ (n : ℚ) ^ k / (k ! : ℚ) * (1 / 2 : ℚ) ^ (k * (L + 1)) :=
        mul_le_mul_of_nonneg_right h3 hWpos
    _ ≤ (1 : ℚ) / (k ! : ℚ) := hprod
    _ ≤ (1 : ℚ) / 6 := one_div_le_one_div_of_le (by norm_num) hfac
    _ < 1 / 2 := by norm_num

/-- The initial potential (empty red and blue) is below `1/2`. -/
theorem esPhi_empty_lt {n : ℕ} :
    esPhi (k := bk n) (∅ : Finset (Sym2 (Fin n))) ∅ < 1 / 2 := by
  have hcard : (esFam n (bk n)).card = n.choose (bk n) := by
    unfold esFam
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hK : ∀ K ∈ esFam n (bk n),
      (if (KE K ∩ (∅ : Finset (Sym2 (Fin n))) = ∅) then (1 / 2 : ℚ) ^ (esMiss ∅ K) else 0)
        = (1 / 2 : ℚ) ^ ((bk n) * (bk n - 1) / 2) := by
    intro K hKm
    rw [if_pos (by simp)]
    have hm : esMiss ∅ K = (bk n) * (bk n - 1) / 2 := by
      unfold esMiss
      rw [Finset.sdiff_empty, KE_card, Nat.choose_two_right,
        show K.card = bk n from (Finset.mem_powersetCard.mp hKm).2]
    rw [hm]
  calc esPhi (k := bk n) (∅ : Finset (Sym2 (Fin n))) ∅
      = (esFam n (bk n)).sum fun _ => ((1 / 2 : ℚ) ^ ((bk n) * (bk n - 1) / 2)) :=
        Finset.sum_congr rfl hK
    _ = (esFam n (bk n)).card • ((1 / 2 : ℚ) ^ ((bk n) * (bk n - 1) / 2)) :=
        Finset.sum_const _
    _ = ((esFam n (bk n)).card : ℚ) * ((1 / 2 : ℚ) ^ ((bk n) * (bk n - 1) / 2)) :=
        nsmul_eq_mul _ _
    _ = (n.choose (bk n) : ℚ) * ((1 / 2 : ℚ) ^ ((bk n) * (bk n - 1) / 2)) := by rw [hcard]
    _ < 1 / 2 := es_criterion n

/- ## Round dynamics of the blocker potential

The Erdős–Selfridge mechanism [ErSe73]: the "value" of a free edge `e` is `esGain X Y e`,
the total weight of alive candidates containing `e`.  Alice claiming `e` adds exactly
`esGain X Y e` to the potential; Bob then claims the free edge of maximal value, which
removes at least as much weight as Alice's *next* claim ever can (her next edge is still
free and was not maximal).  So the potential after each of Alice's moves never increases,
and starts below `1` since a candidate with all edges red has weight `1`. -/

/-- If an intersection is empty, no element lies in both parts. -/
theorem mem_inter_empty {α : Type*} [DecidableEq α] {S T : Finset α} (h : S ∩ T = ∅)
    {x : α} (hxS : x ∈ S) (hxT : x ∈ T) : False :=
  Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr h) hxS hxT

/-- Criterion for an intersection to be empty. -/
theorem inter_empty {α : Type*} [DecidableEq α] {S T : Finset α}
    (h : ∀ x ∈ S, x ∉ T) : S ∩ T = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr h)

/-- The blocker weight of one clique candidate `K`. -/
def esW {n : ℕ} (X Y : Finset (Sym2 (Fin n))) (K : Finset (Fin n)) : ℚ :=
  if KE K ∩ Y = ∅ then (1 / 2 : ℚ) ^ (esMiss X K) else 0

theorem esPhi_eq {n k : ℕ} (X Y : Finset (Sym2 (Fin n))) :
    esPhi (red := X) (k := k) Y = (esFam n k).sum (esW X Y) := rfl

theorem esW_nonneg {n : ℕ} (X Y : Finset (Sym2 (Fin n))) (K : Finset (Fin n)) :
    0 ≤ esW X Y K := by
  unfold esW
  split <;> positivity

theorem esPhi_nonneg {n k : ℕ} (X Y : Finset (Sym2 (Fin n))) :
    0 ≤ esPhi (red := X) (k := k) Y := by
  rw [esPhi_eq]
  exact Finset.sum_nonneg fun K _ => esW_nonneg X Y K

/-- Extra blue edges never increase the weight of a candidate. -/
theorem esW_mono_blue {n : ℕ} {X Y Y' : Finset (Sym2 (Fin n))} (h : Y ⊆ Y')
    (K : Finset (Fin n)) : esW X Y' K ≤ esW X Y K := by
  unfold esW
  by_cases hY' : KE K ∩ Y' = ∅
  · have hY : KE K ∩ Y = ∅ :=
      inter_empty fun x hx1 hx2 => mem_inter_empty hY' hx1 (h hx2)
    rw [if_pos hY', if_pos hY]
  · rw [if_neg hY']
    exact esW_nonneg X Y K

theorem esPhi_mono_blue {n k : ℕ} {X Y Y' : Finset (Sym2 (Fin n))} (h : Y ⊆ Y') :
    esPhi (red := X) (k := k) Y' ≤ esPhi (red := X) (k := k) Y := by
  rw [esPhi_eq, esPhi_eq]
  exact Finset.sum_le_sum fun K _ => esW_mono_blue h K

/-- The value of the free edge `e`: total weight of alive candidates containing `e`.
This is Alice's potential gain from claiming `e`, and the quantity maximized by the
Erdős–Selfridge blocker. -/
def esGain {n k : ℕ} (X Y : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : ℚ :=
  (esFam n k).sum fun K => if (KE K ∩ Y = ∅ ∧ e ∈ KE K) then esW X Y K else 0

theorem esGain_nonneg {n k : ℕ} (X Y : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    0 ≤ esGain (k := k) X Y e := by
  rw [esGain]
  refine Finset.sum_nonneg fun K _ => ?_
  by_cases hA : KE K ∩ Y = ∅ ∧ e ∈ KE K
  · rw [if_pos hA]
    exact esW_nonneg X Y K
  · rw [if_neg hA]

theorem esGain_le {n k : ℕ} (X Y : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    esGain (k := k) X Y e ≤ esPhi (red := X) (k := k) Y := by
  rw [esGain, esPhi_eq]
  refine Finset.sum_le_sum fun K _ => ?_
  by_cases hA : KE K ∩ Y = ∅ ∧ e ∈ KE K
  · rw [if_pos hA]
  · rw [if_neg hA]
    exact esW_nonneg X Y K

/-- Blue edges only decrease the value of an edge. -/
theorem esGain_mono_blue {n k : ℕ} {X : Finset (Sym2 (Fin n))} {Y Y' : Finset (Sym2 (Fin n))}
    (h : Y ⊆ Y') (e : Sym2 (Fin n)) :
    esGain (k := k) X Y' e ≤ esGain (k := k) X Y e := by
  rw [esGain, esGain]
  refine Finset.sum_le_sum fun K _ => ?_
  by_cases hA : KE K ∩ Y' = ∅ ∧ e ∈ KE K
  · have hY : KE K ∩ Y = ∅ :=
      inter_empty fun x hx1 hx2 => mem_inter_empty hA.1 hx1 (h hx2)
    rw [if_pos hA, if_pos (⟨hY, hA.2⟩ : KE K ∩ Y = ∅ ∧ e ∈ KE K)]
    exact esW_mono_blue h K
  · by_cases hB : KE K ∩ Y = ∅ ∧ e ∈ KE K
    · rw [if_neg hA, if_pos hB]
      exact esW_nonneg X Y K
    · rw [if_neg hA, if_neg hB]

/- ## Alice's move: the potential gain is exactly the value of the edge -/

/-- Doubling a power of one half. -/
theorem two_mul_pow_half {m : ℕ} (hm : 0 < m) : (2 : ℚ) * (1 / 2) ^ m = (1 / 2) ^ (m - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- Claiming the edge `e` inside `K` removes exactly one candidate edge from `K`. -/
theorem esMiss_add {n : ℕ} {X : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} {K : Finset (Fin n)}
    (heK : e ∈ KE K) (heX : e ∉ X) : esMiss (X ∪ {e}) K = esMiss X K - 1 := by
  unfold esMiss
  rw [show KE K \ (X ∪ {e}) = (KE K \ X).erase e from by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        tauto,
      Finset.card_erase_of_mem (show e ∈ KE K \ X from Finset.mem_sdiff.mpr ⟨heK, heX⟩)]

/-- Per-candidate form of Alice's move. -/
theorem esW_add_gain {n : ℕ} {X Y : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    {K : Finset (Fin n)} (hfree : e ∈ boardEdges n \ (X ∪ Y)) :
    esW (X ∪ {e}) Y K
      = esW X Y K + (if (KE K ∩ Y = ∅ ∧ e ∈ KE K) then esW X Y K else 0) := by
  have heX : e ∉ X := fun hx => (Finset.mem_sdiff.mp hfree).2 (Finset.mem_union_left _ hx)
  unfold esW
  by_cases hY : KE K ∩ Y = ∅
  · by_cases heK : e ∈ KE K
    · have hm1 : 0 < esMiss X K :=
        Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heK, heX⟩⟩
      have hme : esMiss (X ∪ {e}) K = esMiss X K - 1 := esMiss_add heK heX
      rw [if_pos hY, if_pos hY, if_pos (⟨hY, heK⟩ : KE K ∩ Y = ∅ ∧ e ∈ KE K), hme,
        ← two_mul_pow_half hm1]
      ring
    · have hmiss : esMiss (X ∪ {e}) K = esMiss X K := by
        unfold esMiss
        rw [show KE K \ (X ∪ {e}) = KE K \ X from by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          refine ⟨fun h => ⟨h.1, fun hc => h.2 (Or.inl hc)⟩, fun h => ⟨h.1, fun hOr => ?_⟩⟩
          rcases hOr with hc | hc
          · exact h.2 hc
          · have : e ∈ KE K := hc ▸ h.1
            exact heK this]
      rw [if_pos hY, if_pos hY, if_neg (fun h : KE K ∩ Y = ∅ ∧ e ∈ KE K => heK h.2), hmiss,
        add_zero]
  · rw [if_neg hY, if_neg hY, if_neg (fun h : KE K ∩ Y = ∅ ∧ e ∈ KE K => hY h.1), zero_add]

/-- Claiming the edge `e` changes the potential by exactly the value of `e`. -/
theorem esPhi_add_gain {n k : ℕ} {X Y : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (hfree : e ∈ boardEdges n \ (X ∪ Y)) :
    esPhi (red := X ∪ {e}) (k := k) Y = esPhi (red := X) (k := k) Y + esGain (k := k) X Y e := by
  rw [esPhi_eq, esPhi_eq, esGain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  exact esW_add_gain hfree

/-- Per-candidate form of Bob's move. -/
theorem esW_sub_gain {n : ℕ} {X Y : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)}
    {K : Finset (Fin n)} :
    esW X (Y ∪ {f}) K + (if (KE K ∩ Y = ∅ ∧ f ∈ KE K) then esW X Y K else 0) = esW X Y K := by
  unfold esW
  by_cases hY : KE K ∩ Y = ∅
  · by_cases hfK : f ∈ KE K
    · have hne : KE K ∩ (Y ∪ {f}) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp
          (⟨f, Finset.mem_inter.mpr ⟨hfK, Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩⟩ :
            (KE K ∩ (Y ∪ {f})).Nonempty)
      rw [if_neg (fun h => hne h), if_pos (⟨hY, hfK⟩ : KE K ∩ Y = ∅ ∧ f ∈ KE K), if_pos hY,
        zero_add]
    · have hYf : KE K ∩ (Y ∪ {f}) = ∅ :=
        inter_empty fun x hx1 hx2 => by
          rcases Finset.mem_union.mp hx2 with hx2' | hx2'
          · exact mem_inter_empty hY hx1 hx2'
          · rw [Finset.mem_singleton.mp hx2'] at hx1
            exact hfK hx1
      rw [if_pos hYf, if_neg (fun h : KE K ∩ Y = ∅ ∧ f ∈ KE K => hfK h.2), if_pos hY, add_zero]
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hY
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    have hne : KE K ∩ (Y ∪ {f}) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp
        (⟨x, Finset.mem_inter.mpr ⟨hx1, Finset.mem_union_left _ hx2⟩⟩ :
          (KE K ∩ (Y ∪ {f})).Nonempty)
    rw [if_neg (fun h => hne h), if_neg (fun h : KE K ∩ Y = ∅ ∧ f ∈ KE K => hY h.1), if_neg hY,
      zero_add]

/-- Bob claiming the edge `f` (free or not) removes exactly the value of `f`:
every alive candidate containing `f` dies, the others keep their weight. -/
theorem esPhi_sub_gain {n k : ℕ} {X Y : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)} :
    esPhi (red := X) (k := k) (Y ∪ {f}) + esGain (k := k) X Y f = esPhi (red := X) (k := k) Y := by
  rw [esPhi_eq, esPhi_eq, esGain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  exact esW_sub_gain

/-- Alice's move at most doubles the potential. -/
theorem esPhi_double {n k : ℕ} {X Y : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (hfree : e ∈ boardEdges n \ (X ∪ Y)) :
    esPhi (red := X ∪ {e}) (k := k) Y ≤ 2 * esPhi (red := X) (k := k) Y := by
  rw [esPhi_add_gain hfree]
  have h1 := esGain_le (k := k) X Y e
  have h0 := esPhi_nonneg (k := k) X Y
  linarith

/- ## The blocker terminal bound -/

/-- If red and blue are disjoint and red has completed a clique on `k` vertices, the
blocker potential is at least one. -/
theorem phi_ge_of_clique {n k : ℕ} {X Y : Finset (Sym2 (Fin n))} {K : Finset (Fin n)}
    (hXY : X ∩ Y = ∅) (hcl : (graphOf X).IsClique ↑K) (hk : K.card = k) :
    1 ≤ esPhi (red := X) (k := k) Y := by
  have hsub : KE K ⊆ X := by
    intro e he
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_KE_iff.mp he
    exact edge_of_adj (hcl ha hb hab)
  have h0 : KE K \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hY : KE K ∩ Y = ∅ := by
    refine inter_empty fun e he1 he2 => ?_
    exact mem_inter_empty hXY (hsub he1) he2
  have hmem : K ∈ esFam n k := by
    rw [esFam, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hk⟩
  have hw : esW X Y K = 1 := by
    unfold esW
    rw [if_pos hY, show esMiss X K = 0 from by
      unfold esMiss
      rw [h0, Finset.card_empty], pow_zero]
  calc 1 = esW X Y K := hw.symm
    _ ≤ (esFam n k).sum (esW X Y) :=
      Finset.single_le_sum (f := esW X Y) (fun K _ => esW_nonneg X Y K) hmem
    _ = esPhi (red := X) (k := k) Y := (esPhi_eq X Y).symm

/-- At any position with disjoint hands and blocker potential below one, red has no
clique on `k` vertices. -/
theorem terminal_red_bound {n k : ℕ} {X Y : Finset (Sym2 (Fin n))} (hXY : X ∩ Y = ∅)
    (hΦ : esPhi (red := X) (k := k) Y < 1) : (graphOf X).cliqueNum < k := by
  by_contra hge
  have hkle : k ≤ (graphOf X).cliqueNum := Nat.not_lt.mp hge
  obtain ⟨C, hC⟩ := (graphOf X).exists_isNClique_cliqueNum
  have hCk : k ≤ C.card := by
    have h1 : C.card = (graphOf X).cliqueNum := hC.card_eq
    omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hCk
  have hclK : (graphOf X).IsClique ↑K := by
    refine isClique_pairwise ?_
    intro x y hx hy hne
    exact edge_of_adj (hC.isClique (Finset.mem_coe.mpr (hKsub hx))
      (Finset.mem_coe.mpr (hKsub hy)) hne)
  have hΦ1 : 1 ≤ esPhi (red := X) (k := k) Y := phi_ge_of_clique hXY hclK hKcard
  exact absurd hΦ1 (not_le.mpr hΦ)

/-- Bob claiming a set `S` containing `f` removes at least the value of `f`. -/
theorem esPhi_sub_of_mem {n k : ℕ} {X Y : Finset (Sym2 (Fin n))} (S : Finset (Sym2 (Fin n)))
    {f : Sym2 (Fin n)} (hf : f ∈ S) :
    esPhi (red := X) (k := k) (Y ∪ S) ≤ esPhi (red := X) (k := k) Y - esGain (k := k) X Y f := by
  revert hf
  induction S using Finset.induction with
  | empty => exact fun hf => absurd hf (Finset.notMem_empty f)
  | insert g T hgT ih =>
    intro hf
    rcases Finset.mem_insert.mp hf with rfl | hfT
    · have h1 : esPhi (red := X) (k := k) (Y ∪ insert f T)
        ≤ esPhi (red := X) (k := k) (Y ∪ {f}) :=
        esPhi_mono_blue (by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · exact Finset.mem_union_right _ (by
              rw [Finset.mem_singleton.mp hx]
              exact Finset.mem_insert_self f T))
      have h2 : esPhi (red := X) (k := k) (Y ∪ {f}) + esGain (k := k) X Y f
          = esPhi (red := X) (k := k) Y := esPhi_sub_gain
      linarith
    · have h1 : esPhi (red := X) (k := k) (Y ∪ insert g T)
        ≤ esPhi (red := X) (k := k) (Y ∪ T) :=
        esPhi_mono_blue (by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ hx
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hx))
      have h2 := ih hfT
      linarith

/- ## The master induction -/

/-- The Erdős–Selfridge blocker plus an abstract builder companion win the biased game
with `p = 1` and `q = 4`.

The builder enters through two predicates.  `Inv` is a Y-only invariant: it is threaded
through Alice's moves unchanged.  `Pool` is an X-dependent companion carrying the
builder's pool bookkeeping; it is transformed (not preserved) by Alice's moves via
`hPoolT`, and `hmove` must re-establish it for Bob's child node.  Both `hmove` and
`hterm` additionally require the turn budget `4 * X.card ≤ Y.card + 4`, which holds
along every real play because Alice claims one edge per turn while Bob claims at least
one; the conclusion threads it as `hB`, with a strong form `4 * X.card ≤ Y.card`
available at Bob-to-move nodes (where the next Alice move must still be absorbed).
The bookkeeping hypothesis `hboard` and the fuel bound `hcount` hold along every play
started from the empty position with fuel `(boardEdges n).card`. -/
theorem bob_main {n : ℕ}
    (Inv : Finset (Sym2 (Fin n)) → Prop)
    (Pool : Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (hPoolT : ∀ X Y : Finset (Sym2 (Fin n)), ∀ e ∈ boardEdges n \ (X ∪ Y),
      Pool true X Y → Pool false (X ∪ {e}) Y)
    (hmove : ∀ X Y : Finset (Sym2 (Fin n)), X ∩ Y = ∅ →
      4 * X.card ≤ Y.card + 4 → Pool false X Y → Inv Y →
      boardEdges n \ (X ∪ Y) ≠ ∅ →
      ∃ S ⊆ boardEdges n \ (X ∪ Y), S.card = min 4 (boardEdges n \ (X ∪ Y)).card ∧
        Inv (Y ∪ S) ∧ Pool true X (Y ∪ S) ∧
        ∃ f ∈ S, ∀ e ∈ boardEdges n \ (X ∪ Y),
          esGain (k := bk n) X Y e ≤ esGain (k := bk n) X Y f)
    (hterm : ∀ (b : Bool) (X Y : Finset (Sym2 (Fin n))), X ∩ Y = ∅ →
      4 * X.card ≤ Y.card + 4 → Pool b X Y → Inv Y →
      boardEdges n \ (X ∪ Y) = ∅ → bk n ≤ (graphOf Y).cliqueNum) :
    ∀ (j : ℕ) (b : Bool) (X Y : Finset (Sym2 (Fin n))),
      X ∪ Y ⊆ boardEdges n →
      (boardEdges n).card ≤ j + (X ∪ Y).card →
      X ∩ Y = ∅ →
      4 * X.card ≤ Y.card + 4 ∧
        (b = true → boardEdges n \ (X ∪ Y) ≠ ∅ → 4 * X.card ≤ Y.card) →
      esPhi (red := X) (k := bk n) Y < 1 →
      (b = true → ∀ e ∈ boardEdges n \ (X ∪ Y), esPhi (red := X ∪ {e}) (k := bk n) Y < 1) →
      Inv Y → Pool b X Y →
      ¬ FirstWins n 1 4
        (fun red blue ↦ (graphOf blue).cliqueNum ≤ (graphOf red).cliqueNum) j b X Y := by
  intro j
  induction j with
  | zero =>
    intro b X Y hboard hcount hXY hB hΦ _ hInv hPool hw
    have hw' : (graphOf Y).cliqueNum ≤ (graphOf X).cliqueNum := hw
    have hfull : boardEdges n \ (X ∪ Y) = ∅ := by
      have h2 : X ∪ Y = boardEdges n :=
        Finset.eq_of_subset_of_card_le hboard (by omega)
      rw [h2, Finset.sdiff_self]
    have hb := hterm b X Y hXY hB.1 hPool hInv hfull
    have hr := terminal_red_bound hXY hΦ
    omega
  | succ j ih =>
    intro b X Y hboard hcount hXY hB hΦ hnext hInv hPool
    rw [bfirstwins_succ]
    by_cases hfree : boardEdges n \ (X ∪ Y) = ∅
    · rw [if_pos hfree]
      intro hw
      have hw' : (graphOf Y).cliqueNum ≤ (graphOf X).cliqueNum := hw
      have hb := hterm b X Y hXY hB.1 hPool hInv hfree
      have hr := terminal_red_bound hXY hΦ
      omega
    · rw [if_neg hfree]
      cases b with
      | true =>
        rw [if_pos rfl]
        rintro ⟨S, hSsub, hScard, hcont⟩
        have hpos : 0 < (boardEdges n \ (X ∪ Y)).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
        have h1 : S.card = 1 := bmove_card1 hpos hScard
        obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
        have hefree : e ∈ boardEdges n \ (X ∪ Y) := hSsub (Finset.mem_singleton.mpr rfl)
        have heXUY : e ∉ X ∪ Y := (Finset.mem_sdiff.mp hefree).2
        have heY : e ∉ Y := fun hmem => heXUY (Finset.mem_union_right _ hmem)
        have hdisjB : (X ∪ {e}) ∩ Y = ∅ := by
          rw [Finset.union_inter_distrib_right, hXY, Finset.singleton_inter_of_notMem heY,
            Finset.empty_union]
        have hboardB : (X ∪ {e}) ∪ Y ⊆ boardEdges n := by
          intro t ht
          rcases Finset.mem_union.mp ht with ht' | ht'
          · rcases Finset.mem_union.mp ht' with ht2 | ht2
            · exact hboard (Finset.mem_union_left Y ht2)
            · rw [Finset.mem_singleton.mp ht2]
              exact (Finset.mem_sdiff.mp hefree).1
          · exact hboard (Finset.mem_union_right X ht')
        have hcountB : (boardEdges n).card ≤ j + ((X ∪ {e}) ∪ Y).card := by
          have hdisj : Disjoint (X ∪ Y) ({e} : Finset (Sym2 (Fin n))) :=
            Finset.disjoint_singleton_right.mpr heXUY
          have hcard : ((X ∪ {e}) ∪ Y).card = (X ∪ Y).card + 1 := by
            rw [Finset.union_right_comm, Finset.card_union_of_disjoint hdisj,
              Finset.card_singleton]
          omega
        have hΦB : esPhi (red := X ∪ {e}) (k := bk n) Y < 1 := hnext rfl e hefree
        have heX : e ∉ X := fun hmem => heXUY (Finset.mem_union.mpr (Or.inl hmem))
        have hcardX : (X ∪ {e}).card = X.card + 1 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr heX),
            Finset.card_singleton]
        have hstrong : 4 * X.card ≤ Y.card := hB.2 rfl hfree
        have hB' : 4 * (X ∪ {e}).card ≤ Y.card + 4 ∧
            (false = true → boardEdges n \ ((X ∪ {e}) ∪ Y) ≠ ∅ →
              4 * (X ∪ {e}).card ≤ Y.card) :=
          ⟨by omega, fun hb => Bool.noConfusion hb⟩
        have hPoolB := hPoolT X Y e hefree hPool
        exact ih false (X ∪ {e}) Y hboardB hcountB hdisjB hB' hΦB
          (fun hb => Bool.noConfusion hb) hInv hPoolB hcont
      | false =>
        rw [if_neg Bool.false_ne_true]
        intro hAll
        obtain ⟨S, hSsub, hScard, hInvS, hPoolS, f, hfS, hargmax⟩ :=
          hmove X Y hXY hB.1 hPool hInv hfree
        have hmove1 := hAll S hSsub hScard
        have hdisjA : X ∩ (Y ∪ S) = ∅ :=
          inter_empty fun x hx1 hx2 => by
            rcases Finset.mem_union.mp hx2 with hx2' | hx2'
            · exact mem_inter_empty hXY hx1 hx2'
            · exact (Finset.mem_sdiff.mp (hSsub hx2')).2
                (Finset.mem_union.mpr (Or.inl hx1))
        have hboardA : X ∪ (Y ∪ S) ⊆ boardEdges n := by
          intro t ht
          rcases Finset.mem_union.mp ht with ht' | ht'
          · exact hboard (Finset.mem_union_left Y ht')
          · rcases Finset.mem_union.mp ht' with ht2 | ht2
            · exact hboard (Finset.mem_union_right X ht2)
            · exact (Finset.mem_sdiff.mp (hSsub ht2)).1
        have hcountA : (boardEdges n).card ≤ j + (X ∪ (Y ∪ S)).card := by
          have hSYdisj : (X ∪ Y) ∩ S = ∅ :=
            inter_empty fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (hSsub hx2)).2 (by
                rcases Finset.mem_union.mp hx1 with h | h
                · exact Finset.mem_union_left Y h
                · exact Finset.mem_union_right X h)
          have hcard : (X ∪ (Y ∪ S)).card = (X ∪ Y).card + S.card := by
            rw [← Finset.union_assoc]
            exact Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hSYdisj)
          have hS1 : 1 ≤ S.card := by
            rw [hScard]
            have hpos : 0 < (boardEdges n \ (X ∪ Y)).card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
            omega
          omega
        have hΦS : esPhi (red := X) (k := bk n) (Y ∪ S) < 1 := by
          have h1 := esPhi_sub_of_mem (X := X) (Y := Y) (k := bk n) S hfS
          have h2 := esGain_nonneg (k := bk n) X Y f
          linarith
        have hnextA : ∀ e' ∈ boardEdges n \ (X ∪ (Y ∪ S)),
            esPhi (red := X ∪ {e'}) (k := bk n) (Y ∪ S) < 1 := by
          intro e' he'
          have hsub1 : boardEdges n \ (X ∪ (Y ∪ S)) ⊆ boardEdges n \ (X ∪ Y) := by
            intro t ht
            have ht1 : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht).1
            have ht2 : t ∉ X ∪ (Y ∪ S) := (Finset.mem_sdiff.mp ht).2
            refine Finset.mem_sdiff.mpr ⟨ht1, fun hmem => ht2 ?_⟩
            rcases Finset.mem_union.mp hmem with h | h
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
          have hgain1 : esPhi (red := X ∪ {e'}) (k := bk n) (Y ∪ S)
              = esPhi (red := X) (k := bk n) (Y ∪ S) + esGain (k := bk n) X (Y ∪ S) e' :=
            esPhi_add_gain he'
          have hgain2 : esGain (k := bk n) X (Y ∪ S) e' ≤ esGain (k := bk n) X Y e' :=
            esGain_mono_blue (Finset.subset_union_left) e'
          have hgain3 : esGain (k := bk n) X Y e' ≤ esGain (k := bk n) X Y f :=
            hargmax e' (hsub1 he')
          have hsub2 := esPhi_sub_of_mem (X := X) (Y := Y) (k := bk n) S hfS
          linarith
        have hYSempty : Y ∩ S = ∅ :=
          inter_empty fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (hSsub hx2)).2 (Finset.mem_union.mpr (Or.inr hx1))
        have hcardYS : (Y ∪ S).card = Y.card + S.card :=
          Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hYSempty)
        have hS4 : boardEdges n \ (X ∪ (Y ∪ S)) ≠ ∅ → S.card = 4 := by
          intro hfree'
          rcases Nat.lt_or_ge (boardEdges n \ (X ∪ Y)).card 4 with hlt | hge
          · have hSfree : S = boardEdges n \ (X ∪ Y) :=
              Finset.eq_of_subset_of_card_le hSsub (by rw [hScard]; omega)
            obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hfree'
            have htfree : t ∈ boardEdges n \ (X ∪ Y) :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ht).1, fun hmem =>
                (Finset.mem_sdiff.mp ht).2
                  ((Finset.mem_union.mp hmem).elim
                    (fun h => Finset.mem_union_left (Y ∪ S) h)
                    (fun h => Finset.mem_union_right X (Finset.mem_union_left S h)))⟩
            exact absurd (hSfree ▸ htfree) fun hmem => (Finset.mem_sdiff.mp ht).2
              (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hmem))))
          · rw [hScard, Nat.min_eq_left hge]
        have hB'' : 4 * X.card ≤ (Y ∪ S).card + 4 ∧
            (true = true → boardEdges n \ (X ∪ (Y ∪ S)) ≠ ∅ →
              4 * X.card ≤ (Y ∪ S).card) := by
          refine ⟨?_, ?_⟩
          · rw [hcardYS]
            omega
          · intro _ hfree''
            have hsub : boardEdges n \ (X ∪ (Y ∪ S)) ⊆ (boardEdges n \ (X ∪ Y)) \ S := by
              intro t ht
              have ht1 : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht).1
              have ht2 : t ∉ X ∪ (Y ∪ S) := (Finset.mem_sdiff.mp ht).2
              have ht3 : t ∉ X ∪ Y := fun hmem => ht2
                ((Finset.mem_union.mp hmem).elim
                  (fun h => Finset.mem_union_left (Y ∪ S) h)
                  (fun h => Finset.mem_union_right X (Finset.mem_union_left S h)))
              have ht4 : t ∉ S := fun hmem => ht2
                (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hmem))))
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ht1, ht3⟩, ht4⟩
            rw [hcardYS, hS4 hfree'']
            exact hB.1
        exact ih true X (Y ∪ S) hboardA hcountA hdisjA hB'' hΦS (fun _ => hnextA) hInvS
          hPoolS hmove1

/-- A legal Bob move containing an edge of maximal blocker value always exists.  This
verifies the blocker half of the hypothesis `hmove` of `bob_main`; the only missing
ingredient for the full theorem is choosing the remaining three edges so that the
builder invariant is preserved. -/
theorem es_move_exists {n : ℕ} {X Y : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (X ∪ Y) ≠ ∅) :
    ∃ S ⊆ boardEdges n \ (X ∪ Y), S.card = min 4 (boardEdges n \ (X ∪ Y)).card ∧
      ∃ f ∈ S, ∀ e ∈ boardEdges n \ (X ∪ Y),
        esGain (k := bk n) X Y e ≤ esGain (k := bk n) X Y f := by
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image (boardEdges n \ (X ∪ Y))
    (fun e => esGain (k := bk n) X Y e) (Finset.nonempty_iff_ne_empty.mpr hfree)
  rcases Nat.lt_or_ge (boardEdges n \ (X ∪ Y)).card 4 with hlt | hge
  · refine ⟨boardEdges n \ (X ∪ Y), le_refl _, ?_, f, hf, fun e he => hmax e he⟩
    rw [Nat.min_eq_right (by omega)]
  · have h1 : ((boardEdges n \ (X ∪ Y)).erase f).card
        = (boardEdges n \ (X ∪ Y)).card - 1 := Finset.card_erase_of_mem hf
    have h3 : 3 ≤ ((boardEdges n \ (X ∪ Y)).erase f).card := by
      have h2 := Finset.card_erase_of_mem hf
      omega
    obtain ⟨T, hTsub, hTcard⟩ :=
      Finset.le_card_iff_exists_subset_card.mp h3
    refine ⟨insert f T, ?_, ?_, f, Finset.mem_insert_self _ _, fun e he => hmax e he⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hf
      · exact (Finset.mem_erase.mp (hTsub he')).2
    · have hfT : f ∉ T := fun hmem => (Finset.mem_erase.mp (hTsub hmem)).1 rfl
      have hcard1 : (insert f T).card = 4 := by
        rw [Finset.card_insert_of_notMem hfT, hTcard]
      rw [hcard1, Nat.min_eq_left hge]

/- ## The blocker half of the biased game -/

/-- Blocker half of [MaSp24, Theorem 3]: in the biased clique game with `p = 1` and
`q = 4`, Bob wins provided a builder companion exists.  The companions are an abstract
Y-only predicate `Inv` on Bob's graph and an X-dependent predicate `Pool` carrying the
builder's pool bookkeeping: `hmove` must supply, at every node with free edges, a
legal four-edge move preserving `Inv` and re-establishing `Pool` for the child node,
whose first edge maximally blocks the Erdős–Selfridge potential; `hPoolT` carries
`Pool` across Alice's one-edge moves; and `hterm` must yield a blue clique of size
`bk n` at any full-board position.  Both `hmove` and `hterm` require the
turn budget `4 * X.card ≤ Y.card + 4`.

Instantiating `hmove`, `hPoolT` and `hterm` is exactly the content of the Gebauer
strategy [MaSp24, Theorem 12]; the blocker half proved here is [MaSp24, Theorem 11]
with `p = s = 1` and `k = bk n`. -/
theorem biased_four_blocker {n : ℕ}
    (Inv : Finset (Sym2 (Fin n)) → Prop) (hInv0 : Inv ∅)
    (Pool : Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (hPool0 : Pool true ∅ ∅)
    (hPoolT : ∀ X Y : Finset (Sym2 (Fin n)), ∀ e ∈ boardEdges n \ (X ∪ Y),
      Pool true X Y → Pool false (X ∪ {e}) Y)
    (hmove : ∀ X Y : Finset (Sym2 (Fin n)), X ∩ Y = ∅ →
      4 * X.card ≤ Y.card + 4 → Pool false X Y → Inv Y →
      boardEdges n \ (X ∪ Y) ≠ ∅ →
      ∃ S ⊆ boardEdges n \ (X ∪ Y), S.card = min 4 (boardEdges n \ (X ∪ Y)).card ∧
        Inv (Y ∪ S) ∧ Pool true X (Y ∪ S) ∧
        ∃ f ∈ S, ∀ e ∈ boardEdges n \ (X ∪ Y),
          esGain (k := bk n) X Y e ≤ esGain (k := bk n) X Y f)
    (hterm : ∀ (b : Bool) (X Y : Finset (Sym2 (Fin n))), X ∩ Y = ∅ →
      4 * X.card ≤ Y.card + 4 → Pool b X Y → Inv Y →
      boardEdges n \ (X ∪ Y) = ∅ → bk n ≤ (graphOf Y).cliqueNum) :
    ¬ AliceWinsBiasedClique 4 n := by
  unfold AliceWinsBiasedClique BiasedFirstWins
  exact bob_main Inv Pool hPoolT hmove hterm (boardEdges n).card true ∅ ∅
    (by simp)
    (by omega)
    (by simp)
    ⟨by simp, fun _ _ => by simp⟩
    (lt_of_lt_of_le esPhi_empty_lt (by norm_num : (1 : ℚ) / 2 ≤ 1))
    (fun _ e he => by
      have hd := esPhi_double (k := bk n) (X := (∅ : Finset (Sym2 (Fin n))))
        (Y := (∅ : Finset (Sym2 (Fin n)))) he
      linarith [esPhi_empty_lt (n := n)])
    hInv0
    hPool0

end Erdos778Proof
