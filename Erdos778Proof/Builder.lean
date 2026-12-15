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

public import Erdos778Proof.GebauerStat
public import Erdos778Proof.BiasedFour

/-!
# The Gebauer builder for the biased clique game on `K_n`

The builder half of [MaSp24, Theorem 12]: the phase machine of `GebauerStat` supplies
the `hmove` and `hterm` companions of the blocker contract `bob_main`.  At every
non-terminal position with `Pool false X Y` the machine's current sub-state picks the
turn:

* `r1` (phase open): a clean 4-set of the pool via `exists_clean`, the triangle on three
  of its vertices, plus the maximal blocker edge or a spare;
* `att` with eligible candidates left: the attach edges of an eligible candidate,
  choosing the candidate hit by the maximal blocker edge when there is one, plus a spare
  that kills no other candidate (`spare_exists`);
* `att` with no eligible candidates: phase close, opening the next phase from a clean
  4-set of the survivor pool (`close_pool_four`, `pool_runnable`) unless phase `P0` is
  reached (`closeD`);
* `done`: arbitrary four free edges, the state carries over.

In every case the claimed set consists of four free edges, one of which has maximal
blocker value, and the machine state advances (`r1att`, `attachT`, `closeT`, `closeD`).
At a full board a non-terminal state would still offer four free edges
(`pool_free_four`), so the machine has finished and its clique `C` gives the required
blue clique.
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778
open scoped Nat

variable {n : ℕ}

/-- A spare edge beyond a three-element set of free edges: four free edges and three of
them reserved leave one more. -/
theorem exists_free_spare {X Y F : Finset (Sym2 (Fin n))}
    (hfree4 : 4 ≤ (boardEdges n \ (X ∪ Y)).card) (hF3 : F.card = 3) :
    ∃ e ∈ boardEdges n \ (X ∪ Y), e ∉ F := by
  have hsd : ((boardEdges n \ (X ∪ Y)) \ F).card
      = (boardEdges n \ (X ∪ Y)).card
        - (F ∩ (boardEdges n \ (X ∪ Y))).card := Finset.card_sdiff
  have hint : (F ∩ (boardEdges n \ (X ∪ Y))).card ≤ 3 := by
    have h1 := Finset.card_le_card (Finset.inter_subset_left
      (s₁ := F) (s₂ := boardEdges n \ (X ∪ Y)))
    rw [hF3] at h1
    exact h1
  have hpos : 1 ≤ ((boardEdges n \ (X ∪ Y)) \ F).card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩

/-- The machine's four-edge set at an open or close turn: the three triangle edges of
the fresh triangle together with the maximal blocker edge, or a spare edge when the
blocker edge already sits among the triangle edges. -/
theorem builder_S_of {X Y F : Finset (Sym2 (Fin n))} {f0 : Sym2 (Fin n)}
    (hf0free : f0 ∈ boardEdges n \ (X ∪ Y))
    (hFsub : F ⊆ boardEdges n \ (X ∪ Y)) (hF3 : F.card = 3)
    (hfree4 : 4 ≤ (boardEdges n \ (X ∪ Y)).card) :
    ∃ S ⊆ boardEdges n \ (X ∪ Y), S.card = 4 ∧ f0 ∈ S ∧ F ⊆ S := by
  by_cases hf0F : f0 ∈ F
  · obtain ⟨e, hefree, heNF⟩ := exists_free_spare hfree4 hF3
    obtain ⟨S, hSsub, hScard, -, hFsubS⟩ := four_sub_of hFsub hF3 hefree heNF
    exact ⟨S, hSsub, hScard, hFsubS hf0F, hFsubS⟩
  · obtain ⟨S, hSsub, hScard, hf0S, hFsubS⟩ := four_sub_of hFsub hF3 hf0free hf0F
    exact ⟨S, hSsub, hScard, hf0S, hFsubS⟩

/-- The triangle edges of the 3-subset obtained by erasing `w0` are free board edges
when the 4-set is clean. -/
theorem triEdges_free_of_clean {X Y : Finset (Sym2 (Fin n))} {S4 : Finset (Fin n)}
    (w0 : Fin n) (hclean : ∀ a ∈ S4, ∀ b ∈ S4, a ≠ b → s(a, b) ∉ X ∪ Y) :
    triEdges (S4.erase w0) ⊆ boardEdges n \ (X ∪ Y) := by
  have hT3S4 : S4.erase w0 ⊆ S4 := Finset.erase_subset _ _
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
  refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨p.1, p.2, hne, rfl⟩, ?_⟩
  exact hclean p.1 (hT3S4 ha) p.2 (hT3S4 hb) hne

set_option maxRecDepth 4000 in
/-- The builder's response turn: at every non-terminal position satisfying `Pool false`,
the machine claims four free edges, one of which has maximal blocker value, and the
position satisfies `Pool true` for the child node. -/
theorem builder_move (hn : 2 ^ 96 ≤ n) {X Y : Finset (Sym2 (Fin n))}
    (hPool : Pool n false X Y)    (hfree : boardEdges n \ (X ∪ Y) ≠ ∅) :
    ∃ S ⊆ boardEdges n \ (X ∪ Y), S.card = min 4 (boardEdges n \ (X ∪ Y)).card ∧
      Inv n (Y ∪ S) ∧ Pool n true X (Y ∪ S) ∧
      ∃ f ∈ S, ∀ e ∈ boardEdges n \ (X ∪ Y),
        esGain (k := bk n) X Y e ≤ esGain (k := bk n) X Y f := by
  classical
  obtain ⟨f0, hf0free, hf0max⟩ := Finset.exists_max_image (boardEdges n \ (X ∪ Y))
    (fun e => esGain (k := bk n) X Y e) (Finset.nonempty_iff_ne_empty.mpr hfree)
  obtain ⟨⟨P, W, d, t, C, sub⟩, hst, hXYc, hcard, hcore⟩ := hPool
  -- disjointness after the turn, from the freeness of the claimed edges
  have hXY' : ∀ S : Finset (Sym2 (Fin n)), S ⊆ boardEdges n \ (X ∪ Y) →
      X ∩ (Y ∪ S) = ∅ := by
    intro S hSsub
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heX, heYS⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp heYS with heY | heS
    · have h1 : e ∈ X ∩ Y := Finset.mem_inter.mpr ⟨heX, heY⟩
      rw [hXYc] at h1
      exact Finset.notMem_empty e h1
    · exact (Finset.mem_sdiff.mp (hSsub heS)).2 (Finset.mem_union_left Y heX)
  cases sub with
  | done =>
    obtain ⟨S, hSsub, hScard, f, hfS, hmax⟩ := es_move_exists (n := n) hfree
    obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hdone⟩ := hst
    have hst' : StateOK n (Y ∪ S) ⟨P, W, d, t + 1, C, SubSt.done⟩ :=
      ⟨hd, hC, fun a ha b hb hab => Finset.mem_union_left _ (hCpair a ha b hb hab),
        fun u hu c hc => Finset.mem_union_left _ (hCW u hu c hc), hDisj, hnum, hdone⟩
    have hok' : PoolOK n true X (Y ∪ S) ⟨P, W, d, t + 1, C, SubSt.done⟩ :=
      ⟨hXY' S hSsub, trivial, trivial⟩
    exact ⟨S, hSsub, hScard, ⟨⟨P, W, d, t + 1, C, SubSt.done⟩, hst'⟩,
      ⟨⟨P, W, d, t + 1, C, SubSt.done⟩, hst', hok'⟩, f, hfS, hmax⟩
  | r1 =>
    have hfree4 : 4 ≤ (boardEdges n \ (X ∪ Y)).card :=
      pool_free_four hn hst ⟨hXYc, hcard, hcore⟩ (by simp)
    obtain ⟨hYc, hXc, hbT⟩ := hcard
    obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hr1⟩ := hst
    obtain ⟨hPlt, ht0⟩ := hr1
    have ht0' : t = 0 := ht0
    have hPlt' : P < P0 (Nat.log2 n) := hPlt
    subst ht0'
    have hd' : d = 302 * P + 1 := hd
    -- the clean 4-set, w.r.t. the current position
    have hdegcur : ∀ w ∈ W, vDeg W (X ∪ Y) w ≤ d := by
      intro w _
      have h1 := vDeg_le_card (W := W) (E := X ∪ Y) (v := w)
      have h2 := Finset.card_union_le X Y
      omega
    have hrun : 1208 * P + 8 ≤ W.card := pool_runnable hn (by omega) hnum
    have h4 : 4 * (d + 1) ≤ W.card := by omega
    obtain ⟨S4, hS4W, hS4c, hclean4⟩ :=
      exists_clean (E := X ∪ Y) (d := d) 4 W hdegcur h4
    obtain ⟨w0, hw0⟩ : S4.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by
        intro hc
        rw [hc, Finset.card_empty] at hS4c
        norm_num at hS4c)
    have hT3c : (S4.erase w0).card = 3 := by
      have hce := Finset.card_erase_of_mem hw0
      rw [hS4c] at hce
      omega
    obtain ⟨S, hSsub, hScard, hf0S, hFsubS⟩ :=
      builder_S_of hf0free (triEdges_free_of_clean w0 hclean4) (triEdges_card hT3c)
        hfree4
    obtain ⟨sg', hst', hok'⟩ :=
      r1att ⟨hd, hC, hCpair, hCW, hDisj, hnum, ⟨hPlt', ht0⟩⟩
        ⟨hXYc, ⟨hYc, hXc, hbT⟩, hcore⟩
        hSsub hScard hT3c (Finset.erase_subset w0 S4) hS4c hS4W
        (fun a ha b hb hab => hFsubS (mem_triEdges ha hb hab)) hclean4
    exact ⟨S, hSsub, by rw [hScard, Nat.min_eq_left hfree4], ⟨sg', hst'⟩,
      ⟨sg', hst', hok'⟩, f0, hf0S, hf0max⟩
  | att T3 S4 A =>
    have hfree4 : 4 ≤ (boardEdges n \ (X ∪ Y)).card :=
      pool_free_four hn hst ⟨hXYc, hcard, hcore⟩ (by simp)
    have hstK : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩ := hst
    obtain ⟨hd, -, -, -, -, -, hatt⟩ := hstK
    obtain ⟨hPlt, -, hT3c, hT3S4, -, -, -, -, -⟩ := hatt
    have hPlt' : P < P0 (Nat.log2 n) := hPlt
    have hd' : d = 302 * P + 1 := hd
    by_cases hEl0 : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card = 0
    · -- phase close
      obtain ⟨W', hW'def⟩ :
          ∃ W', W' = A.filter (fun u => vDeg A (X ∪ Y) u ≤ d + 299) := ⟨_, rfl⟩
      rcases Nat.lt_or_ge (P + 1) (P0 (Nat.log2 n)) with hP1lt | hP1ge
      · -- close and open the next phase
        obtain ⟨-, -, -, -, -, hcf2⟩ :=
          closeCore hn hst ⟨hXYc, hcard, hcore⟩ hEl0 hW'def
        have hP1 : P + 1 ≤ P0 (Nat.log2 n) := by omega
        have hrun : 1208 * (P + 1) + 8 ≤ W'.card := pool_runnable hn hP1 hcf2
        have hW'A : W' ⊆ A := by rw [hW'def]; exact Finset.filter_subset _ _
        have hdegW' : ∀ w ∈ W', vDeg W' (X ∪ Y) w ≤ d + 299 := by
          intro w hw
          refine le_trans (vDeg_vertex_mono hW'A w) ?_
          rw [hW'def] at hw
          exact (Finset.mem_filter.mp hw).2
        have h4 : 4 * (d + 300) ≤ W'.card := by omega
        obtain ⟨S4', hS4'W', hS4'c, hclean'⟩ :=
          exists_clean (E := X ∪ Y) (d := d + 299) 4 W' hdegW' h4
        obtain ⟨w0, hw0⟩ : S4'.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (by
            intro hc
            rw [hc, Finset.card_empty] at hS4'c
            norm_num at hS4'c)
        have hT3'c : (S4'.erase w0).card = 3 := by
          have hce := Finset.card_erase_of_mem hw0
          rw [hS4'c] at hce
          omega
        obtain ⟨S, hSsub, hScard, hf0S, hFsubS⟩ :=
          builder_S_of hf0free (triEdges_free_of_clean w0 hclean') (triEdges_card hT3'c)
            hfree4
        obtain ⟨sg', hst', hok'⟩ :=
          closeT hn hst ⟨hXYc, hcard, hcore⟩ hEl0 hP1lt hW'def hSsub hScard
            (fun a ha b hb hab => hFsubS (mem_triEdges ha hb hab)) hT3'c
            (Finset.erase_subset w0 S4') hS4'c hS4'W'
        exact ⟨S, hSsub, by rw [hScard, Nat.min_eq_left hfree4], ⟨sg', hst'⟩,
          ⟨sg', hst', hok'⟩, f0, hf0S, hf0max⟩
      · -- the machine stops
        obtain ⟨S, hSsub, hScard, f, hfS, hmax⟩ := es_move_exists (n := n) hfree
        obtain ⟨sg', hst', hok'⟩ :=
          closeD hn hst ⟨hXYc, hcard, hcore⟩ hEl0 (by omega) hW'def hSsub
        exact ⟨S, hSsub, hScard, ⟨sg', hst'⟩, ⟨sg', hst', hok'⟩, f, hfS, hmax⟩
    · -- attach turn
      by_cases hland : ∃ x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩,
          ∃ v ∈ T3, s(x, v) = f0
      · -- the blocker edge hits an eligible candidate: attach that candidate
        obtain ⟨x0, hx0E, v0, hv0T, hx0v0⟩ := hland
        have hx0Ef : x0 ∈ (W \ S4).filter (fun z => ∀ v ∈ T3, s(z, v) ∉ X ∪ Y) := hx0E
        obtain ⟨hx0WS4, hx0clr⟩ := Finset.mem_filter.mp hx0Ef
        have hx0T3 : x0 ∉ T3 := fun hmem => (Finset.mem_sdiff.mp hx0WS4).2 (hT3S4 hmem)
        obtain ⟨e, hefree, heNatt, hesafe⟩ := spare_exists hn hst ⟨hXYc, hcard, hcore⟩
          hx0E
        have hcard3 : (attach3 x0 T3).card = 3 := attach3_card hT3c hx0T3
        have hAttsub : attach3 x0 T3 ⊆ boardEdges n \ (X ∪ Y) := by
          intro e' he'
          obtain ⟨v, hv, he'⟩ := Finset.mem_image.mp he'
          refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨x0, v, ?_, he'.symm⟩, ?_⟩
          · intro hcon
            exact hx0T3 (hcon.symm ▸ hv)
          · rw [← he']
            exact hx0clr v hv
        have hSsub : insert e (attach3 x0 T3) ⊆ boardEdges n \ (X ∪ Y) := by
          intro e' he'
          rcases Finset.mem_insert.mp he' with he' | he'
          · rw [he']; exact hefree
          · exact hAttsub he'
        have hScard : (insert e (attach3 x0 T3)).card = 4 := by
          rw [Finset.card_insert_of_notMem heNatt, hcard3]
        have hSafe : ∀ x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩, x ≠ x0 →
            ∀ v ∈ T3, s(x, v) ∉ insert e (attach3 x0 T3) := by
          intro x hx hxne v hv hmem
          rcases Finset.mem_insert.mp hmem with hmem | hmem
          · exact hesafe x hx hxne v hv hmem
          · have hxf : x ∈ (W \ S4).filter (fun z => ∀ v ∈ T3, s(z, v) ∉ X ∪ Y) := hx
            obtain ⟨hxWS4, -⟩ := Finset.mem_filter.mp hxf
            exact attach3_kills_self hT3S4 x hxWS4 hxne v hv hmem
        have hf0S : f0 ∈ insert e (attach3 x0 T3) :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v0, hv0T, hx0v0⟩)
        obtain ⟨sg', hst', hok'⟩ :=
          attachT hst ⟨hXYc, hcard, hcore⟩ hx0WS4 hSsub hScard
            (Finset.subset_insert _ _) hSafe
        exact ⟨insert e (attach3 x0 T3), hSsub, by rw [hScard, Nat.min_eq_left hfree4],
          ⟨sg', hst'⟩, ⟨sg', hst', hok'⟩, f0, hf0S, hf0max⟩
      · -- the blocker edge hits no eligible candidate: attach any of them
        have hElne : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (by
            intro hc
            rw [hc] at hEl0
            exact hEl0 rfl)
        obtain ⟨u0, hu0E⟩ := hElne
        have hu0Ef : u0 ∈ (W \ S4).filter (fun z => ∀ v ∈ T3, s(z, v) ∉ X ∪ Y) := hu0E
        obtain ⟨hu0WS4, hu0clr⟩ := Finset.mem_filter.mp hu0Ef
        have hu0T3 : u0 ∉ T3 := fun hmem => (Finset.mem_sdiff.mp hu0WS4).2 (hT3S4 hmem)
        have hcard3 : (attach3 u0 T3).card = 3 := attach3_card hT3c hu0T3
        have hAttsub : attach3 u0 T3 ⊆ boardEdges n \ (X ∪ Y) := by
          intro e' he'
          obtain ⟨v, hv, he'⟩ := Finset.mem_image.mp he'
          refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨u0, v, ?_, he'.symm⟩, ?_⟩
          · intro hcon
            exact hu0T3 (hcon.symm ▸ hv)
          · rw [← he']
            exact hu0clr v hv
        have hf0Natt : f0 ∉ attach3 u0 T3 := by
          intro hmem
          obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hmem
          exact hland ⟨u0, hu0E, v, hv, he⟩
        have hSsub : insert f0 (attach3 u0 T3) ⊆ boardEdges n \ (X ∪ Y) := by
          intro e' he'
          rcases Finset.mem_insert.mp he' with he' | he'
          · rw [he']; exact hf0free
          · exact hAttsub he'
        have hScard : (insert f0 (attach3 u0 T3)).card = 4 := by
          rw [Finset.card_insert_of_notMem hf0Natt, hcard3]
        have hSafe : ∀ x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩, x ≠ u0 →
            ∀ v ∈ T3, s(x, v) ∉ insert f0 (attach3 u0 T3) := by
          intro x hx hxne v hv hmem
          rcases Finset.mem_insert.mp hmem with hmem | hmem
          · exact hland ⟨x, hx, v, hv, hmem⟩
          · have hxf : x ∈ (W \ S4).filter (fun z => ∀ v ∈ T3, s(z, v) ∉ X ∪ Y) := hx
            obtain ⟨hxWS4, -⟩ := Finset.mem_filter.mp hxf
            exact attach3_kills_self hT3S4 x hxWS4 hxne v hv hmem
        have hf0S : f0 ∈ insert f0 (attach3 u0 T3) := Finset.mem_insert_self _ _
        obtain ⟨sg', hst', hok'⟩ :=
          attachT hst ⟨hXYc, hcard, hcore⟩ hu0WS4 hSsub hScard
            (Finset.subset_insert _ _) hSafe
        exact ⟨insert f0 (attach3 u0 T3), hSsub, by rw [hScard, Nat.min_eq_left hfree4],
          ⟨sg', hst'⟩, ⟨sg', hst', hok'⟩, f0, hf0S, hf0max⟩

/-- The terminal argument: at a full board the machine has finished, and its clique `C`
is a blue clique of the required size. -/
theorem builder_term (hn : 2 ^ 96 ≤ n) {b : Bool} {X Y : Finset (Sym2 (Fin n))}
    (hPool : Pool n b X Y)
    (hfree : boardEdges n \ (X ∪ Y) = ∅) :
    bk n ≤ (graphOf Y).cliqueNum := by
  obtain ⟨⟨P, W, d, t, C, sub⟩, hst, hXYc, hcard, hcore⟩ := hPool
  obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hmatch⟩ := hst
  cases sub with
  | done =>
    have hC' : C.card = 3 * P := hC
    have hP0le : P0 (Nat.log2 n) ≤ P := hmatch
    have h96 : 96 ≤ Nat.log2 n := log2_ge_of_le hn
    have hlog : Nat.log2 n = Nat.log 2 n := Nat.log2_eq_log_two
    rw [hlog] at hP0le
    have h96' : 96 ≤ Nat.log 2 n := by rw [← hlog]; exact h96
    have h3P0 : 3 * P0 (Nat.log 2 n) ≥ 2 * Nat.log 2 n + 3 := three_P0_ge h96'
    have hE : ∀ (x y : Fin n), x ∈ C → y ∈ C → x ≠ y → s(x, y) ∈ Y :=
      fun x y hx hy hne => hCpair x hx y hy hne
    have hcl : (graphOf Y).IsClique ↑C := isClique_pairwise hE
    calc bk n = 2 * Nat.log 2 n + 3 := rfl
      _ ≤ 3 * P0 (Nat.log 2 n) := by omega
      _ ≤ 3 * P := by omega
      _ ≤ (graphOf Y).cliqueNum := cliqueNum_ge hcl hC'
  | r1 =>
    exact absurd hfree (fun hfull => by
      have h4 : 4 ≤ (boardEdges n \ (X ∪ Y)).card :=
        pool_free_four hn ⟨hd, hC, hCpair, hCW, hDisj, hnum, hmatch⟩
          ⟨hXYc, hcard, hcore⟩ (by simp)
      rw [hfull] at h4
      simp at h4)
  | att T3 S4 A =>
    exact absurd hfree (fun hfull => by
      have h4 : 4 ≤ (boardEdges n \ (X ∪ Y)).card :=
        pool_free_four hn ⟨hd, hC, hCpair, hCW, hDisj, hnum, hmatch⟩
          ⟨hXYc, hcard, hcore⟩ (by simp)
      rw [hfull] at h4
      simp at h4)

/-- The initial machine state: phase `0`, the whole vertex set as pool, budget `1`,
turn `0`, empty clique, phase open. -/
theorem initial_StateOK {n : ℕ} (hn : 2 ^ 96 ≤ n) :
    StateOK n ∅ ⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩ := by
  have h96 : 96 ≤ Nat.log2 n := log2_ge_of_le hn
  have h3 := three_P0_ge h96
  have hW : ((Finset.univ : Finset (Fin n))).card = n := by simp
  have hC : (⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩ : GState n).C = (∅ : Finset (Fin n)) := rfl
  have hW' : (⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩ : GState n).W = Finset.univ := rfl
  have hP : (⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩ : GState n).P = 0 := rfl
  have hd : (⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩ : GState n).d = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, rfl⟩⟩
  · rw [hd, hP]
  · rw [hC, hP]
    norm_num
  · intro a ha b hb _
    rw [hC] at ha hb
    exact absurd ha (by simp)
  · intro u _ c hc
    rw [hC] at hc
    exact absurd hc (by simp)
  · rw [hC, hW']
    exact Finset.disjoint_left.mpr fun a ha => absurd ha (by simp)
  · rw [hP, hW', hW]
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    omega
  · show 0 < P0 (Nat.log2 n)
    omega

/-- The initial position satisfies the machine invariant: the snapshot is the empty
position, against which every pool degree is zero. -/
theorem initial_PoolOK {n : ℕ} :
    PoolOK n true ∅ ∅ ⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩ := by
  refine ⟨by simp, ⟨Nat.zero_le _, Nat.zero_le _, fun _ => Nat.zero_le _⟩,
    ⟨∅, ∅, by simp, by simp, ?_⟩⟩
  intro w _
  show vDeg (Finset.univ : Finset (Fin n)) (∅ ∪ ∅ : Finset (Sym2 (Fin n))) w ≤ 1
  rw [Finset.union_empty]
  have h1 := vDeg_le_card (W := (Finset.univ : Finset (Fin n)))
    (E := (∅ : Finset (Sym2 (Fin n)))) (v := w)
  rw [Finset.card_empty] at h1
  omega

/-- The Gebauer builder theorem: for `n ≥ 2 ^ 96` Bob wins the biased clique game in
which he claims four edges per turn [MaSp24, Theorem 3]. -/
theorem biased_four_builder {n : ℕ} (hn : 2 ^ 96 ≤ n) :
    ¬ AliceWinsBiasedClique 4 n :=
  biased_four_blocker (Inv n) ⟨⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩, initial_StateOK hn⟩
    (Pool n) ⟨⟨0, Finset.univ, 1, 0, ∅, SubSt.r1⟩, initial_StateOK hn, initial_PoolOK⟩
    (fun _ _ _ he h => poolT he h)
    (fun _ _ _ _ hPool _ hfree => builder_move hn hPool hfree)
    (fun _ _ _ _ _ hPool _ hfree => builder_term hn hPool hfree)

/-- Bob wins the biased clique game with four claimed edges per turn for all
sufficiently large `n` [MaSp24, Theorem 3]. -/
theorem biased_four_eventual : ∀ᶠ n in Filter.atTop, ¬ AliceWinsBiasedClique 4 n := by
  rw [Filter.eventually_atTop]
  exact ⟨2 ^ 96, fun b hb => biased_four_builder hb⟩

end Erdos778Proof

/-- Bob wins the biased clique game in which he claims four edges per turn, for all sufficiently
large `n` [MaSp24, Theorem 3]. -/
theorem biased_four_proof :
    ∀ᶠ n in Filter.atTop, ¬ Erdos778.AliceWinsBiasedClique 4 n :=
  Erdos778Proof.biased_four_eventual
