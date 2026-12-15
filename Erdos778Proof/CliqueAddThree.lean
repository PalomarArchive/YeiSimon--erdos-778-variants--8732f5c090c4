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

/-!
# Bob wins `Clique(n+3)` whenever Alice wins `Clique(n)`, for `25 ≤ n`

Proof of `Erdos778.variants.clique_add_three`, following [MaSp24, Proposition 7] with the
sharper endgame of its Remark 8.  Bob steals Alice's winning strategy on the `K_n` sub-board
of `K_{n+3}` obtained by deleting three special vertices `u`, `v1`, `v2`.  When Alice first
claims an edge touching one of them, Bob claims the edge from the designated vertex `u` to the
third one; afterwards `u` is joined to `v1` and to `v2` in blue, Bob answers every later Alice
edge at `v1` (respectively `v2`) by the matching edge at `v2` (respectively `v1`), and he gives
up all edges from `u` into the sub-board.  In the final position every red clique uses at most
one special vertex, or is `{v1, v2}` plus at most two common red neighbours of `v1`, `v2`, so
the red clique number is at most the maximum of the sub-board red clique number plus one and
four.  Bob's sub-board clique number beats Alice's by one, and the Ramsey bound `R(3,4) ≤ 10`
([MaSp24, Remark 8], with `25 ≤ n`) lifts it to at least four, so Bob ends at least level.
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778

/- ## A Ramsey bound: `R(3,4) ≤ 10` -/

/-- An edge of `s` between distinct vertices gives an adjacency in `graphOf s`. -/
theorem graphOf_adj {n : ℕ} {s : Finset (Sym2 (Fin n))} {x y : Fin n} (hne : x ≠ y)
    (h : s(x, y) ∈ s) : (graphOf s).Adj x y :=
  (SimpleGraph.fromEdgeSet_adj (V := Fin n) (v := x) (w := y) (s := (s : Set _))).mpr
    ⟨h, hne⟩

/-- A finite set with at least three elements has three distinct members. -/
theorem exists_three_distinct {α : Type*} [DecidableEq α] {S : Finset α} (hS : 3 ≤ S.card) :
    ∃ x y z : α, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 0 < (S.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
  have h1 : 0 < ((S.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h1
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hze : z ∈ S.erase x := (Finset.mem_erase.mp hz).2
  have hzx : z ≠ x := (Finset.mem_erase.mp hze).1
  have hzS : z ∈ S := (Finset.mem_erase.mp hze).2
  exact ⟨x, y, z, hx, hyS, hzS, hyx.symm, hzy.symm, hzx.symm⟩

/-- A finite set with at least four elements has four distinct members. -/
theorem exists_four_distinct {α : Type*} [DecidableEq α] {S : Finset α} (hS : 4 ≤ S.card) :
    ∃ x y z t : α, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ t ∈ S ∧
      x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz⟩ := exists_three_distinct (by omega : 3 ≤ S.card)
  have hye : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hze : z ∈ S.erase x := Finset.mem_erase.mpr ⟨hxz.symm, hz⟩
  have hze2 : z ∈ (S.erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, hze⟩
  have h1 : 0 < (((S.erase x).erase y).erase z).card := by
    rw [Finset.card_erase_of_mem hze2, Finset.card_erase_of_mem hye,
      Finset.card_erase_of_mem hx]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp h1
  have e2 : t ∈ (S.erase x).erase y := (Finset.mem_erase.mp ht).2
  have e1 : t ∈ S.erase x := (Finset.mem_erase.mp e2).2
  have htz : t ≠ z := (Finset.mem_erase.mp ht).1
  have hty : t ≠ y := (Finset.mem_erase.mp e2).1
  have htx : t ≠ x := (Finset.mem_erase.mp e1).1
  exact ⟨x, y, z, t, hx, hy, hz, (Finset.mem_erase.mp e1).2,
    hxy, hxz, htx.symm, hyz, hty.symm, htz.symm⟩

/-- Three distinct vertices with all three pair edges in `s` form a 3-clique of `graphOf s`. -/
theorem isClique_triple {n : ℕ} {s : Finset (Sym2 (Fin n))} {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : s(x, y) ∈ s) (h2 : s(y, z) ∈ s) (h3 : s(x, z) ∈ s) :
    (graphOf s).IsClique ↑({x, y, z} : Finset (Fin n)) ∧
      ({x, y, z} : Finset (Fin n)).card = 3 := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isClique_iff]
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact graphOf_adj hxy h1
    · exact graphOf_adj hxz h3
    · exact (graphOf_adj hxy h1).symm
    · exact absurd rfl hpq
    · exact graphOf_adj hyz h2
    · exact (graphOf_adj hxz h3).symm
    · exact (graphOf_adj hyz h2).symm
    · exact absurd rfl hpq
  · have hx' : x ∉ ({y, z} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hxy rfl
      · exact hxz rfl
    have hy' : y ∉ ({z} : Finset (Fin n)) := by
      simp only [Finset.mem_singleton]
      rintro rfl
      exact hyz rfl
    rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy',
      Finset.card_singleton]

/-- A set of vertices with all pair edges in `s` is a clique of `graphOf s`. -/
theorem isClique_pairwise {n : ℕ} {s : Finset (Sym2 (Fin n))} {T : Finset (Fin n)}
    (hT : ∀ ⦃x y : Fin n⦄, x ∈ T → y ∈ T → x ≠ y → s(x, y) ∈ s) :
    (graphOf s).IsClique ↑T := by
  rw [SimpleGraph.isClique_iff]
  intro x hx y hy hne
  exact graphOf_adj hne (hT hx hy hne)

/-- Hub lemma for `R(3,3)`: if `v` sends `t`-edges to three distinct leaves of `T` and every
edge inside `T` is coloured `t` or `o`, then either two leaves together with `v` span a
`t`-triangle, or three leaves span an `o`-triangle. -/
theorem hub_tri {n : ℕ} {t o : Finset (Sym2 (Fin n))} {v : Fin n} {T : Finset (Fin n)}
    (hT : 3 ≤ T.card) (hhub : ∀ w ∈ T, s(v, w) ∈ t) (hvT : v ∉ T)
    (hcol : ∀ (w1 w2 : Fin n), w1 ∈ T → w2 ∈ T → w1 ≠ w2 →
      s(w1, w2) ∈ t ∨ s(w1, w2) ∈ o) :
    (∃ x y : Fin n, x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ v ≠ x ∧ v ≠ y ∧
      s(v, x) ∈ t ∧ s(v, y) ∈ t ∧ s(x, y) ∈ t) ∨
    (∃ x y z : Fin n, x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      s(x, y) ∈ o ∧ s(y, z) ∈ o ∧ s(x, z) ∈ o) := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz⟩ := exists_three_distinct hT
  have hvx : v ≠ x := fun h => hvT (h.symm ▸ hx)
  have hvy : v ≠ y := fun h => hvT (h.symm ▸ hy)
  have hvz : v ≠ z := fun h => hvT (h.symm ▸ hz)
  rcases hcol x y hx hy hxy with e1 | e1
  · exact Or.inl ⟨x, y, hx, hy, hxy, hvx, hvy, hhub x hx, hhub y hy, e1⟩
  rcases hcol y z hy hz hyz with e2 | e2
  · exact Or.inl ⟨y, z, hy, hz, hyz, hvy, hvz, hhub y hy, hhub z hz, e2⟩
  rcases hcol x z hx hz hxz with e3 | e3
  · exact Or.inl ⟨x, z, hx, hz, hxz, hvx, hvz, hhub x hx, hhub z hz, e3⟩
  · exact Or.inr ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, e1, e2, e3⟩

/-- From a hub-triangle outcome inside `T`, build a monochromatic 3-clique inside `S`. -/
theorem tri_of_hub {n : ℕ} {t o : Finset (Sym2 (Fin n))} {v : Fin n} {S T : Finset (Fin n)}
    (hvS : v ∈ S) (hTS : T ⊆ S)
    (hres : (∃ x y : Fin n, x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ v ≠ x ∧ v ≠ y ∧
        s(v, x) ∈ t ∧ s(v, y) ∈ t ∧ s(x, y) ∈ t) ∨
      (∃ x y z : Fin n, x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        s(x, y) ∈ o ∧ s(y, z) ∈ o ∧ s(x, z) ∈ o)) :
    ∃ W : Finset (Fin n), W ⊆ S ∧ W.card = 3 ∧
      ((graphOf t).IsClique ↑W ∨ (graphOf o).IsClique ↑W) := by
  rcases hres with ⟨x, y, hx, hy, hxy, hvx, hvy, e1, e2, e3⟩ |
    ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, f1, f2, f3⟩
  · have hc := isClique_triple hvx hxy hvy e1 e3 e2
    refine ⟨insert v ({x, y} : Finset (Fin n)), ?_, ?_, Or.inl hc.1⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hvS
      · exact hTS hx
      · exact hTS hy
    · have hv' : v ∉ ({x, y} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hvx rfl
        · exact hvy rfl
      have hx'' : x ∉ ({y} : Finset (Fin n)) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        exact hxy rfl
      rw [Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem hx'',
        Finset.card_singleton]
  · have hc := isClique_triple hxy hyz hxz f1 f2 f3
    refine ⟨{x, y, z}, ?_, hc.2, Or.inr hc.1⟩
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hTS hx
    · exact hTS hy
    · exact hTS hz

/-- `R(3,3) ≤ 6` on a vertex set: if every edge inside `S` is coloured `p` or `q` and `S`
has at least six vertices, some three vertices of `S` span a monochromatic triangle. -/
theorem ramsey3_gen {n : ℕ} {p q : Finset (Sym2 (Fin n))} {S : Finset (Fin n)}
    (hS : 6 ≤ S.card)
    (hsub : ∀ (w1 w2 : Fin n), w1 ∈ S → w2 ∈ S → w1 ≠ w2 →
      s(w1, w2) ∈ p ∨ s(w1, w2) ∈ q) :
    ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = 3 ∧
      ((graphOf p).IsClique ↑T ∨ (graphOf q).IsClique ↑T) := by
  obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h5 : 5 ≤ (S.erase v).card := by rw [Finset.card_erase_of_mem hvS]; omega
  have hpart : (S.erase v).card ≤
      ((S.erase v).filter (fun w => s(v, w) ∈ p)).card +
        ((S.erase v).filter (fun w => s(v, w) ∈ q)).card := by
    have hsubE : (S.erase v) ⊆
        ((S.erase v).filter (fun w => s(v, w) ∈ p)) ∪
          ((S.erase v).filter (fun w => s(v, w) ∈ q)) := by
      intro w hw
      rcases hsub v w hvS (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1.symm with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    exact (Finset.card_le_card hsubE).trans (Finset.card_union_le _ _)
  rcases Nat.lt_or_ge ((S.erase v).filter (fun w => s(v, w) ∈ p)).card 3 with h3 | h3
  · have hq : 3 ≤ ((S.erase v).filter (fun w => s(v, w) ∈ q)).card := by omega
    obtain ⟨W, hW1, hW2, hW3⟩ :=
      tri_of_hub hvS (fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1)
        (hub_tri hq (fun w hw => (Finset.mem_filter.mp hw).2)
          (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)
          (fun w1 w2 hw1 hw2 hne =>
            Or.symm (hsub w1 w2 (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw1).1)
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw2).1) hne)))
    exact ⟨W, hW1, hW2, hW3.symm⟩
  · obtain ⟨W, hW1, hW2, hW3⟩ :=
      tri_of_hub hvS (fun w hw => Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1)
        (hub_tri h3 (fun w hw => (Finset.mem_filter.mp hw).2)
          (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)
          (fun w1 w2 hw1 hw2 hne =>
            hsub w1 w2 (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw1).1)
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp hw2).1) hne))
    exact ⟨W, hW1, hW2, hW3⟩

/-- An adjacency of `graphOf s` between distinct vertices is an edge of `s`. -/
theorem edge_of_adj {n : ℕ} {s : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : (graphOf s).Adj x y) : s(x, y) ∈ s :=
  (SimpleGraph.fromEdgeSet_adj (V := Fin n) (v := x) (w := y) (s := (s : Set _))).mp h |>.1

/-- A pair of distinct vertices spans a board edge. -/
theorem boardEdges_mk {n : ℕ} {a b : Fin n} (hne : a ≠ b) : s(a, b) ∈ boardEdges n :=
  mem_boardEdges_iff.mpr ⟨a, b, hne, rfl⟩

/-- A clique with `k` vertices forces the clique number to be at least `k`. -/
theorem cliqueNum_ge {n : ℕ} {k : ℕ} {s : Finset (Sym2 (Fin n))} {T : Finset (Fin n)}
    (hcl : (graphOf s).IsClique ↑T) (hk : T.card = k) : k ≤ (graphOf s).cliqueNum := by
  rw [← hk]
  exact hcl.card_le_cliqueNum

/-- `R(3,4) ≤ 10`: if every edge of `K_n` is coloured `p` or `q` and `n ≥ 10`, then `p`
contains a triangle or `q` contains a 4-clique. -/
theorem ramsey_three_four {n : ℕ} {p q : Finset (Sym2 (Fin n))} (hn : 10 ≤ n)
    (hsub : boardEdges n ⊆ p ∪ q) :
    3 ≤ (graphOf p).cliqueNum ∨ 4 ≤ (graphOf q).cliqueNum := by
  obtain ⟨v, -⟩ : ∃ v : Fin n, True := ⟨⟨0, by omega⟩, trivial⟩
  have hvU : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
  have hE9 : 9 ≤ ((Finset.univ : Finset (Fin n)).erase v).card := by
    rw [Finset.card_erase_of_mem hvU, Finset.card_univ, Fintype.card_fin]
    omega
  have hcard : ((Finset.univ : Finset (Fin n)).erase v).card ≤
      (((Finset.univ : Finset (Fin n)).erase v).filter (fun w => s(v, w) ∈ p)).card +
        (((Finset.univ : Finset (Fin n)).erase v).filter (fun w => s(v, w) ∈ q)).card := by
    have hsubE : ((Finset.univ : Finset (Fin n)).erase v) ⊆
        (((Finset.univ : Finset (Fin n)).erase v).filter (fun w => s(v, w) ∈ p)) ∪
          (((Finset.univ : Finset (Fin n)).erase v).filter (fun w => s(v, w) ∈ q)) := by
      intro w hw
      have hne : v ≠ w := fun h => (Finset.mem_erase.mp hw).1 h.symm
      rcases Finset.mem_union.mp (hsub (boardEdges_mk hne)) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    exact (Finset.card_le_card hsubE).trans (Finset.card_union_le _ _)
  rcases Nat.lt_or_ge
      (((Finset.univ : Finset (Fin n)).erase v).filter (fun w => s(v, w) ∈ p)).card 4 with h4 | h4
  · -- fewer than four `p`-neighbours, hence at least six `q`-neighbours
    have hRB6 : 6 ≤ (((Finset.univ : Finset (Fin n)).erase v).filter
        (fun w => s(v, w) ∈ q)).card := by omega
    obtain ⟨T, hT1, hT2, hT3⟩ :=
      ramsey3_gen hRB6 (fun w1 w2 _ _ hne =>
        Finset.mem_union.mp (hsub (boardEdges_mk hne)))
    rcases hT3 with hcl | hcl
    · exact Or.inl (cliqueNum_ge hcl hT2)
    · have hvT : v ∉ T := fun h =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp (hT1 h)).1).1 rfl
      have hRBq : ∀ w ∈ T, s(v, w) ∈ q := fun w hw => (Finset.mem_filter.mp (hT1 hw)).2
      have hcl4 : (graphOf q).IsClique ↑(insert v T : Finset (Fin n)) := by
        refine isClique_pairwise ?_
        intro x y hx hy hne
        rcases Finset.mem_insert.mp hx with hxe | hx
        · have hyT : y ∈ T := by
            rcases Finset.mem_insert.mp hy with hye | hyT
            · exact absurd (hxe.trans hye.symm) hne
            · exact hyT
          rw [hxe]
          exact hRBq y hyT
        · rcases Finset.mem_insert.mp hy with hye | hy
          · rw [hye, Sym2.eq_swap]
            exact hRBq x hx
          · exact edge_of_adj (hcl hx hy hne)
      exact Or.inr (cliqueNum_ge hcl4 (by rw [Finset.card_insert_of_notMem hvT]; omega))
  · -- at least four `p`-neighbours
    obtain ⟨T, hT1, hT2⟩ := Finset.exists_subset_card_eq h4
    by_cases hp : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ p
    · obtain ⟨x, hx, y, hy, hne, hep⟩ := hp
      have hvx : v ≠ x :=
        Ne.symm ((Finset.mem_erase.mp (Finset.mem_filter.mp (hT1 hx)).1).1)
      have hvy : v ≠ y :=
        Ne.symm ((Finset.mem_erase.mp (Finset.mem_filter.mp (hT1 hy)).1).1)
      have hcl := isClique_triple hvx hne hvy ((Finset.mem_filter.mp (hT1 hx)).2) hep
        ((Finset.mem_filter.mp (hT1 hy)).2)
      exact Or.inl (cliqueNum_ge hcl.1 hcl.2)
    · have hq4 : ∀ (x y : Fin n), x ∈ T → y ∈ T → x ≠ y → s(x, y) ∈ q := by
        intro x y hx hy hne
        rcases Finset.mem_union.mp (hsub (boardEdges_mk hne)) with h | h
        · exact absurd ⟨x, hx, y, hy, hne, h⟩ hp
        · exact h
      exact Or.inr (cliqueNum_ge (isClique_pairwise hq4) hT2)

/- ## Relabelling a `K_{n+3}` board around three special vertices -/

section Sub3

variable {n : ℕ} (u : Fin (n+3)) (q₁ : Fin (n+2)) (q₂ : Fin (n+1))

/-- The first special vertex. -/
def v1 : Fin (n+3) := u.succAbove q₁

/-- The second special vertex. -/
def v2 : Fin (n+3) := u.succAbove (q₁.succAbove q₂)

/-- Embedding of the sub-board vertices into `Fin (n+3)`, skipping the three special vertices. -/
def emb3 (z : Fin n) : Fin (n+3) := u.succAbove (q₁.succAbove (q₂.succAbove z))

/-- Lift of a sub-board edge to the `K_{n+3}` board. -/
def up3 (x : Sym2 (Fin n)) : Sym2 (Fin (n+3)) := Sym2.map (emb3 u q₁ q₂) x

theorem v1_ne_u : v1 u q₁ ≠ u := Fin.succAbove_ne u q₁

theorem v2_ne_u : v2 u q₁ q₂ ≠ u := Fin.succAbove_ne u (q₁.succAbove q₂)

theorem v1_ne_v2 : v1 u q₁ ≠ v2 u q₁ q₂ := by
  intro h
  exact Fin.succAbove_ne q₁ q₂ (Fin.succAbove_right_injective (p := u) h).symm

theorem emb3_inj : Function.Injective (emb3 u q₁ q₂) := by
  have h1 : Function.Injective (q₁.succAbove ∘ q₂.succAbove) :=
    Function.Injective.comp (Fin.succAbove_right_injective (p := q₁))
      (Fin.succAbove_right_injective (p := q₂))
  exact Function.Injective.comp (Fin.succAbove_right_injective (p := u)) h1

theorem up3_inj : Function.Injective (up3 u q₁ q₂) := Sym2.map.injective (emb3_inj u q₁ q₂)

theorem emb3_ne_u (z : Fin n) : emb3 u q₁ q₂ z ≠ u :=
  Fin.succAbove_ne u (q₁.succAbove (q₂.succAbove z))

theorem emb3_ne_v1 (z : Fin n) : emb3 u q₁ q₂ z ≠ v1 u q₁ := by
  intro h
  exact Fin.succAbove_ne q₁ (q₂.succAbove z) (Fin.succAbove_right_injective (p := u) h)

theorem emb3_ne_v2 (z : Fin n) : emb3 u q₁ q₂ z ≠ v2 u q₁ q₂ := by
  intro h
  exact Fin.succAbove_ne q₂ z
    (Fin.succAbove_right_injective (p := q₁)
      (Fin.succAbove_right_injective (p := u) h))

/-- A lifted edge avoids the hub `u`, hence differs from every edge at `u`. -/
theorem up3_ne_u {x : Sym2 (Fin n)} {w : Fin (n+3)} : up3 u q₁ q₂ x ≠ s(u, w) := by
  intro h
  have hu : u ∈ up3 u q₁ q₂ x := by rw [h]; exact Sym2.mem_mk_left u w
  obtain ⟨z, rfl⟩ := Sym2.mk_surjective x
  obtain ⟨z1, z2⟩ := z
  have hu2 : u ∈ s(emb3 u q₁ q₂ z1, emb3 u q₁ q₂ z2) := hu
  rcases Sym2.mem_iff.mp hu2 with h1 | h1
  · exact emb3_ne_u u q₁ q₂ z1 h1.symm
  · exact emb3_ne_u u q₁ q₂ z2 h1.symm

/-- A lifted edge avoids `v1`, hence differs from every edge at `v1`. -/
theorem up3_ne_v1 {x : Sym2 (Fin n)} {w : Fin (n+3)} : up3 u q₁ q₂ x ≠ s(v1 u q₁, w) := by
  intro h
  have hv : v1 u q₁ ∈ up3 u q₁ q₂ x := by rw [h]; exact Sym2.mem_mk_left _ w
  obtain ⟨z, rfl⟩ := Sym2.mk_surjective x
  obtain ⟨z1, z2⟩ := z
  have hv2 : v1 u q₁ ∈ s(emb3 u q₁ q₂ z1, emb3 u q₁ q₂ z2) := hv
  rcases Sym2.mem_iff.mp hv2 with h1 | h1
  · exact emb3_ne_v1 u q₁ q₂ z1 h1.symm
  · exact emb3_ne_v1 u q₁ q₂ z2 h1.symm

/-- A lifted edge avoids `v2`, hence differs from every edge at `v2`. -/
theorem up3_ne_v2 {x : Sym2 (Fin n)} {w : Fin (n+3)} :
    up3 u q₁ q₂ x ≠ s(v2 u q₁ q₂, w) := by
  intro h
  have hv : v2 u q₁ q₂ ∈ up3 u q₁ q₂ x := by rw [h]; exact Sym2.mem_mk_left _ w
  obtain ⟨z, rfl⟩ := Sym2.mk_surjective x
  obtain ⟨z1, z2⟩ := z
  have hv2 : v2 u q₁ q₂ ∈ s(emb3 u q₁ q₂ z1, emb3 u q₁ q₂ z2) := hv
  rcases Sym2.mem_iff.mp hv2 with h1 | h1
  · exact emb3_ne_v2 u q₁ q₂ z1 h1.symm
  · exact emb3_ne_v2 u q₁ q₂ z2 h1.symm

theorem up3_mem_board {x : Sym2 (Fin n)} (h : x ∈ boardEdges n) :
    up3 u q₁ q₂ x ∈ boardEdges (n+3) := by
  obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp h
  refine mem_boardEdges_iff.mpr
    ⟨emb3 u q₁ q₂ a, emb3 u q₁ q₂ b, fun h0 => hab (emb3_inj u q₁ q₂ h0), ?_⟩
  simp only [up3, Sym2.map_mk]

/-- Every vertex other than the three special ones is in the range of `emb3`. -/
theorem emb3_range {w : Fin (n+3)} (h1 : w ≠ u) (h2 : w ≠ v1 u q₁) (h3 : w ≠ v2 u q₁ q₂) :
    ∃ z : Fin n, emb3 u q₁ q₂ z = w := by
  obtain ⟨w1, hw1⟩ : ∃ w1 : Fin (n+2), u.succAbove w1 = w := Fin.exists_succAbove_eq_iff.mpr h1
  have hw1' : w1 ≠ q₁ := by intro h0; rw [h0] at hw1; exact h2 hw1.symm
  obtain ⟨w2, hw2⟩ : ∃ w2 : Fin (n+1), q₁.succAbove w2 = w1 :=
    Fin.exists_succAbove_eq_iff.mpr hw1'
  have hw2' : w2 ≠ q₂ := by
    intro h0
    rw [h0] at hw2
    exact h3 (by show w = u.succAbove (q₁.succAbove q₂); rw [← hw1, ← hw2])
  obtain ⟨z, hz⟩ : ∃ z : Fin n, q₂.succAbove z = w2 := Fin.exists_succAbove_eq_iff.mpr hw2'
  exact ⟨z, by show u.succAbove (q₁.succAbove (q₂.succAbove z)) = w; rw [hz, hw2, hw1]⟩

/-- Swapping the first two special vertices does not change the sub-board embedding: the
chain deleting `u` and then `v1 u q₁` enumerates the complement of the triple exactly like
the chain deleting `v1 u q₁` and then `u` (Mathlib's two-element `succAbove` swap). -/
theorem emb3_swap12 : emb3 u q₁ q₂ = emb3 (v1 u q₁) (q₁.predAbove u) q₂ :=
  funext fun w => (Fin.succAbove_succAbove_succAbove_predAbove u q₁ (q₂.succAbove w)).symm

/-- Pointwise form of `emb3_swap12`. -/
theorem emb3_swap12_apply (w : Fin n) :
    emb3 u q₁ q₂ w = emb3 (v1 u q₁) (q₁.predAbove u) q₂ w :=
  congrFun (emb3_swap12 u q₁ q₂) w

/-- The edge lift is unchanged by swapping the first two special vertices. -/
theorem up3_swap12 : up3 u q₁ q₂ = up3 (v1 u q₁) (q₁.predAbove u) q₂ := by
  show Sym2.map (emb3 u q₁ q₂) = Sym2.map (emb3 (v1 u q₁) (q₁.predAbove u) q₂)
  exact congrArg Sym2.map (emb3_swap12 u q₁ q₂)

/-- After swapping the first two special vertices, the first partner is the old hub. -/
theorem v1_swap12 : v1 (v1 u q₁) (q₁.predAbove u) = u :=
  Fin.succAbove_succAbove_predAbove u q₁

/-- After swapping the first two special vertices, the second partner is unchanged. -/
theorem v2_swap12 : v2 (v1 u q₁) (q₁.predAbove u) q₂ = v2 u q₁ q₂ :=
  Fin.succAbove_succAbove_succAbove_predAbove u q₁ q₂

/-- Every board edge avoiding all three special vertices lifts from the sub-board. -/
theorem sub_of_not3 {e : Sym2 (Fin (n+3))} (he : e ∈ boardEdges (n+3)) (hu : u ∉ e)
    (hv1 : v1 u q₁ ∉ e) (hv2 : v2 u q₁ q₂ ∉ e) :
    ∃ x ∈ boardEdges n, up3 u q₁ q₂ x = e := by
  obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp he
  have hx : x ≠ u := by intro h0; rw [h0] at hu; exact hu (Sym2.mem_mk_left u y)
  have hy : y ≠ u := by intro h0; rw [h0] at hu; exact hu (Sym2.mem_mk_right x u)
  have hx1 : x ≠ v1 u q₁ := by intro h0; rw [h0] at hv1; exact hv1 (Sym2.mem_mk_left _ y)
  have hy1 : y ≠ v1 u q₁ := by intro h0; rw [h0] at hv1; exact hv1 (Sym2.mem_mk_right x _)
  have hx2 : x ≠ v2 u q₁ q₂ := by intro h0; rw [h0] at hv2; exact hv2 (Sym2.mem_mk_left _ y)
  have hy2 : y ≠ v2 u q₁ q₂ := by intro h0; rw [h0] at hv2; exact hv2 (Sym2.mem_mk_right x _)
  obtain ⟨gx, hgx⟩ : ∃ gx : Fin n, emb3 u q₁ q₂ gx = x := emb3_range u q₁ q₂ hx hx1 hx2
  obtain ⟨gy, hgy⟩ : ∃ gy : Fin n, emb3 u q₁ q₂ gy = y := emb3_range u q₁ q₂ hy hy1 hy2
  have hgxy : gx ≠ gy := by
    intro h0
    refine hxy ?_
    rw [← hgx, ← hgy, h0]
  refine ⟨s(gx, gy), mem_boardEdges_iff.mpr ⟨gx, gy, hgxy, rfl⟩, ?_⟩
  simp only [up3, Sym2.map_mk, hgx, hgy]

/-- Claiming the sub-edge `up3 t` updates the mirror. -/
theorem mirror3_union {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+3)))}
    {t : Sym2 (Fin n)} (htb : t ∈ boardEdges n)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B) :
    ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up3 u q₁ q₂ x ∈ B ∪ {up3 u q₁ q₂ t} := by
  intro x hx
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
    · rw [Finset.mem_singleton] at h1
      subst h1
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · exact Finset.mem_union.mpr (Or.inl ((hb x hx).mpr h1))
    · rw [Finset.mem_singleton] at h1
      have hx' : x = t := up3_inj u q₁ q₂ h1
      subst hx'
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

/-- A move off the lifted sub-board leaves the mirror intact. -/
theorem mirror3_pass {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+3)))}
    {e' : Sym2 (Fin (n+3))} (hne : ∀ x : Sym2 (Fin n), up3 u q₁ q₂ x ≠ e')
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A) :
    ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A ∪ {e'} := by
  intro x hx
  constructor
  · intro h
    exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h))
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · exact (ha x hx).mpr h1
    · rw [Finset.mem_singleton] at h1
      exact absurd h1 (hne x)

/-- The star edge from the hub `u` to the sub-vertex `emb3 z`. -/
def U3 (z : Fin n) : Sym2 (Fin (n+3)) := s(u, emb3 u q₁ q₂ z)

/-- The star edge from `v1` to the sub-vertex `emb3 z`. -/
def V3 (z : Fin n) : Sym2 (Fin (n+3)) := s(v1 u q₁, emb3 u q₁ q₂ z)

/-- The star edge from `v2` to the sub-vertex `emb3 z`. -/
def W3 (z : Fin n) : Sym2 (Fin (n+3)) := s(v2 u q₁ q₂, emb3 u q₁ q₂ z)

theorem U3_inj : Function.Injective (U3 u q₁ q₂) := by
  intro z z' h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb3_inj u q₁ q₂ h2
  · exact absurd h1.symm (emb3_ne_u u q₁ q₂ z')

theorem V3_inj : Function.Injective (V3 u q₁ q₂) := by
  intro z z' h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb3_inj u q₁ q₂ h2
  · exact absurd h1.symm (emb3_ne_v1 u q₁ q₂ z')

theorem W3_inj : Function.Injective (W3 u q₁ q₂) := by
  intro z z' h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb3_inj u q₁ q₂ h2
  · exact absurd h1.symm (emb3_ne_v2 u q₁ q₂ z')

theorem U3_ne_V3 (z z' : Fin n) : U3 u q₁ q₂ z ≠ V3 u q₁ q₂ z' := by
  intro h
  have hmem : u ∈ U3 u q₁ q₂ z := Sym2.mem_mk_left u (emb3 u q₁ q₂ z)
  rw [h] at hmem
  rcases Sym2.mem_iff.mp hmem with h1 | h1
  · exact (v1_ne_u u q₁) h1.symm
  · exact emb3_ne_u u q₁ q₂ z' h1.symm

theorem U3_ne_W3 (z z' : Fin n) : U3 u q₁ q₂ z ≠ W3 u q₁ q₂ z' := by
  intro h
  have hmem : u ∈ U3 u q₁ q₂ z := Sym2.mem_mk_left u (emb3 u q₁ q₂ z)
  rw [h] at hmem
  rcases Sym2.mem_iff.mp hmem with h1 | h1
  · exact (v2_ne_u u q₁ q₂) h1.symm
  · exact emb3_ne_u u q₁ q₂ z' h1.symm

theorem V3_ne_W3 (z z' : Fin n) : V3 u q₁ q₂ z ≠ W3 u q₁ q₂ z' := by
  intro h
  have hmem : v1 u q₁ ∈ V3 u q₁ q₂ z := Sym2.mem_mk_left _ (emb3 u q₁ q₂ z)
  rw [h] at hmem
  rcases Sym2.mem_iff.mp hmem with h1 | h1
  · exact v1_ne_v2 u q₁ q₂ h1
  · exact emb3_ne_v1 u q₁ q₂ z' h1.symm

/-- A lifted sub-edge is never a `v1`-star edge. -/
theorem up3_ne_V3 (t : Sym2 (Fin n)) (z : Fin n) :
    up3 u q₁ q₂ t ≠ V3 u q₁ q₂ z := by
  obtain ⟨t₁, t₂, rfl⟩ := sym2_eq_pair t
  intro h0
  simp only [up3, Sym2.map_mk, V3] at h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact emb3_ne_v1 u q₁ q₂ t₁ h1
  · exact emb3_ne_v1 u q₁ q₂ t₂ h1

/-- A lifted sub-edge is never a `v2`-star edge. -/
theorem up3_ne_W3 (t : Sym2 (Fin n)) (z : Fin n) :
    up3 u q₁ q₂ t ≠ W3 u q₁ q₂ z := by
  obtain ⟨t₁, t₂, rfl⟩ := sym2_eq_pair t
  intro h0
  simp only [up3, Sym2.map_mk, W3] at h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact emb3_ne_v2 u q₁ q₂ t₁ h1
  · exact emb3_ne_v2 u q₁ q₂ t₂ h1

/-- Every vertex is special or a sub-board vertex. -/
theorem vertex3_cases (w : Fin (n+3)) :
    u = w ∨ v1 u q₁ = w ∨ v2 u q₁ q₂ = w ∨ (∃ z, emb3 u q₁ q₂ z = w) := by
  by_cases h1 : w = u
  · exact Or.inl h1.symm
  by_cases h2 : w = v1 u q₁
  · exact Or.inr (Or.inl h2.symm)
  by_cases h3 : w = v2 u q₁ q₂
  · exact Or.inr (Or.inr (Or.inl h3.symm))
  exact Or.inr (Or.inr (Or.inr (emb3_range u q₁ q₂ h1 h2 h3)))

/-- The `v1`-`v2` edge is not a lifted sub-edge. -/
theorem v1v2_ne_up3 (x : Sym2 (Fin n)) : up3 u q₁ q₂ x ≠ s(v1 u q₁, v2 u q₁ q₂) := by
  obtain ⟨x₁, x₂, rfl⟩ := sym2_eq_pair x
  intro h0
  simp only [up3, Sym2.map_mk] at h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact emb3_ne_v1 u q₁ q₂ x₁ h1
  · exact emb3_ne_v2 u q₁ q₂ x₁ h1

/-- The `v1`-`v2` edge is not a `u`-star edge. -/
theorem v1v2_ne_U3 (z : Fin n) : s(v1 u q₁, v2 u q₁ q₂) ≠ U3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact v1_ne_u u q₁ h1
  · exact emb3_ne_v1 u q₁ q₂ z h1.symm

/-- The `v1`-`v2` edge is not a `v1`-star edge. -/
theorem v1v2_ne_V3 (z : Fin n) : s(v1 u q₁, v2 u q₁ q₂) ≠ V3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb3_ne_v2 u q₁ q₂ z h2.symm
  · exact emb3_ne_v1 u q₁ q₂ z h1.symm

/-- The `v1`-`v2` edge is not a `v2`-star edge. -/
theorem v1v2_ne_W3 (z : Fin n) : s(v1 u q₁, v2 u q₁ q₂) ≠ W3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact v1_ne_v2 u q₁ q₂ h1
  · exact emb3_ne_v1 u q₁ q₂ z h1.symm

/-- The hub-`v1` edge is not a `v1`-star edge. -/
theorem uv1_ne_V3 (z : Fin n) : s(u, v1 u q₁) ≠ V3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact v1_ne_u u q₁ h1.symm
  · exact emb3_ne_u u q₁ q₂ z h1.symm

/-- The hub-`v2` edge is not a `v1`-star edge. -/
theorem uv2_ne_V3 (z : Fin n) : s(u, v2 u q₁ q₂) ≠ V3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact v1_ne_u u q₁ h1.symm
  · exact emb3_ne_u u q₁ q₂ z h1.symm

/-- The hub-`v1` edge is not a `v2`-star edge. -/
theorem uv1_ne_W3 (z : Fin n) : s(u, v1 u q₁) ≠ W3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact v2_ne_u u q₁ q₂ h1.symm
  · exact emb3_ne_u u q₁ q₂ z h1.symm

/-- The hub-`v2` edge is not a `v2`-star edge. -/
theorem uv2_ne_W3 (z : Fin n) : s(u, v2 u q₁ q₂) ≠ W3 u q₁ q₂ z := by
  intro h0
  rcases Sym2.eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact v2_ne_u u q₁ q₂ h1.symm
  · exact emb3_ne_u u q₁ q₂ z h1.symm

/-- Every board edge is either lifted from the sub-board or meets the special triple. -/
theorem cover3 (e : Sym2 (Fin (n+3))) :
    e ∈ boardEdges (n+3) →
    (∃ x ∈ boardEdges n, up3 u q₁ q₂ x = e) ∨
      e = s(u, v1 u q₁) ∨ e = s(u, v2 u q₁ q₂) ∨ e = s(v1 u q₁, v2 u q₁ q₂) ∨
      (∃ z, e = U3 u q₁ q₂ z) ∨ (∃ z, e = V3 u q₁ q₂ z) ∨ (∃ z, e = W3 u q₁ q₂ z) := by
  intro he
  obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp he
  rcases vertex3_cases u q₁ q₂ x with rfl | rfl | rfl | ⟨z, rfl⟩
  · rcases vertex3_cases u q₁ q₂ y with rfl | rfl | rfl | ⟨z', rfl⟩
    · exact absurd rfl hxy
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z', rfl⟩))))
  · rcases vertex3_cases u q₁ q₂ y with rfl | rfl | rfl | ⟨z', rfl⟩
    · exact Or.inr (Or.inl (Sym2.eq_swap))
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z', rfl⟩)))))
  · rcases vertex3_cases u q₁ q₂ y with rfl | rfl | rfl | ⟨z', rfl⟩
    · exact Or.inr (Or.inr (Or.inl (Sym2.eq_swap)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap))))
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z', rfl⟩)))))
  · rcases vertex3_cases u q₁ q₂ y with rfl | rfl | rfl | ⟨z', rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, Sym2.eq_swap⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, Sym2.eq_swap⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, Sym2.eq_swap⟩)))))
    · have hu : u ∉ s(emb3 u q₁ q₂ z, emb3 u q₁ q₂ z') := by
        intro h
        rcases Sym2.mem_iff.mp h with h1 | h1
        · exact emb3_ne_u u q₁ q₂ z h1.symm
        · exact emb3_ne_u u q₁ q₂ z' h1.symm
      have hv1 : v1 u q₁ ∉ s(emb3 u q₁ q₂ z, emb3 u q₁ q₂ z') := by
        intro h
        rcases Sym2.mem_iff.mp h with h1 | h1
        · exact emb3_ne_v1 u q₁ q₂ z h1.symm
        · exact emb3_ne_v1 u q₁ q₂ z' h1.symm
      have hv2 : v2 u q₁ q₂ ∉ s(emb3 u q₁ q₂ z, emb3 u q₁ q₂ z') := by
        intro h
        rcases Sym2.mem_iff.mp h with h1 | h1
        · exact emb3_ne_v2 u q₁ q₂ z h1.symm
        · exact emb3_ne_v2 u q₁ q₂ z' h1.symm
      exact Or.inl (sub_of_not3 u q₁ q₂ he hu hv1 hv2)

/- ## Extracting real clique numbers from the virtual board -/

/-- The virtual first-player position `b` lifts into the real position `B`:
the real clique number is at least the virtual one. -/
theorem omega_b3_bound {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+3)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B) :
    (graphOf b).cliqueNum ≤ (graphOf B).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf b).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  have hcard : (C.image (emb3 u q₁ q₂)).card = C.card :=
    Finset.card_image_of_injective C (emb3_inj u q₁ q₂)
  have hclique : (graphOf B).IsClique (C.image (emb3 u q₁ q₂)) := by
    rw [SimpleGraph.isClique_iff]
    intro p hp p' hp' hpp
    simp only [Finset.mem_coe, Finset.mem_image] at hp hp'
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨z', hz', rfl⟩ := hp'
    have hzz : z ≠ z' := fun h0 => hpp (by rw [h0])
    have hadj : (graphOf b).Adj z z' := hCs hz hz' hzz
    have hand : s(z, z') ∈ (↑b : Set (Sym2 (Fin n))) ∧ z ≠ z' := hadj
    have hmem : s(z, z') ∈ b := Finset.mem_coe.mp hand.1
    have hB : up3 u q₁ q₂ (s(z, z')) ∈ B :=
      (hb (s(z, z')) (mem_boardEdges_iff.mpr ⟨z, z', hzz, rfl⟩)).mp hmem
    simp only [up3, Sym2.map_mk] at hB
    have hfin' : s(emb3 u q₁ q₂ z, emb3 u q₁ q₂ z') ∈ (↑B : Set (Sym2 (Fin (n+3)))) ∧
        emb3 u q₁ q₂ z ≠ emb3 u q₁ q₂ z' := ⟨Finset.mem_coe.mpr hB, hpp⟩
    have hfin : (graphOf B).Adj (emb3 u q₁ q₂ z) (emb3 u q₁ q₂ z') := hfin'
    exact hfin
  rw [← hCcard, ← hcard]
  exact hclique.card_le_cliqueNum

/-- A set of non-special vertices of a red clique maps onto a sub-board clique. -/
theorem clique_lift_sub3 {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+3)))}
    {C : Finset (Fin (n+3))}
    (hn : 0 < n)
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A)
    (hCs : (graphOf A).IsClique ↑C)
    (S : Finset (Fin (n+3)))
    (hSC : ∀ w ∈ S, w ∈ C)
    (hns : ∀ w ∈ S, w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂) :
    S.card ≤ (graphOf a).cliqueNum := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hg' : ∀ w : Fin (n+3), w ≠ u → w ≠ v1 u q₁ → w ≠ v2 u q₁ q₂ →
      emb3 u q₁ q₂ (Function.invFun (emb3 u q₁ q₂) w) = w := by
    intro w h1 h2 h3
    obtain ⟨z, hz⟩ := emb3_range u q₁ q₂ h1 h2 h3
    have hli : Function.invFun (emb3 u q₁ q₂) (emb3 u q₁ q₂ z) = z :=
      Function.leftInverse_invFun (emb3_inj u q₁ q₂) z
    rw [← hz, hli]
  have hinj : (S.image (Function.invFun (emb3 u q₁ q₂))).card = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro w hw w' hw' hww
    have hn1 := hns w hw
    have hn2 := hns w' hw'
    have e1 : emb3 u q₁ q₂ (Function.invFun (emb3 u q₁ q₂) w) = w :=
      hg' w hn1.1 hn1.2.1 hn1.2.2
    have e2 : emb3 u q₁ q₂ (Function.invFun (emb3 u q₁ q₂) w') = w' :=
      hg' w' hn2.1 hn2.2.1 hn2.2.2
    rw [← e1, ← e2, hww]
  have hcl : (graphOf a).IsClique ↑(S.image (Function.invFun (emb3 u q₁ q₂))) := by
    rw [SimpleGraph.isClique_iff]
    intro x hx y hy hne
    simp only [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨w, hwS, rfl⟩ := hx
    obtain ⟨w', hwS', rfl⟩ := hy
    have hww : w ≠ w' := fun h0 => hne (by rw [h0])
    have hn1 := hns w hwS
    have hn2 := hns w' hwS'
    have hadj : (graphOf A).Adj w w' := hCs (hSC w hwS) (hSC w' hwS') hww
    have hAw : s(w, w') ∈ A := Finset.mem_coe.mp hadj.1
    have e1 : emb3 u q₁ q₂ (Function.invFun (emb3 u q₁ q₂) w) = w :=
      hg' w hn1.1 hn1.2.1 hn1.2.2
    have e2 : emb3 u q₁ q₂ (Function.invFun (emb3 u q₁ q₂) w') = w' :=
      hg' w' hn2.1 hn2.2.1 hn2.2.2
    have hgne : Function.invFun (emb3 u q₁ q₂) w ≠ Function.invFun (emb3 u q₁ q₂) w' := by
      intro h0
      apply hww
      rw [← e1, ← e2, h0]
    have hup : up3 u q₁ q₂
        (s(Function.invFun (emb3 u q₁ q₂) w, Function.invFun (emb3 u q₁ q₂) w')) = s(w, w') := by
      simp only [up3, Sym2.map_mk, e1, e2]
    have hfree : s(Function.invFun (emb3 u q₁ q₂) w, Function.invFun (emb3 u q₁ q₂) w')
        ∈ boardEdges n :=
      mem_boardEdges_iff.mpr ⟨_, _, hgne, rfl⟩
    have hin : s(Function.invFun (emb3 u q₁ q₂) w, Function.invFun (emb3 u q₁ q₂) w') ∈ a :=
      (ha _ hfree).mpr (by rw [hup]; exact hAw)
    exact graphOf_adj hgne hin
  rw [← hinj]
  exact hcl.card_le_cliqueNum

/-- The real clique number is at most the maximum of the sub-board clique number plus
one and four: a red clique avoids the special triple, uses one of its vertices, or is
contained in `{v1, v2}` together with the two common red neighbours. -/
theorem omega_A3_bound (hn : 0 < n)
    {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+3)))}
    {K : Finset (Fin n)} (hK : K.card ≤ 2)
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A)
    (hUA : s(u, v1 u q₁) ∉ A ∧ s(u, v2 u q₁ q₂) ∉ A)
    (hPFW : ∀ z : Fin n, V3 u q₁ q₂ z ∈ A → W3 u q₁ q₂ z ∈ A → z ∈ K) :
    (graphOf A).cliqueNum ≤ max ((graphOf a).cliqueNum + 1) 4 := by
  obtain ⟨C, hC⟩ := (graphOf A).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  rw [← hCcard]
  by_cases hv12 : v1 u q₁ ∈ C ∧ v2 u q₁ q₂ ∈ C
  · -- both special neighbours, without the hub: at most four vertices
    have huC : u ∉ C := by
      intro hc
      exact hUA.1 (edge_of_adj (hCs hc hv12.1 (v1_ne_u u q₁).symm))
    have hsub : ∀ w ∈ C,
        w ∈ insert (v1 u q₁) (insert (v2 u q₁ q₂) (K.image (emb3 u q₁ q₂))) := by
      intro w hw
      rcases vertex3_cases u q₁ q₂ w with hw0 | hw0 | hw0 | ⟨z, rfl⟩
      · subst hw0
        exact absurd hw huC
      · rw [hw0]; exact Finset.mem_insert_self _ _
      · rw [hw0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hne1 : emb3 u q₁ q₂ z ≠ v1 u q₁ := emb3_ne_v1 u q₁ q₂ z
        have hadj1 : (graphOf A).Adj (emb3 u q₁ q₂ z) (v1 u q₁) := hCs hw hv12.1 hne1
        have hA1 : s(emb3 u q₁ q₂ z, v1 u q₁) ∈ A := edge_of_adj hadj1
        rw [Sym2.eq_swap] at hA1
        have hne2 : emb3 u q₁ q₂ z ≠ v2 u q₁ q₂ := emb3_ne_v2 u q₁ q₂ z
        have hadj2 : (graphOf A).Adj (emb3 u q₁ q₂ z) (v2 u q₁ q₂) := hCs hw hv12.2 hne2
        have hA2 : s(emb3 u q₁ q₂ z, v2 u q₁ q₂) ∈ A := edge_of_adj hadj2
        rw [Sym2.eq_swap] at hA2
        have hz := hPFW z hA1 hA2
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
    have hCK : (K.image (emb3 u q₁ q₂)).card = K.card :=
      Finset.card_image_of_injective K (emb3_inj u q₁ q₂)
    have h1 : v2 u q₁ q₂ ∉ K.image (emb3 u q₁ q₂) := by
      intro hc
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hc
      exact emb3_ne_v2 u q₁ q₂ z hz
    have h2 : v1 u q₁ ∉ insert (v2 u q₁ q₂) (K.image (emb3 u q₁ q₂)) := by
      intro hc
      rcases Finset.mem_insert.mp hc with hc | hc
      · exact v1_ne_v2 u q₁ q₂ hc
      · obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hc
        exact emb3_ne_v1 u q₁ q₂ z hz
    have hT : (insert (v1 u q₁) (insert (v2 u q₁ q₂) (K.image (emb3 u q₁ q₂)))).card ≤ 4 := by
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hCK]
      omega
    exact le_trans (Finset.card_le_card hsub) (le_trans hT (Nat.le_max_right _ _))
  · -- at most one special vertex: erase it and lift the rest
    by_cases hvu : u ∈ C
    · have hwne : ∀ w ∈ C, w ≠ u → w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
        intro w hw hwu
        refine ⟨hwu, fun hc => ?_, fun hc => ?_⟩
        · exact hUA.1 (edge_of_adj (hCs hvu (hc ▸ hw) (v1_ne_u u q₁).symm))
        · exact hUA.2 (edge_of_adj (hCs hvu (hc ▸ hw) (v2_ne_u u q₁ q₂).symm))
      have hsub := clique_lift_sub3 u q₁ q₂ hn ha hCs (C.erase u)
        (fun w hw => (Finset.mem_erase.mp hw).2)
        (fun w hw => hwne w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
      rw [Finset.card_erase_of_mem hvu] at hsub
      omega
    · by_cases hv1C : v1 u q₁ ∈ C
      · have hwne : ∀ w ∈ C, w ≠ v1 u q₁ → w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
          intro w hw hw1
          refine ⟨fun hc => hvu (hc ▸ hw), hw1, fun hc => ?_⟩
          exact hv12 ⟨hv1C, hc ▸ hw⟩
        have hsub := clique_lift_sub3 u q₁ q₂ hn ha hCs (C.erase (v1 u q₁))
          (fun w hw => (Finset.mem_erase.mp hw).2)
          (fun w hw => hwne w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
        rw [Finset.card_erase_of_mem hv1C] at hsub
        omega
      · by_cases hv2C : v2 u q₁ q₂ ∈ C
        · have hwne : ∀ w ∈ C, w ≠ v2 u q₁ q₂ → w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
            intro w hw hw2
            exact ⟨fun hc => hvu (hc ▸ hw), fun hc => hv1C (hc ▸ hw), hw2⟩
          have hsub := clique_lift_sub3 u q₁ q₂ hn ha hCs (C.erase (v2 u q₁ q₂))
            (fun w hw => (Finset.mem_erase.mp hw).2)
            (fun w hw => hwne w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
          rw [Finset.card_erase_of_mem hv2C] at hsub
          omega
        · have hwne : ∀ w ∈ C, w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
            intro w hw
            exact ⟨fun hc => hvu (hc ▸ hw), fun hc => hv1C (hc ▸ hw), fun hc => hv2C (hc ▸ hw)⟩
          have h0 := clique_lift_sub3 u q₁ q₂ hn ha hCs C (fun w hw => hw) hwne
          omega

/-- In the sub-board phase no red clique uses two special vertices (all three edges of the
special triangle are outside `A`), so the real clique number is at most the sub-board
clique number plus one. -/
theorem omega_Aa_bound (hn : 0 < n)
    {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+3)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A)
    (htri : s(u, v1 u q₁) ∉ A ∧ s(u, v2 u q₁ q₂) ∉ A ∧ s(v1 u q₁, v2 u q₁ q₂) ∉ A) :
    (graphOf A).cliqueNum ≤ (graphOf a).cliqueNum + 1 := by
  obtain ⟨C, hC⟩ := (graphOf A).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  rw [← hCcard]
  have h1 : u ∈ C → v1 u q₁ ∉ C := by
    intro hu hv
    exact htri.1 (edge_of_adj (hCs hu hv (v1_ne_u u q₁).symm))
  have h2 : u ∈ C → v2 u q₁ q₂ ∉ C := by
    intro hu hv
    exact htri.2.1 (edge_of_adj (hCs hu hv (v2_ne_u u q₁ q₂).symm))
  have h3 : v1 u q₁ ∈ C → v2 u q₁ q₂ ∉ C := by
    intro hv1 hv2
    exact htri.2.2 (edge_of_adj (hCs hv1 hv2 (v1_ne_v2 u q₁ q₂)))
  by_cases hvu : u ∈ C
  · have hwne : ∀ w ∈ C.erase u, w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
      intro w hw
      have hwC := (Finset.mem_erase.mp hw).2
      refine ⟨(Finset.mem_erase.mp hw).1, fun hc => ?_, fun hc => ?_⟩
      · exact h1 hvu (hc ▸ hwC)
      · exact h2 hvu (hc ▸ hwC)
    have hsub := clique_lift_sub3 u q₁ q₂ hn ha hCs (C.erase u)
      (fun w hw => (Finset.mem_erase.mp hw).2) hwne
    rw [Finset.card_erase_of_mem hvu] at hsub
    omega
  · by_cases hv1C : v1 u q₁ ∈ C
    · have hwne : ∀ w ∈ C.erase (v1 u q₁), w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
        intro w hw
        have hwC := (Finset.mem_erase.mp hw).2
        refine ⟨fun hc => hvu (hc ▸ hwC), (Finset.mem_erase.mp hw).1, fun hc => ?_⟩
        exact h3 hv1C (hc ▸ hwC)
      have hsub := clique_lift_sub3 u q₁ q₂ hn ha hCs (C.erase (v1 u q₁))
        (fun w hw => (Finset.mem_erase.mp hw).2) hwne
      rw [Finset.card_erase_of_mem hv1C] at hsub
      omega
    · by_cases hv2C : v2 u q₁ q₂ ∈ C
      · have hwne : ∀ w ∈ C.erase (v2 u q₁ q₂), w ≠ u ∧ w ≠ v1 u q₁ ∧ w ≠ v2 u q₁ q₂ := by
          intro w hw
          have hwC := (Finset.mem_erase.mp hw).2
          refine ⟨fun hc => hvu (hc ▸ hwC), fun hc => hv1C (hc ▸ hwC),
            (Finset.mem_erase.mp hw).1⟩
        have hsub := clique_lift_sub3 u q₁ q₂ hn ha hCs (C.erase (v2 u q₁ q₂))
          (fun w hw => (Finset.mem_erase.mp hw).2) hwne
        rw [Finset.card_erase_of_mem hv2C] at hsub
        omega
      · have h0 := clique_lift_sub3 u q₁ q₂ hn ha hCs C (fun w hw => hw)
          (fun w hw => ⟨fun hc => hvu (hc ▸ hw), fun hc => hv1C (hc ▸ hw),
            fun hc => hv2C (hc ▸ hw)⟩)
        omega

/-- At an exhausted real board the virtual win contradicts Alice's real win. -/
theorem extract3 {A B : Finset (Sym2 (Fin (n+3)))} {b a : Finset (Sym2 (Fin n))}
    {K : Finset (Fin n)} {F : ℕ} {τ : Bool}
    (hn10 : 10 ≤ n)
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B)
    (hfreeR : boardEdges (n+3) \ (A ∪ B) = ∅)
    (hvirt : FirstWins n 1 1 (winA n) F τ b a)
    (hK : K.card ≤ 2)
    (hUA : s(u, v1 u q₁) ∉ A ∧ s(u, v2 u q₁ q₂) ∉ A)
    (hPFW : ∀ z : Fin n, V3 u q₁ q₂ z ∈ A → W3 u q₁ q₂ z ∈ A → z ∈ K)
    (hAB : winA (n+3) A B) : False := by
  have hsub : boardEdges (n+3) ⊆ A ∪ B := by
    intro e he
    by_contra hce
    have hm : e ∈ boardEdges (n+3) \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨he, hce⟩
    rw [hfreeR] at hm
    exact Finset.notMem_empty e hm
  have hvfree : boardEdges n \ (b ∪ a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hc : up3 u q₁ q₂ x ∈ A ∪ B := hsub (up3_mem_board u q₁ q₂ hx1)
    rcases Finset.mem_union.mp hc with h1 | h1
    · exact hx2 (Finset.mem_union.mpr (Or.inr ((ha x hx1).mpr h1)))
    · exact hx2 (Finset.mem_union.mpr (Or.inl ((hb x hx1).mpr h1)))
  have hvirt2 : (graphOf a).cliqueNum < (graphOf b).cliqueNum :=
    (firstwins_free_empty hvfree).mp hvirt
  have hsubAB : boardEdges n ⊆ b ∪ a := by
    intro e he
    by_contra hce
    have hm : e ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨he, hce⟩
    rw [hvfree] at hm
    exact Finset.notMem_empty e hm
  have hsubAB' : boardEdges n ⊆ a ∪ b := by
    rw [Finset.union_comm]
    exact hsubAB
  have hram := ramsey_three_four (p := a) (q := b) (by omega : (10 : ℕ) ≤ n) hsubAB'
  have h4 : 4 ≤ (graphOf b).cliqueNum := by
    rcases hram with h3 | h3
    · omega
    · exact h3
  have h1 : (graphOf A).cliqueNum ≤ max ((graphOf a).cliqueNum + 1) 4 :=
    omega_A3_bound u q₁ q₂ (by omega) hK ha hUA hPFW
  have h3 : (graphOf b).cliqueNum ≤ (graphOf B).cliqueNum := omega_b3_bound u q₁ q₂ hb
  have hAB' : (graphOf B).cliqueNum < (graphOf A).cliqueNum := hAB
  omega

/- ## The `S2'` phase master induction -/

/-- Adding one red edge to the red side keeps disjointness. -/
theorem disjoint_grow_left {A B : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (hPD : Disjoint A B) (heB : e ∉ B) : Disjoint (A ∪ {e}) B :=
  (Finset.disjoint_union_right.mpr ⟨hPD.symm, Finset.disjoint_singleton_right.mpr heB⟩).symm

/-- Adding one red and one blue edge to disjoint sides keeps disjointness. -/
theorem disjoint_grow {A B : Finset (Sym2 (Fin n))} {e ep : Sym2 (Fin n)}
    (hPD : Disjoint A B) (heB : e ∉ B) (hepA : ep ∉ A) (hee : e ≠ ep) :
    Disjoint (A ∪ {e}) (B ∪ {ep}) :=
  Finset.disjoint_union_right.mpr
    ⟨disjoint_grow_left hPD heB,
      (Finset.disjoint_union_right.mpr
        ⟨(Finset.disjoint_singleton_right.mpr hepA).symm,
          Finset.disjoint_singleton_right.mpr (Finset.mem_singleton.not.mpr hee)⟩).symm⟩

/-- Master induction for the `S2'` phase: strong induction on the real free count `r`,
with fuel equal to it.  The virtual game mirrors the sub-board; all `u`-star edges are
red, the `u`-`v1` and `u`-`v2` edges are blue, and the common red neighbours of `v1,v2`
stay inside the two-element set `K`.  The implications `hPW`/`hPV` record that a one-sided
red star edge into the sub-board only arises opposite a blue partner edge, and the safety
implications `hSAF1`/`hSAF2` that Bob only ever claims a star edge as a partner response
while the virtual game is alive. -/
theorem mt3b_aux (hn10 : 10 ≤ n) :
    ∀ r : ℕ, ∀ τ : Bool,
      ∀ {A B : Finset (Sym2 (Fin (n+3)))} {a b : Finset (Sym2 (Fin n))} {K : Finset (Fin n)}
        {F : ℕ},
        (boardEdges (n+3) \ (A ∪ B)).card = r →
        (∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A) →
        (∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B) →
        (boardEdges n \ (b ∪ a)).card = F →
        (∀ z : Fin n, U3 u q₁ q₂ z ∈ A) →
        (s(u, v1 u q₁) ∈ B ∧ s(u, v2 u q₁ q₂) ∈ B) →
        K.card ≤ 2 →
        (∀ z : Fin n, V3 u q₁ q₂ z ∈ A → W3 u q₁ q₂ z ∈ A → z ∈ K) →
        (∀ z : Fin n, W3 u q₁ q₂ z ∈ A → z ∈ K ∨ V3 u q₁ q₂ z ∈ B) →
        (∀ z : Fin n, V3 u q₁ q₂ z ∈ A → z ∈ K ∨ W3 u q₁ q₂ z ∈ B) →
        (∀ z : Fin n, 0 < F → W3 u q₁ q₂ z ∈ B → V3 u q₁ q₂ z ∈ A) →
        (∀ z : Fin n, 0 < F → V3 u q₁ q₂ z ∈ B → W3 u q₁ q₂ z ∈ A) →
        Disjoint A B →
        FirstWins n 1 1 (winA n) F (!τ) b a →
        FirstWins (n+3) 1 1 (winA (n+3)) r τ A B → False := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
  intro τ A B a b K F hfree ha hb hF hU hUB hK hPFW hPW hPV hSAF1 hSAF2 hPD hvirt hreal
  cases τ with
  | false =>
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- the real board is exhausted: compare clique numbers
      subst hr0
      have hf : boardEdges (n+3) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
      exact extract3 u q₁ q₂ hn10 ha hb hf hvirt hK
        ⟨Finset.disjoint_right.mp hPD hUB.1, Finset.disjoint_right.mp hPD hUB.2⟩ hPFW
        ((firstwins_free_empty hf).mp hreal)
    · -- Bob answers with his avatar's winning move, or takes any free edge
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+3) \ (A ∪ B) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      rw [if_neg hne, if_neg Bool.false_ne_true] at hreal
      rcases Nat.eq_zero_or_pos F with hF0 | hFpos
      · subst hF0
        -- the virtual board is done: every free real edge is off the sub-board
        have hv0 : boardEdges n \ (b ∪ a) = ∅ := Finset.card_eq_zero.mp hF
        obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {m} := by
          intro x hx
          constructor
          · intro h1
            exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
          · intro h1
            rcases Finset.mem_union.mp h1 with h2 | h2
            · exact (hb x hx).mpr h2
            · exfalso
              rw [Finset.mem_singleton] at h2
              have hxba : x ∈ b ∪ a := by
                by_contra hcon
                have hmem : x ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨hx, hcon⟩
                rw [hv0] at hmem
                exact Finset.notMem_empty x hmem
              have hABx : up3 u q₁ q₂ x ∈ A ∪ B := by
                rcases Finset.mem_union.mp hxba with h3 | h3
                · exact Finset.mem_union.mpr (Or.inr ((hb x hx).mp h3))
                · exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h3))
              exact (Finset.mem_sdiff.mp hm).2 (by rw [← h2]; exact hABx)
        have hmA : m ∉ A := fun hc =>
          (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inl hc))
        have hPD' : Disjoint A (B ∪ {m}) :=
          Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr hmA⟩
        have hfree' : (boardEdges (n+3) \ (A ∪ (B ∪ {m}))).card = k := by
          rw [free_right_card hm]; omega
        have hvirt' : FirstWins n 1 1 (winA n) 0 false b a := by
          have hv : FirstWins n 1 1 (winA n) 0 true b a := hvirt
          exact (firstwins_free_empty hv0).mpr ((firstwins_free_empty hv0).mp hv)
        exact ih k (by omega) true hfree' ha hb' hF hU
          ⟨Finset.mem_union_left {m} hUB.1, Finset.mem_union_left {m} hUB.2⟩ hK hPFW
          (fun z h => (hPW z h).imp id (Finset.mem_union_left {m}))
          (fun z h => (hPV z h).imp id (Finset.mem_union_left {m}))
          (fun z hF' => absurd hF' (by omega)) (fun z hF' => absurd hF' (by omega)) hPD' hvirt' (hreal {m} (Finset.singleton_subset_iff.mpr hm)
            (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
      · -- the virtual game is alive: Bob answers with his avatar's winning move
        have hvne : boardEdges n \ (b ∪ a) ≠ ∅ := by
          intro hcon
          have hc0 : (boardEdges n \ (b ∪ a)).card = 0 := by rw [hcon, Finset.card_empty]
          rw [hF] at hc0
          omega
        obtain ⟨t, ht1, hvirt1⟩ := red_ply hFpos hvne hvirt
        have htb : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht1).1
        have heB : up3 u q₁ q₂ t ∈ boardEdges (n+3) \ (A ∪ B) := by
          refine Finset.mem_sdiff.mpr ⟨up3_mem_board u q₁ q₂ htb, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · exact (Finset.mem_sdiff.mp ht1).2
              (Finset.mem_union.mpr (Or.inr ((ha t htb).mpr h1)))
          · exact (Finset.mem_sdiff.mp ht1).2
              (Finset.mem_union.mpr (Or.inl ((hb t htb).mpr h1)))
        have hb' := mirror3_union u q₁ q₂ htb hb
        have hfree' : (boardEdges (n+3) \ (A ∪ (B ∪ {up3 u q₁ q₂ t}))).card = k := by
          rw [free_right_card heB]; omega
        have hF' : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1 := by
          rw [free_left_card ht1]; omega
        have heA' : up3 u q₁ q₂ t ∉ A := fun hc => (Finset.mem_sdiff.mp ht1).2
          (Finset.mem_union.mpr (Or.inr ((ha t htb).mpr hc)))
        have hPD' : Disjoint A (B ∪ {up3 u q₁ q₂ t}) :=
          Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr heA'⟩
        exact ih k (by omega) true hfree' ha hb' hF' hU
          ⟨Finset.mem_union_left _ hUB.1, Finset.mem_union_left _ hUB.2⟩ hK hPFW
          (fun z h => (hPW z h).imp id (Finset.mem_union_left _))
          (fun z h => (hPV z h).imp id (Finset.mem_union_left _))
          (fun z hF' hW => by
            rcases Finset.mem_union.mp hW with h1 | h1
            · exact hSAF1 z (by omega) h1
            · exact absurd (Finset.mem_singleton.mp h1).symm (up3_ne_W3 u q₁ q₂ t z))
          (fun z hF' hV => by
            rcases Finset.mem_union.mp hV with h1 | h1
            · exact hSAF2 z (by omega) h1
            · exact absurd (Finset.mem_singleton.mp h1).symm (up3_ne_V3 u q₁ q₂ t z))
          hPD' hvirt1 (hreal {up3 u q₁ q₂ t} (Finset.singleton_subset_iff.mpr heB)
            (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
  | true =>
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- the real board is exhausted: compare clique numbers
      subst hr0
      have hf : boardEdges (n+3) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
      exact extract3 u q₁ q₂ hn10 ha hb hf hvirt hK
        ⟨Finset.disjoint_right.mp hPD hUB.1, Finset.disjoint_right.mp hPD hUB.2⟩ hPFW
        ((firstwins_free_empty hf).mp hreal)
    · -- Alice moves; classify her edge
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+3) \ (A ∪ B) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      rw [if_neg hne, if_pos rfl] at hreal
      obtain ⟨S, hS1, hS2, hS3⟩ := hreal
      have hcard1 : S.card = 1 := move_card (by omega) hS2
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
      have he : e ∈ boardEdges (n+3) \ (A ∪ B) := hS1 (Finset.mem_singleton.mpr rfl)
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      have hr1 : (boardEdges (n+3) \ ((A ∪ {e}) ∪ B)).card = k := by
        rw [free_left_card he]; omega
      have hvirtT : FirstWins n 1 1 (winA n) F true b a :=
        flip (winA n) winA_mono₁ winA_mono₂ hF hvirt
      -- one-ply finisher: child at `τ = false`, virtual fuel unchanged
      have finish1 : ∀ {e' : Sym2 (Fin (n+3))}
          (ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A ∪ {e'})
          (hU' : ∀ z' : Fin n, U3 u q₁ q₂ z' ∈ A ∪ {e'})
          (hPFW' : ∀ z' : Fin n, V3 u q₁ q₂ z' ∈ A ∪ {e'} → W3 u q₁ q₂ z' ∈ A ∪ {e'} → z' ∈ K)
          (hPW' : ∀ z' : Fin n, W3 u q₁ q₂ z' ∈ A ∪ {e'} → z' ∈ K ∨ V3 u q₁ q₂ z' ∈ B)
          (hPV' : ∀ z' : Fin n, V3 u q₁ q₂ z' ∈ A ∪ {e'} → z' ∈ K ∨ W3 u q₁ q₂ z' ∈ B)
          (hSAF1' : ∀ z' : Fin n, 0 < F → W3 u q₁ q₂ z' ∈ B → V3 u q₁ q₂ z' ∈ A ∪ {e'})
          (hSAF2' : ∀ z' : Fin n, 0 < F → V3 u q₁ q₂ z' ∈ B → W3 u q₁ q₂ z' ∈ A ∪ {e'})
          (hPD' : Disjoint (A ∪ {e'}) B)
          (hfree' : (boardEdges (n+3) \ ((A ∪ {e'}) ∪ B)).card = k)
          (hreal' : FirstWins (n+3) 1 1 (winA (n+3)) k false (A ∪ {e'}) B), False := by
        intro e' ha' hU' hPFW' hPW' hPV' hSAF1' hSAF2' hPD' hfree' hreal'
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          have hfreeR : boardEdges (n+3) \ ((A ∪ {e'}) ∪ B) = ∅ :=
            Finset.card_eq_zero.mp hfree'
          exact extract3 u q₁ q₂ hn10 ha' hb hfreeR hvirt hK
            ⟨Finset.disjoint_right.mp hPD' hUB.1, Finset.disjoint_right.mp hPD' hUB.2⟩ hPFW'
            ((firstwins_free_empty hfreeR).mp hreal')
        · exact ih k (by omega) false hfree' ha' hb hF hU' hUB hK hPFW' hPW' hPV'
            hSAF1' hSAF2' hPD' hvirtT hreal'
      -- two-ply finisher: Bob claimed the partner edge; grandchild at `τ = true`
      have finish2 : ∀ {e' ep : Sym2 (Fin (n+3))} {j : ℕ} (hjk : j < k + 1)
          (ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A ∪ {e'})
          (hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {ep})
          (hU' : ∀ z' : Fin n, U3 u q₁ q₂ z' ∈ A ∪ {e'})
          (hUB' : s(u, v1 u q₁) ∈ B ∪ {ep} ∧ s(u, v2 u q₁ q₂) ∈ B ∪ {ep})
          (hPFW' : ∀ z' : Fin n, V3 u q₁ q₂ z' ∈ A ∪ {e'} → W3 u q₁ q₂ z' ∈ A ∪ {e'} → z' ∈ K)
          (hPW' : ∀ z' : Fin n, W3 u q₁ q₂ z' ∈ A ∪ {e'} → z' ∈ K ∨ V3 u q₁ q₂ z' ∈ B ∪ {ep})
          (hPV' : ∀ z' : Fin n, V3 u q₁ q₂ z' ∈ A ∪ {e'} → z' ∈ K ∨ W3 u q₁ q₂ z' ∈ B ∪ {ep})
          (hSAF1' : ∀ z' : Fin n, 0 < F → W3 u q₁ q₂ z' ∈ B ∪ {ep} → V3 u q₁ q₂ z' ∈ A ∪ {e'})
          (hSAF2' : ∀ z' : Fin n, 0 < F → V3 u q₁ q₂ z' ∈ B ∪ {ep} → W3 u q₁ q₂ z' ∈ A ∪ {e'})
          (hPD' : Disjoint (A ∪ {e'}) (B ∪ {ep}))
          (hfree' : (boardEdges (n+3) \ ((A ∪ {e'}) ∪ (B ∪ {ep}))).card = j)
          (hreal' : FirstWins (n+3) 1 1 (winA (n+3)) j true (A ∪ {e'}) (B ∪ {ep})), False := by
        intro e' ep j hjk ha' hb' hU' hUB' hPFW' hPW' hPV' hSAF1' hSAF2' hPD' hfree' hreal'
        exact ih j hjk true hfree' ha' hb' hF hU' hUB' hK hPFW' hPW' hPV'
          hSAF1' hSAF2' hPD' hvirt hreal'
      rcases cover3 u q₁ q₂ e he1 with ⟨w, hw, hwE⟩ | huv1 | huv2 | hv1v2 | hU3 | hV3 | hW3
      · -- Alice's edge is lifted from the sub-board: mirror it in the virtual game
        have hwfree : w ∈ boardEdges n \ (b ∪ a) := by
          refine Finset.mem_sdiff.mpr ⟨hw, fun hc => he2 ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · rw [← hwE]; exact Finset.mem_union.mpr (Or.inr ((hb w hw).mp h1))
          · rw [← hwE]; exact Finset.mem_union.mpr (Or.inl ((ha w hw).mp h1))
        have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr ⟨w, hwfree⟩
        obtain ⟨j, rfl⟩ : ∃ j, F = j + 1 := ⟨F - 1, by omega⟩
        have hvne : boardEdges n \ (b ∪ a) ≠ ∅ := by
          intro h0
          rw [h0] at hwfree
          exact Finset.notMem_empty w hwfree
        rw [firstwins_succ] at hvirt
        rw [Bool.not_true] at hvirt
        rw [if_neg hvne, if_neg Bool.false_ne_true] at hvirt
        have hvirt' : FirstWins n 1 1 (winA n) j true b (a ∪ {w}) :=
          hvirt {w} (Finset.singleton_subset_iff.mpr hwfree)
            (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)])
        have hF' : (boardEdges n \ (b ∪ (a ∪ {w}))).card = j := by
          have h2 : b ∪ (a ∪ {w}) = (b ∪ {w}) ∪ a := by
            rw [Finset.union_right_comm, Finset.union_assoc]
          rw [h2, free_left_card hwfree]; omega
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ∪ {w} ↔ up3 u q₁ q₂ x ∈ A ∪ {e} := by
          intro x hx
          rw [← hwE]
          exact mirror3_union u q₁ q₂ hw ha x hx
        exact ih k (by omega) false hr1
          ha' hb hF'
          (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
          hUB hK
          (fun z' hV hW => by
            rcases Finset.mem_union.mp hV with hV1 | hV2
            · rcases Finset.mem_union.mp hW with hW1 | hW2
              · exact hPFW z' hV1 hW1
              · exact absurd (hwE.trans (Finset.mem_singleton.mp hW2).symm)
                  (up3_ne_W3 u q₁ q₂ w z')
            · exact absurd (hwE.trans (Finset.mem_singleton.mp hV2).symm)
                (up3_ne_V3 u q₁ q₂ w z'))
          (fun z' hW => by
            rcases Finset.mem_union.mp hW with hW1 | hW2
            · exact hPW z' hW1
            · exact absurd (hwE.trans (Finset.mem_singleton.mp hW2).symm)
                (up3_ne_W3 u q₁ q₂ w z'))
          (fun z' hV => by
            rcases Finset.mem_union.mp hV with hV1 | hV2
            · exact hPV z' hV1
            · exact absurd (hwE.trans (Finset.mem_singleton.mp hV2).symm)
                (up3_ne_V3 u q₁ q₂ w z'))
          (fun z' hF'' hW => Finset.mem_union.mpr (Or.inl (hSAF1 z' (by omega) hW)))
          (fun z' hF'' hV => Finset.mem_union.mpr (Or.inl (hSAF2 z' (by omega) hV)))
          (disjoint_grow_left hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))))
          hvirt' hS3
      · exact he2 (by rw [huv1]; exact Finset.mem_union.mpr (Or.inr hUB.1))
      · exact he2 (by rw [huv2]; exact Finset.mem_union.mpr (Or.inr hUB.2))
      · -- Alice claims the v1-v2 edge: a pass for the virtual game
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A ∪ {e} := by
          intro x hx
          rw [hv1v2]
          exact mirror3_pass u q₁ q₂ (fun x => v1v2_ne_up3 u q₁ q₂ x) ha x hx
        exact finish1 ha'
          (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
          (fun z' hV hW => by
            rcases Finset.mem_union.mp hV with hV1 | hV2
            · rcases Finset.mem_union.mp hW with hW1 | hW2
              · exact hPFW z' hV1 hW1
              · exact absurd (hv1v2.symm.trans (Finset.mem_singleton.mp hW2).symm)
                  (v1v2_ne_W3 u q₁ q₂ z')
            · exact absurd (hv1v2.symm.trans (Finset.mem_singleton.mp hV2).symm)
                (v1v2_ne_V3 u q₁ q₂ z'))
          (fun z' hW => by
            rcases Finset.mem_union.mp hW with hW1 | hW2
            · exact hPW z' hW1
            · exact absurd (hv1v2.symm.trans (Finset.mem_singleton.mp hW2).symm)
                (v1v2_ne_W3 u q₁ q₂ z'))
          (fun z' hV => by
            rcases Finset.mem_union.mp hV with hV1 | hV2
            · exact hPV z' hV1
            · exact absurd (hv1v2.symm.trans (Finset.mem_singleton.mp hV2).symm)
                (v1v2_ne_V3 u q₁ q₂ z'))
          (fun z' hF' hW => Finset.mem_union.mpr (Or.inl (hSAF1 z' hF' hW)))
          (fun z' hF' hV => Finset.mem_union.mpr (Or.inl (hSAF2 z' hF' hV)))
          (disjoint_grow_left hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))))
          hr1 hS3
      · obtain ⟨z, hz⟩ := hU3
        exact he2 (by rw [hz]; exact Finset.mem_union.mpr (Or.inl (hU z)))
      · -- Alice claims a v1-star edge into the sub-board
        obtain ⟨z, hz⟩ := hV3
        subst hz
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A ∪ {V3 u q₁ q₂ z} :=
          mirror3_pass u q₁ q₂ (fun x => up3_ne_V3 u q₁ q₂ x z) ha
        have hPFW3 : ∀ z' : Fin n, V3 u q₁ q₂ z' ∈ A ∪ {V3 u q₁ q₂ z} →
            W3 u q₁ q₂ z' ∈ A ∪ {V3 u q₁ q₂ z} → z' ∈ K := by
          intro z' hV hW
          rcases Finset.mem_union.mp hV with hV1 | hV2
          · rcases Finset.mem_union.mp hW with hW1 | hW2
            · exact hPFW z' hV1 hW1
            · exact absurd (Finset.mem_singleton.mp hW2) (V3_ne_W3 u q₁ q₂ z z').symm
          · have hz'z : z' = z := V3_inj u q₁ q₂ (Finset.mem_singleton.mp hV2)
            rw [hz'z] at hW ⊢
            rcases Finset.mem_union.mp hW with hW1 | hW2
            · rcases hPW z hW1 with h2 | h2
              · exact h2
              · exact absurd (Finset.mem_union.mpr (Or.inr h2)) he2
            · exact absurd (Finset.mem_singleton.mp hW2) (V3_ne_W3 u q₁ q₂ z z).symm
        have hPD' : Disjoint (A ∪ {V3 u q₁ q₂ z}) B :=
          disjoint_grow_left hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))
        by_cases hzK : z ∈ K
        · -- one-ply round: the virtual game is untouched
          exact finish1 ha'
            (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
            hPFW3
            (fun z' hW => by
              rcases Finset.mem_union.mp hW with hW1 | hW2
              · exact hPW z' hW1
              · exact absurd (Finset.mem_singleton.mp hW2) (V3_ne_W3 u q₁ q₂ z z').symm)
            (fun z' hV => by
              rcases Finset.mem_union.mp hV with hV1 | hV2
              · rcases hPV z' hV1 with h2 | h2
                · exact Or.inl h2
                · exact Or.inr h2
              · have hz'z : z' = z := V3_inj u q₁ q₂ (Finset.mem_singleton.mp hV2)
                rw [hz'z]
                exact Or.inl hzK)
            (fun z' hF' hW => Finset.mem_union.mpr (Or.inl (hSAF1 z' hF' hW)))
            (fun z' hF' hV => Finset.mem_union.mpr (Or.inl (hSAF2 z' hF' hV)))
            hPD' hr1 hS3
        · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · -- the real board is exhausted after Alice's move
            subst hk0
            have hfR : boardEdges (n+3) \ (A ∪ {V3 u q₁ q₂ z} ∪ B) = ∅ :=
              Finset.card_eq_zero.mp hr1
            exact extract3 u q₁ q₂ hn10 ha' hb hfR hvirt hK
              ⟨fun hc => by
                rcases Finset.mem_union.mp hc with h1 | h1
                · exact Finset.disjoint_right.mp hPD hUB.1 h1
                · exact absurd (Finset.mem_singleton.mp h1) (uv1_ne_V3 u q₁ q₂ z),
                fun hc => by
                  rcases Finset.mem_union.mp hc with h1 | h1
                  · exact Finset.disjoint_right.mp hPD hUB.2 h1
                  · exact absurd (Finset.mem_singleton.mp h1) (uv2_ne_V3 u q₁ q₂ z)⟩
              hPFW3 ((firstwins_free_empty hfR).mp hS3)
          · -- z is not a common red neighbour: Bob answers with the partner edge W3 z
            have hW3nA : W3 u q₁ q₂ z ∉ A := fun hc => by
              rcases hPW z hc with h2 | h2
              · exact hzK h2
              · exact he2 (Finset.mem_union.mpr (Or.inr h2))
            have hW3board : W3 u q₁ q₂ z ∈ boardEdges (n+3) :=
              boardEdges_mk (emb3_ne_v2 u q₁ q₂ z).symm
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            have hf1 : boardEdges (n+3) \ (A ∪ {V3 u q₁ q₂ z} ∪ B) ≠ ∅ := by
              intro h0
              have hc0 : (boardEdges (n+3) \ (A ∪ {V3 u q₁ q₂ z} ∪ B)).card = 0 := by
                rw [h0, Finset.card_empty]
              rw [hr1] at hc0
              omega
            rw [firstwins_succ] at hS3
            rw [if_neg hf1, if_neg Bool.false_ne_true] at hS3
            by_cases hwfree : W3 u q₁ q₂ z ∈ boardEdges (n+3) \ (A ∪ {V3 u q₁ q₂ z} ∪ B)
            · -- Bob claims the partner edge W3 z (two-ply round)
              exact finish2 (by omega)
                ha'
                (mirror3_pass u q₁ q₂ (fun x => up3_ne_W3 u q₁ q₂ x z) hb)
                (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
                ⟨Finset.mem_union.mpr (Or.inl hUB.1), Finset.mem_union.mpr (Or.inl hUB.2)⟩
                hPFW3
                (fun z' hW' => by
                  rcases Finset.mem_union.mp hW' with hW1 | hW2
                  · rcases hPW z' hW1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · exact absurd (Finset.mem_singleton.mp hW2) (V3_ne_W3 u q₁ q₂ z z').symm)
                (fun z' hV' => by
                  rcases Finset.mem_union.mp hV' with hV1 | hV2
                  · rcases hPV z' hV1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · have hz'z : z' = z := V3_inj u q₁ q₂ (Finset.mem_singleton.mp hV2)
                    rw [hz'z]
                    exact Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))
                (fun z' hF'' hW' => by
                  rcases Finset.mem_union.mp hW' with hW1 | hW2
                  · rcases Nat.eq_zero_or_pos F with h0 | hpos
                    · exact absurd hF'' (by omega)
                    · exact Finset.mem_union.mpr (Or.inl (hSAF1 z' hpos hW1))
                  · have hz'z : z' = z := W3_inj u q₁ q₂ (Finset.mem_singleton.mp hW2)
                    rw [hz'z]
                    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
                (fun z' hF'' hV' => by
                  rcases Finset.mem_union.mp hV' with hV1 | hV2
                  · rcases Nat.eq_zero_or_pos F with h0 | hpos
                    · exact absurd hF'' (by omega)
                    · exact Finset.mem_union.mpr (Or.inl (hSAF2 z' hpos hV1))
                  · exact absurd (Finset.mem_singleton.mp hV2) (V3_ne_W3 u q₁ q₂ z' z))
                (disjoint_grow hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))) hW3nA
                  (V3_ne_W3 u q₁ q₂ z z))
                (by rw [free_right_card hwfree]; omega)
                (hS3 {W3 u q₁ q₂ z} (Finset.singleton_subset_iff.mpr hwfree)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
            · -- W3 z is already blue: the virtual board is done, Bob takes any free edge
              have hF0 : F = 0 := by
                rcases Nat.eq_zero_or_pos F with h0 | hpos
                · exact h0
                · exfalso
                  have hW3nB : W3 u q₁ q₂ z ∉ B := fun hc =>
                    he2 (Finset.mem_union.mpr (Or.inl (hSAF1 z hpos hc)))
                  exact hwfree (Finset.mem_sdiff.mpr ⟨hW3board, fun hc => by
                    rcases Finset.mem_union.mp hc with h1 | h1
                    · rcases Finset.mem_union.mp h1 with h2 | h2
                      · exact hW3nA h2
                      · exact absurd (Finset.mem_singleton.mp h2)
                          (V3_ne_W3 u q₁ q₂ z z).symm
                    · exact hW3nB h1⟩)
              have hW3B : W3 u q₁ q₂ z ∈ B := by
                by_contra hcon
                exact hwfree (Finset.mem_sdiff.mpr ⟨hW3board, fun hc => by
                  rcases Finset.mem_union.mp hc with h1 | h1
                  · rcases Finset.mem_union.mp h1 with h2 | h2
                    · exact hW3nA h2
                    · exact absurd (Finset.mem_singleton.mp h2) (V3_ne_W3 u q₁ q₂ z z).symm
                  · exact hcon h1⟩)
              have hv0 : boardEdges n \ (b ∪ a) = ∅ :=
                Finset.card_eq_zero.mp (by rw [hF]; exact hF0)
              obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hf1
              have hmA : m ∉ A := fun hc =>
                (Finset.mem_sdiff.mp hm).2
                  (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hc))))
              have hmV3 : V3 u q₁ q₂ z ≠ m := fun h =>
                (Finset.mem_sdiff.mp hm).2
                  (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
                    (Or.inr (Finset.mem_singleton.mpr h.symm)))))
              have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {m} := by
                intro x hx
                constructor
                · intro h1
                  exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
                · intro h1
                  rcases Finset.mem_union.mp h1 with h2 | h2
                  · exact (hb x hx).mpr h2
                  · exfalso
                    have hxba : x ∈ b ∪ a := by
                      by_contra hcon
                      have hmem : x ∈ boardEdges n \ (b ∪ a) :=
                        Finset.mem_sdiff.mpr ⟨hx, hcon⟩
                      rw [hv0] at hmem
                      exact Finset.notMem_empty x hmem
                    have hxsub : up3 u q₁ q₂ x ∈ A ∪ B := by
                      rcases Finset.mem_union.mp hxba with h3 | h3
                      · exact Finset.mem_union.mpr (Or.inr ((hb x hx).mp h3))
                      · exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h3))
                    have hmAB : m ∈ A ∪ B := by
                      rw [← Finset.mem_singleton.mp h2]
                      exact hxsub
                    exact (Finset.mem_sdiff.mp hm).2 (by
                      rcases Finset.mem_union.mp hmAB with h4 | h4
                      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h4)))
                      · exact Finset.mem_union.mpr (Or.inr h4))
              exact finish2 (by omega)
                ha'
                hb'
                (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
                ⟨Finset.mem_union.mpr (Or.inl hUB.1), Finset.mem_union.mpr (Or.inl hUB.2)⟩
                hPFW3
                (fun z' hW' => by
                  rcases Finset.mem_union.mp hW' with hW1 | hW2
                  · rcases hPW z' hW1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · exact absurd (Finset.mem_singleton.mp hW2) (V3_ne_W3 u q₁ q₂ z z').symm)
                (fun z' hV' => by
                  rcases Finset.mem_union.mp hV' with hV1 | hV2
                  · rcases hPV z' hV1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · have hz'z : z' = z := V3_inj u q₁ q₂ (Finset.mem_singleton.mp hV2)
                    rw [hz'z]
                    exact Or.inr (Finset.mem_union.mpr (Or.inl hW3B)))
                (fun z' hF'' _ => absurd hF'' (by omega))
                (fun z' hF'' _ => absurd hF'' (by omega))
                (disjoint_grow hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))) hmA
                  hmV3)
                (by rw [free_right_card hm]; omega)
                (hS3 {m} (Finset.singleton_subset_iff.mpr hm)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
      · -- Alice claims a v2-star edge into the sub-board
        obtain ⟨z, hz⟩ := hW3
        subst hz
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A ∪ {W3 u q₁ q₂ z} :=
          mirror3_pass u q₁ q₂ (fun x => up3_ne_W3 u q₁ q₂ x z) ha
        have hPFW3 : ∀ z' : Fin n, V3 u q₁ q₂ z' ∈ A ∪ {W3 u q₁ q₂ z} →
            W3 u q₁ q₂ z' ∈ A ∪ {W3 u q₁ q₂ z} → z' ∈ K := by
          intro z' hV hW
          rcases Finset.mem_union.mp hV with hV1 | hV2
          · rcases Finset.mem_union.mp hW with hW1 | hW2
            · exact hPFW z' hV1 hW1
            · have hz'z : z' = z := W3_inj u q₁ q₂ (Finset.mem_singleton.mp hW2)
              rw [hz'z] at hV1 ⊢
              rcases hPV z hV1 with h2 | h2
              · exact h2
              · exact absurd (Finset.mem_union.mpr (Or.inr h2)) he2
          · exact absurd (Finset.mem_singleton.mp hV2) (V3_ne_W3 u q₁ q₂ z' z)
        have hPD' : Disjoint (A ∪ {W3 u q₁ q₂ z}) B :=
          disjoint_grow_left hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))
        by_cases hzK : z ∈ K
        · -- one-ply round: the virtual game is untouched
          exact finish1 ha'
            (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
            hPFW3
            (fun z' hW => by
              rcases Finset.mem_union.mp hW with hW1 | hW2
              · exact hPW z' hW1
              · have hz'z : z' = z := W3_inj u q₁ q₂ (Finset.mem_singleton.mp hW2)
                rw [hz'z]
                exact Or.inl hzK)
            (fun z' hV => by
              rcases Finset.mem_union.mp hV with hV1 | hV2
              · exact hPV z' hV1
              · exact absurd (Finset.mem_singleton.mp hV2) (V3_ne_W3 u q₁ q₂ z' z))
            (fun z' hF' hW => Finset.mem_union.mpr (Or.inl (hSAF1 z' hF' hW)))
            (fun z' hF' hV => Finset.mem_union.mpr (Or.inl (hSAF2 z' hF' hV)))
            hPD' hr1 hS3
        · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · -- the real board is exhausted after Alice's move
            subst hk0
            have hfR : boardEdges (n+3) \ (A ∪ {W3 u q₁ q₂ z} ∪ B) = ∅ :=
              Finset.card_eq_zero.mp hr1
            exact extract3 u q₁ q₂ hn10 ha' hb hfR hvirt hK
              ⟨fun hc => by
                rcases Finset.mem_union.mp hc with h1 | h1
                · exact Finset.disjoint_right.mp hPD hUB.1 h1
                · exact absurd (Finset.mem_singleton.mp h1) (uv1_ne_W3 u q₁ q₂ z),
                fun hc => by
                  rcases Finset.mem_union.mp hc with h1 | h1
                  · exact Finset.disjoint_right.mp hPD hUB.2 h1
                  · exact absurd (Finset.mem_singleton.mp h1) (uv2_ne_W3 u q₁ q₂ z)⟩
              hPFW3 ((firstwins_free_empty hfR).mp hS3)
          · -- z is not a common red neighbour: Bob answers with the partner edge V3 z
            have hV3nA : V3 u q₁ q₂ z ∉ A := fun hc => by
              rcases hPV z hc with h2 | h2
              · exact hzK h2
              · exact he2 (Finset.mem_union.mpr (Or.inr h2))
            have hV3board : V3 u q₁ q₂ z ∈ boardEdges (n+3) :=
              boardEdges_mk (emb3_ne_v1 u q₁ q₂ z).symm
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            have hf1 : boardEdges (n+3) \ (A ∪ {W3 u q₁ q₂ z} ∪ B) ≠ ∅ := by
              intro h0
              have hc0 : (boardEdges (n+3) \ (A ∪ {W3 u q₁ q₂ z} ∪ B)).card = 0 := by
                rw [h0, Finset.card_empty]
              rw [hr1] at hc0
              omega
            rw [firstwins_succ] at hS3
            rw [if_neg hf1, if_neg Bool.false_ne_true] at hS3
            by_cases hwfree : V3 u q₁ q₂ z ∈ boardEdges (n+3) \ (A ∪ {W3 u q₁ q₂ z} ∪ B)
            · -- Bob claims the partner edge V3 z (two-ply round)
              exact finish2 (by omega)
                ha'
                (mirror3_pass u q₁ q₂ (fun x => up3_ne_V3 u q₁ q₂ x z) hb)
                (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
                ⟨Finset.mem_union.mpr (Or.inl hUB.1), Finset.mem_union.mpr (Or.inl hUB.2)⟩
                hPFW3
                (fun z' hW' => by
                  rcases Finset.mem_union.mp hW' with hW1 | hW2
                  · rcases hPW z' hW1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · have hz'z : z' = z := W3_inj u q₁ q₂ (Finset.mem_singleton.mp hW2)
                    rw [hz'z]
                    exact Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))
                (fun z' hV' => by
                  rcases Finset.mem_union.mp hV' with hV1 | hV2
                  · rcases hPV z' hV1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · exact absurd (Finset.mem_singleton.mp hV2) (V3_ne_W3 u q₁ q₂ z' z))
                (fun z' hF'' hW' => by
                  rcases Finset.mem_union.mp hW' with hW1 | hW2
                  · rcases Nat.eq_zero_or_pos F with h0 | hpos
                    · exact absurd hF'' (by omega)
                    · exact Finset.mem_union.mpr (Or.inl (hSAF1 z' hpos hW1))
                  · exact absurd (Finset.mem_singleton.mp hW2).symm (V3_ne_W3 u q₁ q₂ z z'))
                (fun z' hF'' hV' => by
                  rcases Finset.mem_union.mp hV' with hV1 | hV2
                  · rcases Nat.eq_zero_or_pos F with h0 | hpos
                    · exact absurd hF'' (by omega)
                    · exact Finset.mem_union.mpr (Or.inl (hSAF2 z' hpos hV1))
                  · have hz'z : z' = z := V3_inj u q₁ q₂ (Finset.mem_singleton.mp hV2)
                    rw [hz'z]
                    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
                (disjoint_grow hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))) hV3nA
                  (V3_ne_W3 u q₁ q₂ z z).symm)
                (by rw [free_right_card hwfree]; omega)
                (hS3 {V3 u q₁ q₂ z} (Finset.singleton_subset_iff.mpr hwfree)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
            · -- V3 z is already blue: the virtual board is done, Bob takes any free edge
              have hF0 : F = 0 := by
                rcases Nat.eq_zero_or_pos F with h0 | hpos
                · exact h0
                · exfalso
                  have hV3nB : V3 u q₁ q₂ z ∉ B := fun hc =>
                    he2 (Finset.mem_union.mpr (Or.inl (hSAF2 z hpos hc)))
                  exact hwfree (Finset.mem_sdiff.mpr ⟨hV3board, fun hc => by
                    rcases Finset.mem_union.mp hc with h1 | h1
                    · rcases Finset.mem_union.mp h1 with h2 | h2
                      · exact hV3nA h2
                      · exact absurd (Finset.mem_singleton.mp h2) (V3_ne_W3 u q₁ q₂ z z)
                    · exact hV3nB h1⟩)
              have hV3B : V3 u q₁ q₂ z ∈ B := by
                by_contra hcon
                exact hwfree (Finset.mem_sdiff.mpr ⟨hV3board, fun hc => by
                  rcases Finset.mem_union.mp hc with h1 | h1
                  · rcases Finset.mem_union.mp h1 with h2 | h2
                    · exact hV3nA h2
                    · exact absurd (Finset.mem_singleton.mp h2) (V3_ne_W3 u q₁ q₂ z z)
                  · exact hcon h1⟩)
              have hv0 : boardEdges n \ (b ∪ a) = ∅ :=
                Finset.card_eq_zero.mp (by rw [hF]; exact hF0)
              obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hf1
              have hmA : m ∉ A := fun hc =>
                (Finset.mem_sdiff.mp hm).2
                  (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hc))))
              have hmW3 : W3 u q₁ q₂ z ≠ m := fun h =>
                (Finset.mem_sdiff.mp hm).2
                  (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
                    (Or.inr (Finset.mem_singleton.mpr h.symm)))))
              have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {m} := by
                intro x hx
                constructor
                · intro h1
                  exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
                · intro h1
                  rcases Finset.mem_union.mp h1 with h2 | h2
                  · exact (hb x hx).mpr h2
                  · exfalso
                    have hxba : x ∈ b ∪ a := by
                      by_contra hcon
                      have hmem : x ∈ boardEdges n \ (b ∪ a) :=
                        Finset.mem_sdiff.mpr ⟨hx, hcon⟩
                      rw [hv0] at hmem
                      exact Finset.notMem_empty x hmem
                    have hxsub : up3 u q₁ q₂ x ∈ A ∪ B := by
                      rcases Finset.mem_union.mp hxba with h3 | h3
                      · exact Finset.mem_union.mpr (Or.inr ((hb x hx).mp h3))
                      · exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h3))
                    have hmAB : m ∈ A ∪ B := by
                      rw [← Finset.mem_singleton.mp h2]
                      exact hxsub
                    exact (Finset.mem_sdiff.mp hm).2 (by
                      rcases Finset.mem_union.mp hmAB with h4 | h4
                      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h4)))
                      · exact Finset.mem_union.mpr (Or.inr h4))
              exact finish2 (by omega)
                ha'
                hb'
                (fun z' => Finset.mem_union.mpr (Or.inl (hU z')))
                ⟨Finset.mem_union.mpr (Or.inl hUB.1), Finset.mem_union.mpr (Or.inl hUB.2)⟩
                hPFW3
                (fun z' hW' => by
                  rcases Finset.mem_union.mp hW' with hW1 | hW2
                  · rcases hPW z' hW1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · have hz'z : z' = z := W3_inj u q₁ q₂ (Finset.mem_singleton.mp hW2)
                    rw [hz'z]
                    exact Or.inr (Finset.mem_union.mpr (Or.inl hV3B)))
                (fun z' hV' => by
                  rcases Finset.mem_union.mp hV' with hV1 | hV2
                  · rcases hPV z' hV1 with h2 | h2
                    · exact Or.inl h2
                    · exact Or.inr (Finset.mem_union.mpr (Or.inl h2))
                  · exact absurd (Finset.mem_singleton.mp hV2) (V3_ne_W3 u q₁ q₂ z' z))
                (fun z' hF'' _ => absurd hF'' (by omega))
                (fun z' hF'' _ => absurd hF'' (by omega))
                (disjoint_grow hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))) hmA
                  hmW3)
                (by rw [free_right_card hm]; omega)
                (hS3 {m} (Finset.singleton_subset_iff.mpr hm)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))

end Sub3

/- ## Game-normalisation helpers -/

/-- Bulk version of `grow_red`: the first player may claim a whole finite set of still-free
edges, in either turn state, at unchanged fuel. -/
theorem grow_red_finset {n : ℕ} (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (mono₁ : ∀ {r r' b : Finset (Sym2 (Fin n))}, win r b → r ⊆ r' → win r' b)
    (mono₂ : ∀ {r b b' : Finset (Sym2 (Fin n))}, win r b → b' ⊆ b → win r b') :
    ∀ (E : Finset (Sym2 (Fin n))) (j : ℕ) (τ : Bool) (b a : Finset (Sym2 (Fin n))),
      (∀ e ∈ E, e ∈ boardEdges n \ (b ∪ a)) →
      FirstWins n 1 1 win j τ b a → FirstWins n 1 1 win j τ (b ∪ E) a := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro j τ b a _ h; rw [Finset.union_empty]; exact h
  | @insert e E' heE ih =>
    intro j τ b a hE h
    have hE' : ∀ x ∈ E', x ∈ boardEdges n \ (b ∪ a) :=
      fun x hx => hE x (Finset.mem_insert_of_mem hx)
    have he : e ∈ boardEdges n \ (b ∪ a) := hE e (Finset.mem_insert_self e E')
    by_cases heP : e ∈ b ∪ E'
    · have heq : b ∪ insert e E' = b ∪ E' := by
        rw [Finset.union_insert, Finset.insert_eq_self.mpr heP]
      rw [heq]
      exact ih j τ b a hE' h
    · obtain ⟨heB, heNA⟩ := Finset.mem_sdiff.mp he
      have he' : e ∈ boardEdges n \ ((b ∪ E') ∪ a) := by
        refine Finset.mem_sdiff.mpr ⟨heB, fun hc => ?_⟩
        rcases Finset.mem_union.mp hc with hc | hc
        · exact heP hc
        · exact heNA (Finset.mem_union.mpr (Or.inr hc))
      have heq : b ∪ insert e E' = (b ∪ E') ∪ {e} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [heq]
      rcases grow_red win mono₁ mono₂ j with ⟨g₁, g₂⟩
      cases τ with
      | true => exact g₁ (b ∪ E') a e he' (ih j true b a hE' h)
      | false => exact g₂ (b ∪ E') a e he' (ih j false b a hE' h)
/-- Iterated `fuel_down`: a win at fuel `j` is a win at the current number of free edges,
provided that number is at most `j`. -/
theorem fuel_down_to {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop} :
    ∀ (j : ℕ) (τ : Bool) (b a : Finset (Sym2 (Fin n))),
      (boardEdges n \ (b ∪ a)).card ≤ j →
      FirstWins n 1 1 win j τ b a →
      FirstWins n 1 1 win (boardEdges n \ (b ∪ a)).card τ b a := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro τ b a hle h
    rcases Nat.lt_or_ge (boardEdges n \ (b ∪ a)).card j with hlt | hge
    · exact ih (j - 1) (by omega) τ b a (by omega) (fuel_down j τ b a hlt h)
    · have hj : (boardEdges n \ (b ∪ a)).card = j := by omega
      rw [hj]
      exact h

/- ## Master induction for the phase before the `S2'` triple is fixed -/

/-- Master induction for the phase before the `S2'` triple is fixed: strong induction on the
real free count `r`, one real ply per round.  Alice's sub-board moves are mirrored by the
virtual second player.  The first triple-zone move she plays hands over to `mt3b_aux`: if her
move is `s(u, v2)` the special triple is relabelled to `(v1, u, v2)` (which fixes the embedding,
so the mirrors are unchanged), otherwise the triple stays and Bob claims `s(u, v2)`; when
`s(u, v2)` is already blue the handover is one ply after a virtual turn flip.  All `u`-star
edges are given up on Alice's side at the handover, so the virtual game freezes there.  Bob's
only triangle-zone move is `s(u, v2)`, played only when the virtual board is exhausted. -/
theorem mt3a_aux {n : ℕ} (hn10 : 10 ≤ n) (u : Fin (n+3)) (q₁ : Fin (n+2)) (q₂ : Fin (n+1))
    (b₀ : Fin n) (e2 : Sym2 (Fin (n+3))) :
    ∀ r : ℕ, ∀ τ : Bool,
      ∀ {A B : Finset (Sym2 (Fin (n+3)))} {a b : Finset (Sym2 (Fin n))} {F : ℕ},
        (boardEdges (n+3) \ (A ∪ B)).card = r →
        (∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ A) →
        (∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B) →
        (boardEdges n \ (b ∪ a)).card = F →
        Disjoint A B →
        s(u, v1 u q₁) ∈ B →
        (∀ f ∈ A, f ∉ (boardEdges n).image (up3 u q₁ q₂) →
          f = U3 u q₁ q₂ b₀ ∨ f = e2) →
        (∀ f ∈ B, f ∉ (boardEdges n).image (up3 u q₁ q₂) →
          f = s(u, v1 u q₁) ∨ f = s(u, v2 u q₁ q₂)) →
        (s(u, v2 u q₁ q₂) ∈ B → τ = true ∧ F = 0) →
        ((∃ c : Fin n, e2 = U3 u q₁ q₂ c) ∨ (∃ c : Fin n, e2 = V3 u q₁ q₂ c) ∨
          (∃ c : Fin n, e2 = W3 u q₁ q₂ c) ∨
          (∃ w₀ : Sym2 (Fin n), w₀ ∈ boardEdges n ∧ e2 = up3 u q₁ q₂ w₀)) →
        FirstWins n 1 1 (winA n) F (!τ) b a →
        FirstWins (n+3) 1 1 (winA (n+3)) r τ A B → False := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
  intro τ A B a b F hfree ha hb hF hPD hxyB hAtri hBtri hv2τ hshape_e2 hvirt hreal
  have nimg : ∀ {f : Sym2 (Fin (n+3))}, (∀ x ∈ boardEdges n, up3 u q₁ q₂ x ≠ f) →
      f ∉ (boardEdges n).image (up3 u q₁ q₂) := by
    intro f hc hcimg
    rcases Finset.mem_image.mp hcimg with ⟨x, hx, hxe⟩
    exact hc x hx hxe
  have huv1A : s(u, v1 u q₁) ∉ A := by
    intro hmem
    rcases hAtri _ hmem (nimg fun x _ => up3_ne_u u q₁ q₂) with h1 | h1
    · rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact emb3_ne_v1 u q₁ q₂ b₀ h3.symm
      · exact v1_ne_u u q₁ h3
    · rcases hshape_e2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, _, hw₀⟩
      · rcases Sym2.eq_iff.mp (h1.trans hc).symm with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact emb3_ne_v1 u q₁ q₂ c h3
        · exact emb3_ne_u u q₁ q₂ c h3
      · rcases Sym2.eq_iff.mp (h1.trans hc).symm with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact v1_ne_u u q₁ h2
        · exact emb3_ne_u u q₁ q₂ c h3
      · rcases Sym2.eq_iff.mp (h1.trans hc) with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact v2_ne_u u q₁ q₂ h2.symm
        · exact emb3_ne_u u q₁ q₂ c h2.symm
      · exact up3_ne_u u q₁ q₂ (hw₀.symm.trans h1.symm)
  have huv2A : s(u, v2 u q₁ q₂) ∉ A := by
    intro hmem
    rcases hAtri _ hmem (nimg fun x _ => up3_ne_u u q₁ q₂) with h1 | h1
    · rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact emb3_ne_v2 u q₁ q₂ b₀ h3.symm
      · exact v2_ne_u u q₁ q₂ h3
    · rcases hshape_e2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, _, hw₀⟩
      · rcases Sym2.eq_iff.mp (h1.trans hc).symm with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact emb3_ne_v2 u q₁ q₂ c h3
        · exact emb3_ne_u u q₁ q₂ c h3
      · exact uv2_ne_V3 u q₁ q₂ c (h1.trans hc)
      · rcases Sym2.eq_iff.mp (h1.trans hc) with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact v2_ne_u u q₁ q₂ h2.symm
        · exact emb3_ne_u u q₁ q₂ c h2.symm
      · exact up3_ne_u u q₁ q₂ (hw₀.symm.trans h1.symm)
  -- paired V3/W3 edges of Alice are jointly impossible (used at the exhausted-board leaves)
  have hPFWe : ∀ z : Fin n, V3 u q₁ q₂ z ∈ A → W3 u q₁ q₂ z ∈ A → False := by
    intro z hV hW
    rcases hAtri _ hV (nimg fun x _ => up3_ne_V3 u q₁ q₂ x z) with h1 | h1
    · exact absurd h1.symm (U3_ne_V3 u q₁ q₂ b₀ z)
    · rcases hAtri _ hW (nimg fun x _ => up3_ne_W3 u q₁ q₂ x z) with h2 | h2
      · exact absurd h2.symm (U3_ne_W3 u q₁ q₂ b₀ z)
      · rcases hshape_e2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, _, hw₀⟩
        · exact absurd (hc.symm.trans h1.symm) (U3_ne_V3 u q₁ q₂ c z)
        · exact absurd (h2.trans hc).symm (V3_ne_W3 u q₁ q₂ c z)
        · exact absurd (h1.trans hc) (V3_ne_W3 u q₁ q₂ z c)
        · exact absurd (hw₀.symm.trans h1.symm) (up3_ne_V3 u q₁ q₂ w₀ z)
  cases τ with
  | false =>
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- the real board is exhausted: compare clique numbers
      subst hr0
      have hf : boardEdges (n+3) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
      exact extract3 (K := (∅ : Finset (Fin n))) u q₁ q₂ hn10 ha hb hf hvirt
        (Nat.zero_le _)
        ⟨huv1A, huv2A⟩ (fun z hV hW => (hPFWe z hV hW).elim)
        ((firstwins_free_empty hf).mp hreal)
    · -- Bob answers; classify the virtual fuel
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hpos : 0 < (boardEdges (n+3) \ (A ∪ B)).card := by omega
      have hne : boardEdges (n+3) \ (A ∪ B) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hpos)
      rw [if_neg hne, if_neg Bool.false_ne_true] at hreal
      rcases Nat.eq_zero_or_pos F with hF0 | hFpos
      · subst hF0
        -- the virtual board is done: Bob claims the triangle edge `s(u, v2)`
        have hv2free : s(u, v2 u q₁ q₂) ∈ boardEdges (n+3) \ (A ∪ B) := by
          refine Finset.mem_sdiff.mpr
            ⟨mem_boardEdges_iff.mpr ⟨u, v2 u q₁ q₂, (v2_ne_u u q₁ q₂).symm, rfl⟩, ?_⟩
          intro hc
          rcases Finset.mem_union.mp hc with h1 | h1
          · exact huv2A h1
          · exact absurd (hv2τ h1).1 Bool.false_ne_true
        have hvfree0 : boardEdges n \ (b ∪ a) = ∅ := Finset.card_eq_zero.mp hF
        have hvirt' : FirstWins n 1 1 (winA n) 0 false b a :=
          (firstwins_free_empty hvfree0).mpr ((firstwins_free_empty hvfree0).mp hvirt)
        have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {s(u, v2 u q₁ q₂)} := by
          intro x hx
          constructor
          · intro h1; exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
          · intro h1
            rcases Finset.mem_union.mp h1 with h2 | h2
            · exact (hb x hx).mpr h2
            · rw [Finset.mem_singleton] at h2
              exact absurd h2 (up3_ne_u u q₁ q₂)
        have hBtri' : ∀ f ∈ B ∪ {s(u, v2 u q₁ q₂)},
            f ∉ (boardEdges n).image (up3 u q₁ q₂) →
            f = s(u, v1 u q₁) ∨ f = s(u, v2 u q₁ q₂) := by
          intro f hf hfi
          rcases Finset.mem_union.mp hf with h1 | h1
          · exact hBtri f h1 hfi
          · exact Or.inr (Finset.mem_singleton.mp h1)
        have hPD' : Disjoint A (B ∪ {s(u, v2 u q₁ q₂)}) :=
          Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr huv2A⟩
        have hfree' : (boardEdges (n+3) \ (A ∪ (B ∪ {s(u, v2 u q₁ q₂)}))).card = k := by
          rw [free_right_card hv2free]; omega
        exact ih k (by omega) true hfree' ha hb' hF hPD'
          (Finset.mem_union_left _ hxyB) hAtri hBtri' (fun _ => ⟨rfl, rfl⟩) hshape_e2
          hvirt' (hreal _ (Finset.singleton_subset_iff.mpr hv2free)
            (by rw [Finset.card_singleton, Nat.min_eq_left hpos]))
      · -- the virtual game is alive: Bob answers with his avatar's move
        have hvne : boardEdges n \ (b ∪ a) ≠ ∅ := by
          intro hcon
          have hc0 : (boardEdges n \ (b ∪ a)).card = 0 := by rw [hcon, Finset.card_empty]
          rw [hF] at hc0
          omega
        obtain ⟨t, ht1, hvirt1⟩ := red_ply hFpos hvne hvirt
        have htb : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht1).1
        have heB : up3 u q₁ q₂ t ∈ boardEdges (n+3) \ (A ∪ B) := by
          refine Finset.mem_sdiff.mpr ⟨up3_mem_board u q₁ q₂ htb, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · exact (Finset.mem_sdiff.mp ht1).2
              (Finset.mem_union.mpr (Or.inr ((ha t htb).mpr h1)))
          · exact (Finset.mem_sdiff.mp ht1).2
              (Finset.mem_union.mpr (Or.inl ((hb t htb).mpr h1)))
        have hb' := mirror3_union u q₁ q₂ htb hb
        have hF' : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1 := by
          rw [free_left_card ht1]; omega
        have heA' : up3 u q₁ q₂ t ∉ A := fun hc => (Finset.mem_sdiff.mp ht1).2
          (Finset.mem_union.mpr (Or.inr ((ha t htb).mpr hc)))
        have hPD' : Disjoint A (B ∪ {up3 u q₁ q₂ t}) :=
          Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr heA'⟩
        have hBtri' : ∀ f ∈ B ∪ {up3 u q₁ q₂ t},
            f ∉ (boardEdges n).image (up3 u q₁ q₂) →
            f = s(u, v1 u q₁) ∨ f = s(u, v2 u q₁ q₂) := by
          intro f hf hfi
          rcases Finset.mem_union.mp hf with h1 | h1
          · exact hBtri f h1 hfi
          · rw [Finset.mem_singleton] at h1
            exact absurd (Finset.mem_image.mpr ⟨t, htb, h1.symm⟩) hfi
        have hv2τ' : s(u, v2 u q₁ q₂) ∈ B ∪ {up3 u q₁ q₂ t} → true = true ∧ F - 1 = 0 := by
          intro h1
          rcases Finset.mem_union.mp h1 with h2 | h2
          · exact absurd (hv2τ h2).2 (by omega)
          · rw [Finset.mem_singleton] at h2
            exact absurd h2.symm (up3_ne_u u q₁ q₂)
        have hfree' : (boardEdges (n+3) \ (A ∪ (B ∪ {up3 u q₁ q₂ t}))).card = k := by
          rw [free_right_card heB]; omega
        exact ih k (by omega) true hfree' ha hb' hF' hPD'
          (Finset.mem_union_left _ hxyB) hAtri hBtri' hv2τ' hshape_e2 hvirt1
          (hreal _ (Finset.singleton_subset_iff.mpr heB)
            (by rw [Finset.card_singleton, Nat.min_eq_left hpos]))
  | true =>
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- the real board is exhausted: compare clique numbers
      subst hr0
      have hf : boardEdges (n+3) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
      exact extract3 (K := (∅ : Finset (Fin n))) u q₁ q₂ hn10 ha hb hf hvirt
        (Nat.zero_le _)
        ⟨huv1A, huv2A⟩ (fun z hV hW => (hPFWe z hV hW).elim)
        ((firstwins_free_empty hf).mp hreal)
    · -- Alice moves; classify her edge
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+3) \ (A ∪ B) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      rw [if_neg hne, if_pos rfl] at hreal
      obtain ⟨S, hS1, hS2, hS3⟩ := hreal
      have hcard1 : S.card = 1 := move_card (by omega) hS2
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
      have he : e ∈ boardEdges (n+3) \ (A ∪ B) := hS1 (Finset.mem_singleton.mpr rfl)
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      have hr1 : (boardEdges (n+3) \ ((A ∪ {e}) ∪ B)).card = k := by
        rw [free_left_card he]; omega
      -- shared handover to `mt3b_aux` with the same labelling, for a non-lifted move
      -- different from the `u`-`v2` edge
      have elseHand : ∀ K' : Finset (Fin n), K'.card ≤ 2 →
          (∀ z : Fin n, V3 u q₁ q₂ z ∈ A → z ∈ K' ∨ W3 u q₁ q₂ z ∈ B) →
          (∀ z : Fin n, e = V3 u q₁ q₂ z ∨ e = W3 u q₁ q₂ z → z ∈ K') →
          (∀ z : Fin n, W3 u q₁ q₂ z ∈ A → z ∈ K') →
          (∀ x : Sym2 (Fin n), up3 u q₁ q₂ x ≠ e) →
          e ≠ s(u, v2 u q₁ q₂) → False := by
        intro K' hK'c hK1 hK2 hK3 heNI hev2
        -- exclusions from the invariant on `B`
        have hU3nB : ∀ z : Fin n, U3 u q₁ q₂ z ∉ B := by
          intro z hc
          rcases hBtri _ hc (nimg fun x _ => up3_ne_u u q₁ q₂) with h1 | h1
          · rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact emb3_ne_v1 u q₁ q₂ z h3
            · exact v1_ne_u u q₁ h2.symm
          · rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact emb3_ne_v2 u q₁ q₂ z h3
            · exact v2_ne_u u q₁ q₂ h2.symm
        have hW3nB : ∀ z : Fin n, W3 u q₁ q₂ z ∉ B := by
          intro z hc
          rcases hBtri _ hc (nimg fun x _ => up3_ne_W3 u q₁ q₂ x z) with h1 | h1
          · exact uv1_ne_W3 u q₁ q₂ z h1.symm
          · exact uv2_ne_W3 u q₁ q₂ z h1.symm
        have hV3nB : ∀ z : Fin n, V3 u q₁ q₂ z ∉ B := by
          intro z hc
          rcases hBtri _ hc (nimg fun x _ => up3_ne_V3 u q₁ q₂ x z) with h1 | h1
          · exact uv1_ne_V3 u q₁ q₂ z h1.symm
          · exact uv2_ne_V3 u q₁ q₂ z h1.symm
        have hU3board : ∀ z : Fin n, U3 u q₁ q₂ z ∈ boardEdges (n+3) :=
          fun z => boardEdges_mk (emb3_ne_u u q₁ q₂ z).symm
        -- the give-up set of still-free `u`-star edges, claimed by the real Alice
        set E : Finset (Sym2 (Fin (n+3))) :=
          (Finset.univ.image (U3 u q₁ q₂)).filter (fun f => f ∉ A ∪ {e} ∧ f ∉ B) with hEdef
        have hEsubU : E ⊆ Finset.univ.image (U3 u q₁ q₂) := by
          rw [hEdef]
          exact Finset.filter_subset _ _
        have hEfree : ∀ f ∈ E, f ∈ boardEdges (n+3) \ ((A ∪ {e}) ∪ B) := by
          intro f hf
          rw [hEdef] at hf
          obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hf
          obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
          subst hz
          refine Finset.mem_sdiff.mpr ⟨hU3board z, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with hc | hc
          · exact h1 hc
          · exact h2 hc
        have hEfree2 : ∀ f ∈ E, f ∈ boardEdges (n+3) \ ((A ∪ {e}) ∪ (B ∪ {s(u, v2 u q₁ q₂)})) := by
          intro f hf
          rw [hEdef] at hf
          obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hf
          obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
          subst hz
          refine Finset.mem_sdiff.mpr ⟨hU3board z, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with hc | hc
          · rcases Finset.mem_union.mp hc with hc | hc
            · exact h1 (Finset.mem_union.mpr (Or.inl hc))
            · exact h1 (Finset.mem_union.mpr (Or.inr hc))
          · rcases Finset.mem_union.mp hc with hc | hc
            · exact h2 hc
            · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp hc) with ⟨h4, h5⟩ | ⟨h4, h5⟩
              · exact emb3_ne_v2 u q₁ q₂ z h5
              · exact v2_ne_u u q₁ q₂ h4.symm
        have hEmemU : ∀ f ∈ E, ∃ z : Fin n, U3 u q₁ q₂ z = f := by
          intro f hf
          rw [hEdef] at hf
          obtain ⟨hmem, -, -⟩ := Finset.mem_filter.mp hf
          obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
          exact ⟨z, hz⟩
        have hU3inE : ∀ z : Fin n, U3 u q₁ q₂ z ∉ A ∪ {e} → U3 u q₁ q₂ z ∈ E := by
          intro z h1
          rw [hEdef]
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩, h1, ?_⟩
          intro hc
          rcases hBtri _ hc (nimg fun x _ => up3_ne_u u q₁ q₂) with h2 | h2
          · rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact emb3_ne_v1 u q₁ q₂ z h4
            · exact v1_ne_u u q₁ h3.symm
          · rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact emb3_ne_v2 u q₁ q₂ z h4
            · exact v2_ne_u u q₁ q₂ h3.symm
        have hUglass : ∀ z : Fin n, U3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E := by
          intro z
          by_cases h1 : U3 u q₁ q₂ z ∈ A ∪ {e}
          · exact Finset.mem_union.mpr (Or.inl h1)
          · exact Finset.mem_union.mpr (Or.inr (hU3inE z h1))
        have haE : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ (A ∪ {e}) ∪ E := by
          intro x hx
          rw [ha x hx]
          constructor
          · intro h1
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h1)))
          · intro h1
            rcases Finset.mem_union.mp h1 with h2 | h2
            · rcases Finset.mem_union.mp h2 with h3 | h3
              · exact h3
              · exact absurd (Finset.mem_singleton.mp h3) (heNI x)
            · obtain ⟨z, hz⟩ := hEmemU _ h2
              exact absurd hz.symm (up3_ne_u u q₁ q₂)
        have hPD₀ : Disjoint ((A ∪ {e}) ∪ E) B :=
          Finset.disjoint_union_left.mpr
            ⟨disjoint_grow_left hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))),
              Finset.disjoint_left.mpr fun f hf => (Finset.mem_filter.mp hf).2.2⟩
        have hPWg : ∀ z : Fin n, W3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E → z ∈ K' := by
          intro z hW
          rcases Finset.mem_union.mp hW with hW1 | hW2
          · rcases Finset.mem_union.mp hW1 with hW11 | hW12
            · exact hK3 z hW11
            · exact hK2 z (Or.inr (Finset.mem_singleton.mp hW12).symm)
          · obtain ⟨z', hz⟩ := hEmemU _ hW2
            exact absurd hz (U3_ne_W3 u q₁ q₂ z' z)
        have hPVg : ∀ B'' : Finset (Sym2 (Fin (n+3))), B ⊆ B'' →
            ∀ z : Fin n, V3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E → z ∈ K' ∨ W3 u q₁ q₂ z ∈ B'' := by
          intro B'' hBsub z hV
          rcases Finset.mem_union.mp hV with hV1 | hV2
          · rcases Finset.mem_union.mp hV1 with hV11 | hV12
            · rcases hK1 z hV11 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (hBsub h2)
            · exact Or.inl (hK2 z (Or.inl (Finset.mem_singleton.mp hV12).symm))
          · obtain ⟨z', hz⟩ := hEmemU _ hV2
            exact absurd hz (U3_ne_V3 u q₁ q₂ z' z)
        have hPFWg : ∀ z : Fin n, V3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E →
            W3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E → z ∈ K' := fun z _ hW => hPWg z hW
        -- the real game with the give-up set claimed, before Bob's reply
        have hS3g : FirstWins (n+3) 1 1 (winA (n+3)) k false ((A ∪ {e}) ∪ E) B :=
          grow_red_finset (winA (n+3)) winA_mono₁ winA_mono₂ E k false (A ∪ {e}) B hEfree hS3
        have hsub : boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B) ⊆
            boardEdges (n+3) \ ((A ∪ {e}) ∪ B) := by
          intro f hf
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hf
          refine Finset.mem_sdiff.mpr ⟨h1, fun hc => h2 ?_⟩
          rcases Finset.mem_union.mp hc with hc | hc
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hc)))
          · exact Finset.mem_union.mpr (Or.inr hc)
        have hmle : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B)).card ≤ k := by
          refine le_trans (Finset.card_le_card hsub) ?_
          rw [← hr1]
        by_cases hv2B : s(u, v2 u q₁ q₂) ∈ B
        · -- s(u, v2) is blue: the virtual game is frozen (F = 0)
          obtain ⟨-, hF0⟩ := hv2τ hv2B
          have hv0 : boardEdges n \ (b ∪ a) = ∅ := Finset.card_eq_zero.mp (by rw [hF]; omega)
          by_cases hm0 : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B)) = ∅
          · -- the give-up set covered every free edge: flip the frozen turn, hand over
            have hfree'' : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B)).card = 0 := by
              rw [hm0, Finset.card_empty]
            have hflip : FirstWins (n+3) 1 1 (winA (n+3)) 0 true ((A ∪ {e}) ∪ E) B :=
              (firstwins_free_empty hm0).mpr ((firstwins_free_empty hm0).mp hS3g)
            exact mt3b_aux u q₁ q₂ hn10 0 true hfree'' haE hb hF hUglass ⟨hxyB, hv2B⟩ hK'c hPFWg
              (fun z hW => Or.inl (hPWg z hW))
              (fun z hV => hPVg B (Finset.Subset.refl B) z hV)
              (fun z hF' => absurd hF' (by omega)) (fun z hF' => absurd hF' (by omega))
              hPD₀ hvirt hflip
          · -- free edges remain: Bob replies arbitrarily; his reply is off the sub-board
            have hmne : boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B) ≠ ∅ := hm0
            obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hmne
            have hmA'' : m ∉ (A ∪ {e}) ∪ E := fun hc =>
              (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inl hc))
            have hc1 : 1 ≤ (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B)).card :=
              Finset.card_pos.mpr ⟨m, hm⟩
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {m} := by
              intro x hx
              constructor
              · intro h1
                exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
              · intro h1
                rcases Finset.mem_union.mp h1 with h2 | h2
                · exact (hb x hx).mpr h2
                · exfalso
                  have hxeq : up3 u q₁ q₂ x = m := Finset.mem_singleton.mp h2
                  have hxba : x ∈ b ∪ a := by
                    by_contra hcon
                    have hmem : x ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨hx, hcon⟩
                    rw [hv0] at hmem
                    exact Finset.notMem_empty x hmem
                  rcases Finset.mem_union.mp hxba with h3 | h3
                  · refine (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inr ?_))
                    rw [← hxeq]
                    exact (hb x hx).mp h3
                  · refine (Finset.mem_sdiff.mp hm).2 (Finset.mem_union.mpr (Or.inl ?_))
                    rw [← hxeq]
                    exact (haE x hx).mp h3
            rw [firstwins_succ] at hS3g
            rw [if_neg hmne, if_neg Bool.false_ne_true] at hS3g
            have hchild := hS3g {m} (Finset.singleton_subset_iff.mpr hm)
              (by rw [Finset.card_singleton, Nat.min_eq_left hc1])
            have hle'' : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ (B ∪ {m}))).card ≤ j := by
              rw [free_right_card hm]
              omega
            have hreal'' : FirstWins (n+3) 1 1 (winA (n+3))
                (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ (B ∪ {m}))).card true
                ((A ∪ {e}) ∪ E) (B ∪ {m}) :=
              fuel_down_to j true ((A ∪ {e}) ∪ E) (B ∪ {m}) hle'' hchild
            have hPD' : Disjoint ((A ∪ {e}) ∪ E) (B ∪ {m}) :=
              Finset.disjoint_union_right.mpr
                ⟨hPD₀, Finset.disjoint_singleton_right.mpr hmA''⟩
            exact mt3b_aux u q₁ q₂ hn10
              (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ (B ∪ {m}))).card true rfl haE hb' hF
              hUglass ⟨Finset.mem_union.mpr (Or.inl hxyB),
                Finset.mem_union.mpr (Or.inl hv2B)⟩ hK'c hPFWg
              (fun z hW => Or.inl (hPWg z hW))
              (fun z hV => hPVg (B ∪ {m}) Finset.subset_union_left z hV)
              (fun z hF' => absurd hF' (by omega)) (fun z hF' => absurd hF' (by omega))
              hPD' hvirt hreal''
        · -- s(u, v2) is free: the real Bob is answered with the partner edge s(u, v2)
          have hv2free : s(u, v2 u q₁ q₂) ∈ boardEdges (n+3) \ ((A ∪ {e}) ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨boardEdges_mk (v2_ne_u u q₁ q₂).symm, fun hc => ?_⟩
            rcases Finset.mem_union.mp hc with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · exact huv2A h2
              · exact hev2 (Finset.mem_singleton.mp h2).symm
            · exact hv2B h1
          have hV2nE : s(u, v2 u q₁ q₂) ∉ E := by
            intro h1
            obtain ⟨z, hz⟩ := hEmemU _ h1
            rcases Sym2.eq_iff.mp hz.symm with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact emb3_ne_v2 u q₁ q₂ z h3.symm
            · exact v2_ne_u u q₁ q₂ h3
          have hv2free' : s(u, v2 u q₁ q₂) ∈ boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv2free).1, fun hc => ?_⟩
            rcases Finset.mem_union.mp hc with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · exact (Finset.mem_sdiff.mp hv2free).2 (Finset.mem_union.mpr (Or.inl h2))
              · exact hV2nE h2
            · exact hv2B h1
          have hne'' : boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨s(u, v2 u q₁ q₂), hv2free'⟩
          have hc1 : 1 ≤ (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ B)).card :=
            Finset.card_pos.mpr ⟨s(u, v2 u q₁ q₂), hv2free'⟩
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [firstwins_succ] at hS3g
          rw [if_neg hne'', if_neg Bool.false_ne_true] at hS3g
          have hchild := hS3g {s(u, v2 u q₁ q₂)} (Finset.singleton_subset_iff.mpr hv2free')
            (by rw [Finset.card_singleton, Nat.min_eq_left hc1])
          have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {s(u, v2 u q₁ q₂)} :=
            mirror3_pass u q₁ q₂ (fun y => up3_ne_u u q₁ q₂ (w := v2 u q₁ q₂)) hb
          have hSAF1' : ∀ z : Fin n, 0 < F → W3 u q₁ q₂ z ∈ B ∪ {s(u, v2 u q₁ q₂)} →
              V3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E := by
            intro z _ hW
            rcases Finset.mem_union.mp hW with h1 | h1
            · exact absurd h1 (hW3nB z)
            · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h1) with ⟨h2, h3⟩ | ⟨h2, h3⟩
              · exact absurd h2 (v2_ne_u u q₁ q₂)
              · exact absurd h3 (emb3_ne_u u q₁ q₂ z)
          have hSAF2' : ∀ z : Fin n, 0 < F → V3 u q₁ q₂ z ∈ B ∪ {s(u, v2 u q₁ q₂)} →
              W3 u q₁ q₂ z ∈ (A ∪ {e}) ∪ E := by
            intro z _ hV
            rcases Finset.mem_union.mp hV with h1 | h1
            · exact absurd h1 (hV3nB z)
            · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h1) with ⟨h2, h3⟩ | ⟨h2, h3⟩
              · exact absurd h2 (v1_ne_u u q₁)
              · exact absurd h3 (emb3_ne_u u q₁ q₂ z)
          have hv2nA'' : s(u, v2 u q₁ q₂) ∉ (A ∪ {e}) ∪ E := fun hc =>
            (Finset.mem_sdiff.mp hv2free').2 (Finset.mem_union.mpr (Or.inl hc))
          have hPD' : Disjoint ((A ∪ {e}) ∪ E) (B ∪ {s(u, v2 u q₁ q₂)}) :=
            Finset.disjoint_union_right.mpr
              ⟨hPD₀, Finset.disjoint_singleton_right.mpr hv2nA''⟩
          have hle'' : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ (B ∪ {s(u, v2 u q₁ q₂)}))).card
              ≤ j := by
            rw [free_right_card hv2free']
            omega
          have hreal'' : FirstWins (n+3) 1 1 (winA (n+3))
              (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ (B ∪ {s(u, v2 u q₁ q₂)}))).card true
              ((A ∪ {e}) ∪ E) (B ∪ {s(u, v2 u q₁ q₂)}) :=
            fuel_down_to j true ((A ∪ {e}) ∪ E) (B ∪ {s(u, v2 u q₁ q₂)}) hle'' hchild
          exact mt3b_aux u q₁ q₂ hn10
            (boardEdges (n+3) \ (((A ∪ {e}) ∪ E) ∪ (B ∪ {s(u, v2 u q₁ q₂)}))).card true rfl
            haE hb' hF hUglass
            ⟨Finset.mem_union.mpr (Or.inl hxyB),
              Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩ hK'c hPFWg
            (fun z hW => Or.inl (hPWg z hW))
            (fun z hV => hPVg (B ∪ {s(u, v2 u q₁ q₂)}) Finset.subset_union_left z hV)
            hSAF1' hSAF2' hPD' hvirt hreal''
      -- shape-dependent covering set for the handover: `e2 = V3 c` forces `c ∈ K'`
      have hK1gen : ∀ (K' : Finset (Fin n)), (∀ z : Fin n, e2 = V3 u q₁ q₂ z → z ∈ K') →
          ∀ z : Fin n, V3 u q₁ q₂ z ∈ A → z ∈ K' ∨ W3 u q₁ q₂ z ∈ B := by
        intro K' hc z hz
        have h1 : V3 u q₁ q₂ z ∉ (boardEdges n).image (up3 u q₁ q₂) :=
          nimg (fun x _ => up3_ne_V3 u q₁ q₂ x z)
        rcases hAtri (V3 u q₁ q₂ z) hz h1 with h2 | h2
        · exact absurd h2.symm (U3_ne_V3 u q₁ q₂ b₀ z)
        · rcases hshape_e2 with ⟨c, hce⟩ | ⟨c, hce⟩ | ⟨c, hce⟩ | ⟨w₀, hw₀m, hw₀⟩
          · exact absurd (h2.trans hce).symm (U3_ne_V3 u q₁ q₂ c z)
          · exact Or.inl (hc z h2.symm)
          · exact absurd (h2.trans hce) (V3_ne_W3 u q₁ q₂ z c)
          · rw [h2.trans hw₀] at h1
            exact absurd (Finset.mem_image.mpr ⟨w₀, hw₀m, rfl⟩) h1
      have hK3gen : ∀ (K' : Finset (Fin n)), (∀ z : Fin n, e2 = W3 u q₁ q₂ z → z ∈ K') →
          ∀ z : Fin n, W3 u q₁ q₂ z ∈ A → z ∈ K' := by
        intro K' hc z hz
        have h1 : W3 u q₁ q₂ z ∉ (boardEdges n).image (up3 u q₁ q₂) :=
          nimg (fun x _ => up3_ne_W3 u q₁ q₂ x z)
        rcases hAtri (W3 u q₁ q₂ z) hz h1 with h2 | h2
        · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h4⟩
          · exact absurd h3 (v2_ne_u u q₁ q₂)
          · exact absurd h4 (emb3_ne_u u q₁ q₂ z)
        · exact hc z h2.symm
      rcases cover3 u q₁ q₂ e he1 with ⟨w, hw, hwE⟩ | huv1 | huv2 | hv1v2 | hU3 | hV3 | hW3
      · -- Alice's edge is lifted from the sub-board: mirror it in the virtual game
        have hwfree : w ∈ boardEdges n \ (b ∪ a) := by
          refine Finset.mem_sdiff.mpr ⟨hw, fun hc => he2 ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · rw [← hwE]; exact Finset.mem_union.mpr (Or.inr ((hb w hw).mp h1))
          · rw [← hwE]; exact Finset.mem_union.mpr (Or.inl ((ha w hw).mp h1))
        have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr ⟨w, hwfree⟩
        obtain ⟨j, rfl⟩ : ∃ j, F = j + 1 := ⟨F - 1, by omega⟩
        have hvne : boardEdges n \ (b ∪ a) ≠ ∅ := by
          intro h0
          rw [h0] at hwfree
          exact Finset.notMem_empty w hwfree
        rw [firstwins_succ] at hvirt
        rw [Bool.not_true] at hvirt
        rw [if_neg hvne, if_neg Bool.false_ne_true] at hvirt
        have h1le : 1 ≤ (boardEdges n \ (b ∪ a)).card := Finset.card_pos.mpr ⟨w, hwfree⟩
        have hvirt' : FirstWins n 1 1 (winA n) j true b (a ∪ {w}) :=
          hvirt {w} (Finset.singleton_subset_iff.mpr hwfree)
            (by rw [Finset.card_singleton, Nat.min_eq_left h1le])
        have hF' : (boardEdges n \ (b ∪ (a ∪ {w}))).card = j := by
          have h2 : b ∪ (a ∪ {w}) = (b ∪ {w}) ∪ a := by
            rw [Finset.union_right_comm, Finset.union_assoc]
          rw [h2, free_left_card hwfree]; omega
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ∪ {w} ↔ up3 u q₁ q₂ x ∈ A ∪ {e} := by
          intro x hx
          rw [← hwE]
          exact mirror3_union u q₁ q₂ hw ha x hx
        have hAtri' : ∀ f ∈ A ∪ {e}, f ∉ (boardEdges n).image (up3 u q₁ q₂) →
            f = U3 u q₁ q₂ b₀ ∨ f = e2 := by
          intro f hf hfi
          rcases Finset.mem_union.mp hf with h1 | h1
          · exact hAtri f h1 hfi
          · rw [Finset.mem_singleton] at h1
            exact absurd (Finset.mem_image.mpr ⟨w, hw, hwE.trans h1.symm⟩) hfi
        have hv2τ' : s(u, v2 u q₁ q₂) ∈ B → false = true ∧ j = 0 := by
          intro h1
          exact absurd (hv2τ h1).2 (by omega)
        have hPD' : Disjoint (A ∪ {e}) B :=
          disjoint_grow_left hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))
        exact ih k (by omega) false hr1 ha' hb hF' hPD' hxyB hAtri' hBtri hv2τ'
          hshape_e2 hvirt' hS3
      · exact he2 (by rw [huv1]; exact Finset.mem_union.mpr (Or.inr hxyB))
      · -- e is the u-v2 edge: relabel the triple to (v1, q1.predAbove u, q2), where e is the
        -- v1'-v2' edge; give up the still-free v1-star edges and answer with s(v1, v2)
        have hU3' : ∀ z : Fin n, U3 (v1 u q₁) (q₁.predAbove u) q₂ z =
            s(v1 u q₁, emb3 u q₁ q₂ z) := fun z => by
          simp only [U3, emb3_swap12_apply u q₁ q₂ z]
        have hV3' : ∀ z : Fin n, V3 (v1 u q₁) (q₁.predAbove u) q₂ z = U3 u q₁ q₂ z :=
          fun z => by simp only [V3, v1_swap12 u q₁, emb3_swap12_apply u q₁ q₂ z, U3]
        have hW3' : ∀ z : Fin n, W3 (v1 u q₁) (q₁.predAbove u) q₂ z = W3 u q₁ q₂ z :=
          fun z => by simp only [W3, v2_swap12 u q₁ q₂, emb3_swap12_apply u q₁ q₂ z]
        -- the give-up set of still-free v1-star edges, claimed by the real Alice
        set E' : Finset (Sym2 (Fin (n+3))) :=
          (Finset.univ.image (U3 (v1 u q₁) (q₁.predAbove u) q₂)).filter
            (fun f => f ∉ A ∪ {e} ∧ f ∉ B) with hE'def
        have hE'board : ∀ z : Fin n, s(v1 u q₁, emb3 u q₁ q₂ z) ∈ boardEdges (n+3) :=
          fun z => boardEdges_mk (emb3_ne_v1 u q₁ q₂ z).symm
        have hE'free : ∀ f ∈ E', f ∈ boardEdges (n+3) \ ((A ∪ {e}) ∪ B) := by
          intro f hf
          rw [hE'def] at hf
          obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hf
          obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
          subst hz
          rw [hU3' z] at h1 h2 ⊢
          refine Finset.mem_sdiff.mpr ⟨hE'board z, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with hc | hc
          · exact h1 hc
          · exact h2 hc
        have hE'nB : ∀ f ∈ E', f ∉ B := by
          intro f hf hc
          exact (Finset.mem_sdiff.mp (hE'free f hf)).2
            (Finset.mem_union.mpr (Or.inr hc))
        have hEmem : ∀ f ∈ E', ∃ z : Fin n, U3 (v1 u q₁) (q₁.predAbove u) q₂ z = f := by
          intro f hf
          rw [hE'def] at hf
          obtain ⟨hmem, -, -⟩ := Finset.mem_filter.mp hf
          obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hmem
          exact ⟨z, hz⟩
        have hU' : ∀ z : Fin n, U3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈ (A ∪ {e}) ∪ E' := by
          intro z
          by_cases h1 : U3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈ A ∪ {e}
          · exact Finset.mem_union.mpr (Or.inl h1)
          · refine Finset.mem_union.mpr (Or.inr ?_)
            rw [hE'def]
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩, h1, ?_⟩
            intro hc
            rw [hU3' z] at hc
            rcases hBtri _ hc (nimg fun x _ => up3_ne_v1 u q₁ q₂) with h2 | h2
            · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h4⟩
              · exact v1_ne_u u q₁ h3
              · exact emb3_ne_u u q₁ q₂ z h4
            · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨h3, -⟩
              · exact v1_ne_u u q₁ h3
              · exact v1_ne_v2 u q₁ q₂ h3
        have hyznA : s(v1 u q₁, v2 u q₁ q₂) ∉ A := by
          intro h1
          rcases hAtri _ h1 (nimg fun x _ => v1v2_ne_up3 u q₁ q₂ x) with h2 | h2
          · exact v1v2_ne_U3 u q₁ q₂ b₀ h2
          · rcases hshape_e2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩
            · exact v1v2_ne_U3 u q₁ q₂ c (h2.trans hc)
            · exact v1v2_ne_V3 u q₁ q₂ c (h2.trans hc)
            · rcases Sym2.eq_iff.mp (h2.trans hc) with ⟨h3, -⟩ | ⟨h3, -⟩
              · exact v1_ne_v2 u q₁ q₂ h3
              · exact emb3_ne_v1 u q₁ q₂ c h3.symm
            · exact v1v2_ne_up3 u q₁ q₂ w₀ (h2.trans hw₀).symm
        have hyzne : s(v1 u q₁, v2 u q₁ q₂) ≠ e := by
          intro h1
          rw [huv2] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨h3, -⟩ | ⟨h3, h4⟩
          · exact v1_ne_u u q₁ h3
          · exact v2_ne_u u q₁ q₂ h4
        have hyznE' : s(v1 u q₁, v2 u q₁ q₂) ∉ E' := by
          intro h1
          obtain ⟨z, hz⟩ := hEmem _ h1
          rw [hU3' z] at hz
          rcases Sym2.eq_iff.mp hz with ⟨-, h4⟩ | ⟨h3, -⟩
          · exact emb3_ne_v2 u q₁ q₂ z h4
          · exact v1_ne_v2 u q₁ q₂ h3
        have hyznB : s(v1 u q₁, v2 u q₁ q₂) ∉ B := by
          intro h1
          rcases hBtri _ h1 (nimg fun x _ => v1v2_ne_up3 u q₁ q₂ x) with h2 | h2
          · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h4⟩
            · exact v1_ne_u u q₁ h3
            · exact v2_ne_u u q₁ q₂ h4
          · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
            · exact v1_ne_u u q₁ h3
            · exact v2_ne_u u q₁ q₂ h4
        have hyzfree : s(v1 u q₁, v2 u q₁ q₂) ∈
            boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ B) := by
          refine Finset.mem_sdiff.mpr ⟨boardEdges_mk (v1_ne_v2 u q₁ q₂), fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with hc | hc
          · rcases Finset.mem_union.mp hc with hc | hc
            · rcases Finset.mem_union.mp hc with h1 | h1
              · exact hyznA h1
              · exact hyzne (Finset.mem_singleton.mp h1)
            · exact hyznE' hc
          · exact hyznB hc
        -- the real game with the give-up set claimed, before Bob's reply
        have hS3g : FirstWins (n+3) 1 1 (winA (n+3)) k false ((A ∪ {e}) ∪ E') B :=
          grow_red_finset (winA (n+3)) winA_mono₁ winA_mono₂ E' k false (A ∪ {e}) B hE'free hS3
        have hsub : boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ B) ⊆
            boardEdges (n+3) \ ((A ∪ {e}) ∪ B) := by
          intro f hf
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hf
          refine Finset.mem_sdiff.mpr ⟨h1, fun hc => h2 ?_⟩
          rcases Finset.mem_union.mp hc with hc | hc
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hc)))
          · exact Finset.mem_union.mpr (Or.inr hc)
        have hmle : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ B)).card ≤ k := by
          refine le_trans (Finset.card_le_card hsub) ?_
          rw [← hr1]
        have hne'' : boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ B) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨s(v1 u q₁, v2 u q₁ q₂), hyzfree⟩
        have hc1 : 1 ≤ (boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ B)).card :=
          Finset.card_pos.mpr ⟨s(v1 u q₁, v2 u q₁ q₂), hyzfree⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [firstwins_succ] at hS3g
        rw [if_neg hne'', if_neg Bool.false_ne_true] at hS3g
        have hchild := hS3g {s(v1 u q₁, v2 u q₁ q₂)} (Finset.singleton_subset_iff.mpr hyzfree)
          (by rw [Finset.card_singleton, Nat.min_eq_left hc1])
        have hle'' : (boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ (B ∪ {s(v1 u q₁, v2 u q₁ q₂)}))).card
            ≤ j := by
          rw [free_right_card hyzfree]
          omega
        have hreal'' : FirstWins (n+3) 1 1 (winA (n+3))
            (boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ (B ∪ {s(v1 u q₁, v2 u q₁ q₂)}))).card true
            ((A ∪ {e}) ∪ E') (B ∪ {s(v1 u q₁, v2 u q₁ q₂)}) :=
          fuel_down_to j true ((A ∪ {e}) ∪ E') (B ∪ {s(v1 u q₁, v2 u q₁ q₂)}) hle'' hchild
        -- the covering set for the relabelled triple
        have hK''ex : ∃ K'' : Finset (Fin n), K''.card ≤ 2 ∧ b₀ ∈ K'' ∧
            (∀ z : Fin n, U3 u q₁ q₂ z = e2 → z ∈ K'') ∧
            (∀ z : Fin n, W3 u q₁ q₂ z = e2 → z ∈ K'') := by
          rcases hshape_e2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩
          · refine ⟨insert b₀ {c}, ?_, Finset.mem_insert.mpr (Or.inl rfl),
              fun z h1 => ?_, fun z h1 => ?_⟩
            · have h2 := Finset.card_insert_le b₀ ({c} : Finset (Fin n))
              rw [Finset.card_singleton] at h2
              omega
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                (U3_inj u q₁ q₂ (h1.trans hc))))
            · exact absurd (h1.trans hc).symm (U3_ne_W3 u q₁ q₂ c z)
          · exact ⟨{b₀}, by simp, Finset.mem_singleton.mpr rfl,
              fun z h1 => absurd (h1.trans hc) (U3_ne_V3 u q₁ q₂ z c),
              fun z h1 => absurd (h1.trans hc).symm (V3_ne_W3 u q₁ q₂ c z)⟩
          · refine ⟨insert b₀ {c}, ?_, Finset.mem_insert.mpr (Or.inl rfl),
              fun z h1 => ?_, fun z h1 => ?_⟩
            · have h2 := Finset.card_insert_le b₀ ({c} : Finset (Fin n))
              rw [Finset.card_singleton] at h2
              omega
            · exact absurd (h1.trans hc) (U3_ne_W3 u q₁ q₂ z c)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                (W3_inj u q₁ q₂ (h1.trans hc))))
          · exact ⟨{b₀}, by simp, Finset.mem_singleton.mpr rfl, fun z h1 => by
              have hoff : U3 u q₁ q₂ z ∉ (boardEdges n).image (up3 u q₁ q₂) :=
                nimg fun x _ => up3_ne_u u q₁ q₂
              exact absurd (by rw [h1.trans hw₀]; exact Finset.mem_image.mpr ⟨w₀, hw₀m, rfl⟩)
                hoff,
            fun z h1 => absurd (h1.trans hw₀).symm (up3_ne_W3 u q₁ q₂ w₀ z)⟩
        obtain ⟨K'', hK''c, hK''b₀, hK''e2, hK''W⟩ := hK''ex
        have hW3'nK'' : ∀ z : Fin n,
            W3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈ (A ∪ {e}) ∪ E' → z ∈ K'' := by
          intro z hW
          rw [hW3' z] at hW
          rcases Finset.mem_union.mp hW with hW1 | hW2
          · rcases Finset.mem_union.mp hW1 with hW11 | hW12
            · have hoff : W3 u q₁ q₂ z ∉ (boardEdges n).image (up3 u q₁ q₂) :=
                nimg fun x _ => up3_ne_W3 u q₁ q₂ x z
              rcases hAtri _ hW11 hoff with h2 | h2
              · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h4⟩
                · exact absurd h3 (v2_ne_u u q₁ q₂)
                · exact absurd h4 (emb3_ne_u u q₁ q₂ z)
              · rcases hshape_e2 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩
                · exact absurd (h2.trans hc).symm (U3_ne_W3 u q₁ q₂ c z)
                · exact absurd (h2.trans hc).symm (V3_ne_W3 u q₁ q₂ c z)
                · exact hK''W z h2
                · exact absurd (h2.trans hw₀).symm (up3_ne_W3 u q₁ q₂ w₀ z)
            · rw [Finset.mem_singleton] at hW12
              rw [huv2] at hW12
              rcases Sym2.eq_iff.mp hW12 with ⟨h3, -⟩ | ⟨-, h4⟩
              · exact absurd h3 (v2_ne_u u q₁ q₂)
              · exact absurd h4 (emb3_ne_u u q₁ q₂ z)
          · obtain ⟨z', hz⟩ := hEmem _ hW2
            rw [hU3' z'] at hz
            rcases Sym2.eq_iff.mp hz with ⟨h3, -⟩ | ⟨h3, -⟩
            · exact absurd h3 (v1_ne_v2 u q₁ q₂)
            · exact absurd h3.symm (emb3_ne_v1 u q₁ q₂ z)
        have hPV'' : ∀ z : Fin n, V3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈ (A ∪ {e}) ∪ E' →
            z ∈ K'' ∨ W3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈
              B ∪ {s(v1 u q₁, v2 u q₁ q₂)} := by
          intro z hV
          rw [hV3' z] at hV
          rcases Finset.mem_union.mp hV with hV1 | hV2
          · rcases Finset.mem_union.mp hV1 with hV11 | hV12
            · have hoff : U3 u q₁ q₂ z ∉ (boardEdges n).image (up3 u q₁ q₂) :=
                nimg fun x _ => up3_ne_u u q₁ q₂
              rcases hAtri _ hV11 hoff with h2 | h2
              · exact Or.inl (by rw [U3_inj u q₁ q₂ h2]; exact hK''b₀)
              · exact Or.inl (hK''e2 z h2)
            · rw [Finset.mem_singleton] at hV12
              rw [huv2] at hV12
              rcases Sym2.eq_iff.mp hV12 with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact absurd h4 (emb3_ne_v2 u q₁ q₂ z)
              · exact absurd h4 (emb3_ne_u u q₁ q₂ z)
          · obtain ⟨z', hz⟩ := hEmem _ hV2
            rw [hU3' z'] at hz
            rcases Sym2.eq_iff.mp hz with ⟨h3, -⟩ | ⟨h3, -⟩
            · exact absurd h3 (v1_ne_u u q₁)
            · exact absurd h3.symm (emb3_ne_v1 u q₁ q₂ z)
        have hSAF1'' : ∀ z : Fin n, 0 < F →
            W3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈
              B ∪ {s(v1 u q₁, v2 u q₁ q₂)} →
            V3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈ (A ∪ {e}) ∪ E' := by
          intro z _ hW
          rw [hW3' z] at hW
          rcases Finset.mem_union.mp hW with h1 | h1
          · rcases hBtri _ h1 (nimg fun x _ => up3_ne_W3 u q₁ q₂ x z) with h2 | h2
            · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨h3, -⟩
              · exact absurd h3 (v2_ne_u u q₁ q₂)
              · exact absurd h3.symm (v1_ne_v2 u q₁ q₂)
            · rcases Sym2.eq_iff.mp h2 with ⟨h3, -⟩ | ⟨-, h4⟩
              · exact absurd h3 (v2_ne_u u q₁ q₂)
              · exact absurd h4 (emb3_ne_u u q₁ q₂ z)
          · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h1) with ⟨h3, -⟩ | ⟨-, h4⟩
            · exact absurd h3.symm (v1_ne_v2 u q₁ q₂)
            · exact absurd h4 (emb3_ne_v1 u q₁ q₂ z)
        have hSAF2'' : ∀ z : Fin n, 0 < F →
            V3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈
              B ∪ {s(v1 u q₁, v2 u q₁ q₂)} →
            W3 (v1 u q₁) (q₁.predAbove u) q₂ z ∈ (A ∪ {e}) ∪ E' := by
          intro z _ hV
          rw [hV3' z] at hV
          rcases Finset.mem_union.mp hV with h1 | h1
          · rcases hBtri _ h1 (nimg fun x _ => up3_ne_u u q₁ q₂) with h2 | h2
            · rcases Sym2.eq_iff.mp h2 with ⟨-, h4⟩ | ⟨-, h4⟩
              · exact absurd h4 (emb3_ne_v1 u q₁ q₂ z)
              · exact absurd h4 (emb3_ne_u u q₁ q₂ z)
            · rcases Sym2.eq_iff.mp h2 with ⟨-, h4⟩ | ⟨h3, -⟩
              · exact absurd h4 (emb3_ne_v2 u q₁ q₂ z)
              · exact absurd h3.symm (v2_ne_u u q₁ q₂)
          · rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h1) with ⟨h3, -⟩ | ⟨h3, -⟩
            · exact absurd h3.symm (v1_ne_u u q₁)
            · exact absurd h3.symm (v2_ne_u u q₁ q₂)
        have hPD'' : Disjoint ((A ∪ {e}) ∪ E') (B ∪ {s(v1 u q₁, v2 u q₁ q₂)}) := by
          refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
          · exact Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr
                ⟨hPD, Finset.disjoint_singleton_left.mpr
                  (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))⟩,
                Finset.disjoint_left.mpr hE'nB⟩
          · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact Finset.disjoint_singleton_right.mpr (by
                intro hc
                rcases Finset.mem_union.mp hc with h1 | h1
                · exact hyznA h1
                · exact hyzne (Finset.mem_singleton.mp h1))
            · exact Finset.disjoint_singleton_right.mpr hyznE'
        have hmirrorA : ∀ x ∈ boardEdges n, x ∈ a ↔ up3 u q₁ q₂ x ∈ (A ∪ {e}) ∪ E' := by
          intro x hx
          rw [ha x hx]
          constructor
          · intro h1
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h1)))
          · intro h1
            rcases Finset.mem_union.mp h1 with h2 | h2
            · rcases Finset.mem_union.mp h2 with h3 | h3
              · exact h3
              · rw [huv2, Finset.mem_singleton] at h3
                exact absurd h3 (up3_ne_u u q₁ q₂)
            · obtain ⟨z, hz⟩ := hEmem _ h2
              rw [hU3' z] at hz
              exact absurd hz.symm (up3_ne_v1 u q₁ q₂)
        have hmirrorB : ∀ x ∈ boardEdges n,
            x ∈ b ↔ up3 u q₁ q₂ x ∈ B ∪ {s(v1 u q₁, v2 u q₁ q₂)} := by
          intro x hx
          rw [hb x hx]
          constructor
          · intro h1
            exact Finset.mem_union.mpr (Or.inl h1)
          · intro h1
            rcases Finset.mem_union.mp h1 with h2 | h2
            · exact h2
            · rw [Finset.mem_singleton] at h2
              exact absurd h2 (v1v2_ne_up3 u q₁ q₂ x)
        have hUB'' : s(v1 u q₁, v1 (v1 u q₁) (q₁.predAbove u)) ∈
              B ∪ {s(v1 u q₁, v2 u q₁ q₂)} ∧
            s(v1 u q₁, v2 (v1 u q₁) (q₁.predAbove u) q₂) ∈
              B ∪ {s(v1 u q₁, v2 u q₁ q₂)} := by
          constructor
          · rw [v1_swap12 u q₁]
            exact Finset.mem_union.mpr (Or.inl (by rw [Sym2.eq_swap]; exact hxyB))
          · rw [v2_swap12 u q₁ q₂]
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        exact mt3b_aux (v1 u q₁) (q₁.predAbove u) q₂ hn10
          (boardEdges (n+3) \ (((A ∪ {e}) ∪ E') ∪ (B ∪ {s(v1 u q₁, v2 u q₁ q₂)}))).card
          true rfl
          (fun x hx => by rw [← up3_swap12 u q₁ q₂]; exact hmirrorA x hx)
          (fun x hx => by rw [← up3_swap12 u q₁ q₂]; exact hmirrorB x hx)
          hF hU' hUB''
          hK''c (fun z _ hW => hW3'nK'' z hW)
          (fun z hW => Or.inl (hW3'nK'' z hW)) hPV'' hSAF1'' hSAF2'' hPD'' hvirt hreal''
      · -- e is the v1-v2 edge
        have hvac : ∀ z : Fin n, e = V3 u q₁ q₂ z ∨ e = W3 u q₁ q₂ z → False := by
          intro z h1
          rcases h1 with h1 | h1
          · exact absurd (hv1v2.symm.trans h1) (v1v2_ne_V3 u q₁ q₂ z)
          · exact absurd (hv1v2.symm.trans h1) (v1v2_ne_W3 u q₁ q₂ z)
        have heNI : ∀ x : Sym2 (Fin n), up3 u q₁ q₂ x ≠ e := fun x => by
          rw [hv1v2]; exact v1v2_ne_up3 u q₁ q₂ x
        have hev2' : e ≠ s(u, v2 u q₁ q₂) := by
          intro h1
          rw [hv1v2] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
          · exact v1_ne_u u q₁ h2
          · exact v1_ne_u u q₁ (h2.trans h3)
        obtain ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩ := hshape_e2
        · exact elseHand ∅ (by simp)
            (hK1gen ∅ fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_V3 u q₁ q₂ c z))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen ∅ fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand {c} (by simp)
            (hK1gen {c} fun z h1 =>
              Finset.mem_singleton.mpr (V3_inj u q₁ q₂ (h1.symm.trans hc)))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen {c} fun z h1 =>
              absurd (h1.symm.trans hc).symm (V3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand {c} (by simp)
            (hK1gen {c} fun z h1 => absurd (h1.symm.trans hc) (V3_ne_W3 u q₁ q₂ z c))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen {c} fun z h1 =>
              Finset.mem_singleton.mpr (W3_inj u q₁ q₂ (h1.symm.trans hc)))
            heNI hev2'
        · exact elseHand ∅ (by simp)
            (hK1gen ∅ fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_V3 u q₁ q₂ w₀ z))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen ∅ fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_W3 u q₁ q₂ w₀ z))
            heNI hev2'
      · -- e is a u-star edge
        obtain ⟨w, hwe⟩ := hU3
        have hvac : ∀ z : Fin n, e = V3 u q₁ q₂ z ∨ e = W3 u q₁ q₂ z → False := by
          intro z h1
          rcases h1 with h1 | h1
          · exact absurd (hwe.symm.trans h1) (U3_ne_V3 u q₁ q₂ w z)
          · exact absurd (hwe.symm.trans h1) (U3_ne_W3 u q₁ q₂ w z)
        have heNI : ∀ x : Sym2 (Fin n), up3 u q₁ q₂ x ≠ e := fun x => by
          rw [hwe]; exact up3_ne_u u q₁ q₂
        have hev2' : e ≠ s(u, v2 u q₁ q₂) := by
          intro h1
          rw [hwe] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · exact emb3_ne_v2 u q₁ q₂ w h3
          · exact emb3_ne_u u q₁ q₂ w h3
        obtain ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩ := hshape_e2
        · exact elseHand ∅ (by simp)
            (hK1gen ∅ fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_V3 u q₁ q₂ c z))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen ∅ fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand {c} (by simp)
            (hK1gen {c} fun z h1 =>
              Finset.mem_singleton.mpr (V3_inj u q₁ q₂ (h1.symm.trans hc)))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen {c} fun z h1 =>
              absurd (h1.symm.trans hc).symm (V3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand {c} (by simp)
            (hK1gen {c} fun z h1 => absurd (h1.symm.trans hc) (V3_ne_W3 u q₁ q₂ z c))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen {c} fun z h1 =>
              Finset.mem_singleton.mpr (W3_inj u q₁ q₂ (h1.symm.trans hc)))
            heNI hev2'
        · exact elseHand ∅ (by simp)
            (hK1gen ∅ fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_V3 u q₁ q₂ w₀ z))
            (fun z h1 => (hvac z h1).elim)
            (hK3gen ∅ fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_W3 u q₁ q₂ w₀ z))
            heNI hev2'
      · -- e is a v1-star edge
        obtain ⟨w, hwe⟩ := hV3
        have hK2W : ∀ z : Fin n, e = W3 u q₁ q₂ z → False := fun z h1 =>
          absurd (hwe.symm.trans h1) (V3_ne_W3 u q₁ q₂ w z)
        have heNI : ∀ x : Sym2 (Fin n), up3 u q₁ q₂ x ≠ e := fun x => by
          rw [hwe]; exact up3_ne_V3 u q₁ q₂ x w
        have hev2' : e ≠ s(u, v2 u q₁ q₂) := by
          intro h1
          rw [hwe] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
          · exact v1_ne_u u q₁ h2
          · exact v1_ne_v2 u q₁ q₂ h2
        obtain ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩ := hshape_e2
        · exact elseHand {w} (by simp)
            (hK1gen {w} fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_V3 u q₁ q₂ c z))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact Finset.mem_singleton.mpr
                  (V3_inj u q₁ q₂ (hwe.symm.trans h1)).symm
              · exact (hK2W z h1).elim)
            (hK3gen {w} fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand (insert w {c})
            (by have h2 := Finset.card_insert_le w ({c} : Finset (Fin n))
                rw [Finset.card_singleton] at h2; omega)
            (hK1gen (insert w {c}) fun z h1 =>
              Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (V3_inj u q₁ q₂ (h1.symm.trans hc))))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact Finset.mem_insert.mpr
                  (Or.inl (V3_inj u q₁ q₂ (hwe.symm.trans h1)).symm)
              · exact (hK2W z h1).elim)
            (hK3gen (insert w {c}) fun z h1 =>
              absurd (h1.symm.trans hc).symm (V3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand (insert w {c})
            (by have h2 := Finset.card_insert_le w ({c} : Finset (Fin n))
                rw [Finset.card_singleton] at h2; omega)
            (hK1gen (insert w {c}) fun z h1 => absurd (h1.symm.trans hc) (V3_ne_W3 u q₁ q₂ z c))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact Finset.mem_insert.mpr
                  (Or.inl (V3_inj u q₁ q₂ (hwe.symm.trans h1)).symm)
              · exact (hK2W z h1).elim)
            (hK3gen (insert w {c}) fun z h1 =>
              Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (W3_inj u q₁ q₂ (h1.symm.trans hc))))
            heNI hev2'
        · exact elseHand {w} (by simp)
            (hK1gen {w} fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_V3 u q₁ q₂ w₀ z))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact Finset.mem_singleton.mpr
                  (V3_inj u q₁ q₂ (hwe.symm.trans h1)).symm
              · exact (hK2W z h1).elim)
            (hK3gen {w} fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_W3 u q₁ q₂ w₀ z))
            heNI hev2'
      · -- e is a v2-star edge
        obtain ⟨w, hwe⟩ := hW3
        have hK2V : ∀ z : Fin n, e = V3 u q₁ q₂ z → False := fun z h1 =>
          absurd (hwe.symm.trans h1).symm (V3_ne_W3 u q₁ q₂ z w)
        have heNI : ∀ x : Sym2 (Fin n), up3 u q₁ q₂ x ≠ e := fun x => by
          rw [hwe]; exact up3_ne_W3 u q₁ q₂ x w
        have hev2' : e ≠ s(u, v2 u q₁ q₂) := by
          intro h1
          rw [hwe] at h1
          rcases Sym2.eq_iff.mp h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
          · exact v2_ne_u u q₁ q₂ h2
          · exact emb3_ne_u u q₁ q₂ w h3
        obtain ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨w₀, hw₀m, hw₀⟩ := hshape_e2
        · exact elseHand {w} (by simp)
            (hK1gen {w} fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_V3 u q₁ q₂ c z))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact (hK2V z h1).elim
              · exact Finset.mem_singleton.mpr
                  (W3_inj u q₁ q₂ (hwe.symm.trans h1)).symm)
            (hK3gen {w} fun z h1 => absurd (h1.symm.trans hc).symm (U3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand (insert w {c})
            (by have h2 := Finset.card_insert_le w ({c} : Finset (Fin n))
                rw [Finset.card_singleton] at h2; omega)
            (hK1gen (insert w {c}) fun z h1 =>
              Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (V3_inj u q₁ q₂ (h1.symm.trans hc))))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact (hK2V z h1).elim
              · exact Finset.mem_insert.mpr
                  (Or.inl (W3_inj u q₁ q₂ (hwe.symm.trans h1)).symm))
            (hK3gen (insert w {c}) fun z h1 =>
              absurd (h1.symm.trans hc).symm (V3_ne_W3 u q₁ q₂ c z))
            heNI hev2'
        · exact elseHand (insert w {c})
            (by have h2 := Finset.card_insert_le w ({c} : Finset (Fin n))
                rw [Finset.card_singleton] at h2; omega)
            (hK1gen (insert w {c}) fun z h1 => absurd (h1.symm.trans hc) (V3_ne_W3 u q₁ q₂ z c))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact (hK2V z h1).elim
              · exact Finset.mem_insert.mpr
                  (Or.inl (W3_inj u q₁ q₂ (hwe.symm.trans h1)).symm))
            (hK3gen (insert w {c}) fun z h1 =>
              Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (W3_inj u q₁ q₂ (h1.symm.trans hc))))
            heNI hev2'
        · exact elseHand {w} (by simp)
            (hK1gen {w} fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_V3 u q₁ q₂ w₀ z))
            (fun z h1 => by
              rcases h1 with h1 | h1
              · exact (hK2V z h1).elim
              · exact Finset.mem_singleton.mpr
                  (W3_inj u q₁ q₂ (hwe.symm.trans h1)).symm)
            (hK3gen {w} fun z h1 => absurd (h1.symm.trans hw₀).symm (up3_ne_W3 u q₁ q₂ w₀ z))
            heNI hev2'

/- ## The opening: reducing `AliceWinsClique (n+3)` to the `mt3a_aux` entry -/

/-- A vertex set with fewer members than the board misses some vertex. -/
theorem exists_vertex_notMem {m : ℕ} {S : Finset (Fin m)} (hm : S.card < m) :
    ∃ z : Fin m, z ∉ S := by
  have h2 : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h2
  exact ⟨z, (Finset.mem_sdiff.mp hz).2⟩

/-- A board with at least five vertices has a vertex outside any four given ones. -/
theorem exists_vertex_ne_four {m : ℕ} (hm : 5 ≤ m) (a b c d : Fin m) :
    ∃ z : Fin m, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
  have h4 : ({a, b, c, d} : Finset (Fin m)).card ≤ 4 := by
    have h5 := Finset.card_insert_le a ({b, c, d} : Finset (Fin m))
    have h6 := Finset.card_insert_le b ({c, d} : Finset (Fin m))
    have h7 := Finset.card_insert_le c ({d} : Finset (Fin m))
    simp only [Finset.card_singleton] at h5 h6 h7
    omega
  obtain ⟨z, hz⟩ := exists_vertex_notMem (m := m) (S := {a, b, c, d}) (by omega)
  refine ⟨z, fun h1 => hz ?_, fun h1 => hz ?_, fun h1 => hz ?_, fun h1 => hz ?_⟩
  · rw [h1]; exact Finset.mem_insert_self a _
  · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self c {d}))
  · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))

/-- The shape-independent half of the `mt3a_aux` entry for the opening: disjointness, the
vacuous `B`-mirror, Bob's claimed edge `s(x, y) = s(u, v1)`, Bob's triple-edge cap, and the
vacuity of `s(x, v2) ∈ B`. -/
theorem open_core {n : ℕ} {x w y z : Fin (n+3)} {q₁ : Fin (n+2)} {q₂ : Fin (n+1)}
    {e2 : Sym2 (Fin (n+3))} (hyx : y ≠ x) (hyw : y ≠ w) (hzx : z ≠ x) (hzy : z ≠ y)
    (hq₁ : x.succAbove q₁ = y) (hv2z : v2 x q₁ q₂ = z)
    (he2free : e2 ∉ ({s(x, w)} ∪ {s(x, y)} : Finset (Sym2 (Fin (n+3))))) :
    Disjoint ({s(x, w)} ∪ {e2}) ({s(x, y)} : Finset (Sym2 (Fin (n+3)))) ∧
    (∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
      up3 x q₁ q₂ t ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+3))))) ∧
    s(x, v1 x q₁) ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+3)))) ∧
    (∀ f ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+3)))), f ∉ (boardEdges n).image (up3 x q₁ q₂) →
      f = s(x, v1 x q₁) ∨ f = s(x, v2 x q₁ q₂)) ∧
    s(x, v2 x q₁ q₂) ∉ ({s(x, y)} : Finset (Sym2 (Fin (n+3)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_singleton_right,
      Finset.disjoint_singleton_right]
    constructor
    · intro hc
      rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp hc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hyw h2
      · exact hyx h2
    · intro hc
      apply he2free
      rw [Finset.mem_singleton] at hc
      rw [← hc]
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · intro t _
    refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
    exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp hc))
  · rw [Finset.mem_singleton]
    simp only [v1, hq₁]
  · intro f hf1 _
    rw [Finset.mem_singleton] at hf1
    refine Or.inl ?_
    rw [hf1]
    simp only [v1, hq₁]
  · intro hc
    rw [Finset.mem_singleton, hv2z] at hc
    rcases Sym2.eq_iff.mp hc with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hzy h2
    · exact hzx h2

/-- Bob's counter-opening.  Alice's first move is `s(x, w)`; Bob claims `s(x, y)` at the same
endpoint with `y` fresh; Alice's second move `e2` is then classified by which of `x`, `y`, `w`
it touches, and in every case the position enters `mt3a_aux` with `u = x`, `v1 = y`. -/
theorem not_alice_add_three {n : ℕ} (hn : 25 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n+3) := by
  intro hNW
  rw [alicewins_unfold] at h hNW
  have hbpos : 0 < (boardEdges (n+3)).card :=
    Finset.card_pos.mpr (boardEdges_nonempty (by omega))
  obtain ⟨j₁, hj₁⟩ : ∃ j, (boardEdges (n+3)).card = j + 1 :=
    ⟨(boardEdges (n+3)).card - 1, by omega⟩
  rw [hj₁, firstwins_succ, Finset.union_empty, Finset.sdiff_empty,
    if_neg (Finset.nonempty_iff_ne_empty.mp (boardEdges_nonempty (by omega))),
    if_pos rfl] at hNW
  obtain ⟨S₁, hS11, hS12, hS13⟩ := hNW
  have hcard1 : S₁.card = 1 := move_card hbpos hS12
  obtain ⟨e1, rfl⟩ := Finset.card_eq_one.mp hcard1
  have he1b : e1 ∈ boardEdges (n+3) := hS11 (Finset.mem_singleton.mpr rfl)
  obtain ⟨x, w, hxw, he1eq⟩ := mem_boardEdges_iff.mp he1b
  subst he1eq
  rw [Finset.empty_union] at hS13
  -- Bob's first move: an edge at `x` whose second endpoint avoids both of Alice's.
  obtain ⟨y, hyx, hyw, _, _⟩ := exists_vertex_ne_four (m := n+3) (by omega) x w w w
  have he1in : s(x, w) ∈ boardEdges (n+3) := mem_boardEdges_iff.mpr ⟨x, w, hxw, rfl⟩
  have hxy : s(x, y) ∈ boardEdges (n+3) := mem_boardEdges_iff.mpr ⟨x, y, Ne.symm hyx, rfl⟩
  have hxyne : s(x, y) ≠ s(x, w) := by
    intro h1
    rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hyw h2
    · exact hyx h2
  have hxyfree : s(x, y) ∈ boardEdges (n+3) \ ({s(x, w)} ∪ ∅ : Finset (Sym2 (Fin (n+3)))) :=
    Finset.mem_sdiff.mpr ⟨hxy, by
      intro hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact hxyne (Finset.mem_singleton.mp h1)
      · exact absurd h1 (Finset.notMem_empty _)⟩
  have hne1 : boardEdges (n+3) \ ({s(x, w)} ∪ ∅) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨s(x, y), hxyfree⟩
  have hpos1 : 0 < (boardEdges (n+3) \ ({s(x, w)} ∪ ∅)).card :=
    Finset.card_pos.mpr ⟨s(x, y), hxyfree⟩
  -- Alice's second move is arbitrary; she must avoid the two claimed edges.
  have hwy : s(w, y) ∈ boardEdges (n+3) :=
    mem_boardEdges_iff.mpr ⟨w, y, Ne.symm hyw, rfl⟩
  have hwne1 : s(w, y) ≠ s(x, w) := by
    intro h1
    rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h2⟩
    · exact Ne.symm hxw h2
    · exact hyx h2
  have hwne2 : s(w, y) ≠ s(x, y) := by
    intro h1
    rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨h2, _⟩
    · exact Ne.symm hxw h2
    · exact hyw h2.symm
  -- Three distinct edges, so the fuel stays positive through two unrollings.
  have hN3 : 3 ≤ (boardEdges (n+3)).card := by
    have hsub : ({s(x, w), s(x, y), s(w, y)} : Finset (Sym2 (Fin (n+3)))) ⊆
        boardEdges (n+3) := by
      intro f hf
      rcases Finset.mem_insert.mp hf with h1 | h1
      · rw [h1]; exact he1in
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · rw [h2]; exact hxy
        · rw [Finset.mem_singleton.mp h2]; exact hwy
    have hc3 : ({s(x, w), s(x, y), s(w, y)} : Finset (Sym2 (Fin (n+3)))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
        intro h1
        rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact hxyne h2.symm
        · exact hwne1 (Finset.mem_singleton.mp h2).symm),
        Finset.card_insert_of_notMem (by
          intro h1
          exact hwne2 (Finset.mem_singleton.mp h1).symm),
        Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hc3] at hle
    exact hle
  obtain ⟨j₂, rfl⟩ : ∃ j, j₁ = j + 1 := ⟨j₁ - 1, by omega⟩
  rw [firstwins_succ] at hS13
  rw [if_neg hne1, if_neg Bool.false_ne_true] at hS13
  have hS3T := hS13 {s(x, y)} (Finset.singleton_subset_iff.mpr hxyfree)
    (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)])
  rw [Finset.empty_union] at hS3T
  have hwfree : s(w, y) ∈ boardEdges (n+3) \ ({s(x, w)} ∪ {s(x, y)}) :=
    Finset.mem_sdiff.mpr ⟨hwy, by
      intro hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact hwne1 (Finset.mem_singleton.mp h1)
      · exact hwne2 (Finset.mem_singleton.mp h1)⟩
  have hne2 : boardEdges (n+3) \ ({s(x, w)} ∪ {s(x, y)}) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨s(w, y), hwfree⟩
  have hpos2 : 0 < (boardEdges (n+3) \ ({s(x, w)} ∪ {s(x, y)})).card :=
    Finset.card_pos.mpr ⟨s(w, y), hwfree⟩
  obtain ⟨j₃, rfl⟩ : ∃ j, j₂ = j + 1 := ⟨j₂ - 1, by omega⟩
  rw [firstwins_succ] at hS3T
  rw [if_neg hne2, if_pos rfl] at hS3T
  obtain ⟨S₃, hS31, hS32, hS33⟩ := hS3T
  have hcard3 : S₃.card = 1 := move_card hpos2 hS32
  obtain ⟨e2, rfl⟩ := Finset.card_eq_one.mp hcard3
  obtain ⟨he2b, he2free⟩ := Finset.mem_sdiff.mp
    (hS31 (Finset.mem_singleton.mpr rfl))
  -- Fuel accounting: the three claimed edges reduce the free count to `j₃`.
  have f0 : (boardEdges (n+3) \ (∅ ∪ ∅ : Finset (Sym2 (Fin (n+3))))).card
      = (boardEdges (n+3)).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  have f1 : (boardEdges (n+3) \ ((∅ ∪ {s(x, w)}) ∪ ∅ : Finset (Sym2 (Fin (n+3))))).card
      = (boardEdges (n+3) \ (∅ ∪ ∅)).card - 1 :=
    free_left_card (Finset.mem_sdiff.mpr ⟨he1in, by
      intro hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact absurd h1 (Finset.notMem_empty _)
      · exact absurd h1 (Finset.notMem_empty _)⟩)
  have f2 : (boardEdges (n+3) \ ((∅ ∪ {s(x, w)}) ∪ (∅ ∪ {s(x, y)}))).card
      = (boardEdges (n+3) \ ((∅ ∪ {s(x, w)}) ∪ ∅)).card - 1 :=
    free_right_card (Finset.mem_sdiff.mpr ⟨hxy, by
      intro hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact hxyne (Finset.mem_singleton.mp h1)
      · exact absurd h1 (Finset.notMem_empty _)⟩)
  have f3 : (boardEdges (n+3) \ (((∅ ∪ {s(x, w)}) ∪ {e2}) ∪ (∅ ∪ {s(x, y)}))).card
      = (boardEdges (n+3) \ ((∅ ∪ {s(x, w)}) ∪ (∅ ∪ {s(x, y)}))).card - 1 :=
    free_left_card (Finset.mem_sdiff.mpr ⟨he2b, by
      intro hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · rw [Finset.empty_union] at h1
        exact he2free (Finset.mem_union_left _ h1)
      · rw [Finset.empty_union] at h1
        exact he2free (Finset.mem_union_right _ h1)⟩)
  have hset : (((∅ ∪ {s(x, w)}) ∪ {e2}) ∪ (∅ ∪ {s(x, y)}) : Finset (Sym2 (Fin (n+3))))
      = ({s(x, w)} ∪ {e2}) ∪ {s(x, y)} := by simp
  have hfree : (boardEdges (n+3) \ (({s(x, w)} ∪ {e2}) ∪ {s(x, y)})).card = j₃ := by
    rw [← hset, f3, f2, f1, f0]
    omega
  have hF : (boardEdges n \ (∅ ∪ ∅)).card = (boardEdges n).card := by
    rw [Finset.union_empty, Finset.sdiff_empty]
  -- Classification of Alice's second move by its endpoints.
  obtain ⟨p₀, q₀, hpq₀, he2eq⟩ := mem_boardEdges_iff.mp he2b
  by_cases hpx : p₀ = x
  · rw [hpx] at he2eq hpq₀
    -- The `X` case: `e2 = s(x, q₀)` is a second edge at `u = x`.
    have hq₀y : q₀ ≠ y := by
      intro h1
      apply he2free
      rw [he2eq, h1]
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
    have hq₀w : q₀ ≠ w := by
      intro h1
      apply he2free
      rw [he2eq, h1]
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
    obtain ⟨z, hxz, hyz, hwz, hq₀z⟩ :=
      exists_vertex_ne_four (m := n+3) (by omega) x y w q₀
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
      Fin.exists_succAbove_eq_iff.mpr hyx
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = z :=
      Fin.exists_succAbove_eq_iff.mpr hxz
    have hppq₁ : pp ≠ q₁ := by
      intro h1
      rw [h1] at hpp
      exact hyz (hq₁.symm.trans hpp).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
      Fin.exists_succAbove_eq_iff.mpr hppq₁
    have hv2z : v2 x q₁ q₂ = z := by simp only [v2, hq₂, hpp]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
      refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hyw
      · rw [hv2z]; exact Ne.symm hwz
    obtain ⟨c, hc0⟩ : ∃ c, emb3 x q₁ q₂ c = q₀ := by
      refine emb3_range x q₁ q₂ (Ne.symm hpq₀) ?_ ?_
      · simp only [v1, hq₁]; exact hq₀y
      · rw [hv2z]; exact Ne.symm hq₀z
    have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
    have hU3c : U3 x q₁ q₂ c = s(x, q₀) := by simp only [U3]; rw [hc0]
    obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ := open_core hyx hyw hxz hyz hq₁ hv2z he2free
    have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
      intro t _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
      · rw [Finset.mem_singleton, he2eq] at h1
        exact False.elim (up3_ne_u x q₁ q₂ h1)
    have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
        f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
      intro f hf1 _
      rcases Finset.mem_union.mp hf1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        subst h1
        exact Or.inl hU3b.symm
      · rw [Finset.mem_singleton] at h1
        exact Or.inr h1
    exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
      (fun hc => absurd hc hv2vac) (Or.inl ⟨c, by rw [he2eq, hU3c]⟩) h hS33
  by_cases hpy : p₀ = y
  · rw [hpy] at he2eq hpq₀
    -- The `Y` case: `e2 = s(y, q₀)` is an edge at `v1 = y`.
    have hq₀x : q₀ ≠ x := by
      intro h1
      apply he2free
      rw [he2eq, h1]
      exact Finset.mem_union_right _
        (Finset.mem_singleton.mpr (Sym2.eq_swap (a := y) (b := x)))
    obtain ⟨z, hxz, hyz, hwz, hq₀z⟩ :=
      exists_vertex_ne_four (m := n+3) (by omega) x y w q₀
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
      Fin.exists_succAbove_eq_iff.mpr hyx
    have hv1y : v1 x q₁ = y := hq₁
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = z :=
      Fin.exists_succAbove_eq_iff.mpr hxz
    have hppq₁ : pp ≠ q₁ := by
      intro h1
      rw [h1] at hpp
      exact hyz (hq₁.symm.trans hpp).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
      Fin.exists_succAbove_eq_iff.mpr hppq₁
    have hv2z : v2 x q₁ q₂ = z := by simp only [v2, hq₂, hpp]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
      refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hyw
      · rw [hv2z]; exact Ne.symm hwz
    obtain ⟨c, hc0⟩ : ∃ c, emb3 x q₁ q₂ c = q₀ := by
      refine emb3_range x q₁ q₂ hq₀x ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hpq₀
      · rw [hv2z]; exact Ne.symm hq₀z
    have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
    have hV3c : V3 x q₁ q₂ c = s(y, q₀) := by simp only [V3, v1, hq₁]; rw [hc0]
    obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ := open_core hyx hyw hxz hyz hq₁ hv2z he2free
    have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
      intro t _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
      · rw [Finset.mem_singleton, he2eq] at h1
        rw [← hv1y] at h1
        exact False.elim (up3_ne_v1 x q₁ q₂ h1)
    have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
        f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
      intro f hf1 _
      rcases Finset.mem_union.mp hf1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        subst h1
        exact Or.inl hU3b.symm
      · rw [Finset.mem_singleton] at h1
        exact Or.inr h1
    exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
      (fun hc => absurd hc hv2vac) (Or.inr (Or.inl ⟨c, by rw [he2eq, hV3c]⟩)) h hS33
  by_cases hpw : p₀ = w
  · rw [hpw] at he2eq hpq₀
    -- The `Z1` case: `e2 = s(w, q₀)`.
    have hq₀x : q₀ ≠ x := by
      intro h1
      apply he2free
      rw [he2eq, h1]
      exact Finset.mem_union_left _
        (Finset.mem_singleton.mpr (Sym2.eq_swap (a := w) (b := x)))
    by_cases hq₀y : q₀ = y
    · -- `e2 = s(w, y)`: an edge at `v1 = y` whose other endpoint `w` is old for a fresh `v2`.
      rw [hq₀y] at he2eq
      have he2' : e2 = s(y, w) := by
        rw [he2eq]
        exact Sym2.eq_swap (a := w) (b := y)
      obtain ⟨z, hxz, hyz, hwz, _⟩ :=
        exists_vertex_ne_four (m := n+3) (by omega) x y w y
      obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
        Fin.exists_succAbove_eq_iff.mpr hyx
      have hv1y : v1 x q₁ = y := hq₁
      obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = z :=
        Fin.exists_succAbove_eq_iff.mpr hxz
      have hppq₁ : pp ≠ q₁ := by
        intro h1
        rw [h1] at hpp
        exact hyz (hq₁.symm.trans hpp).symm
      obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
        Fin.exists_succAbove_eq_iff.mpr hppq₁
      have hv2z : v2 x q₁ q₂ = z := by simp only [v2, hq₂, hpp]
      obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
        refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
        · simp only [v1, hq₁]; exact Ne.symm hyw
        · rw [hv2z]; exact Ne.symm hwz
      have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
      have hV3b : V3 x q₁ q₂ b₀ = s(y, w) := by simp only [V3, v1, hq₁]; rw [hb₀]
      obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ := open_core hyx hyw hxz hyz hq₁ hv2z he2free
      have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
        intro t _
        refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
        rcases Finset.mem_union.mp hc with h1 | h1
        · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
        · rw [Finset.mem_singleton, he2'] at h1
          rw [← hv1y] at h1
          exact False.elim (up3_ne_v1 x q₁ q₂ h1)
      have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
          f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
        intro f hf1 _
        rcases Finset.mem_union.mp hf1 with h1 | h1
        · rw [Finset.mem_singleton] at h1
          subst h1
          exact Or.inl hU3b.symm
        · rw [Finset.mem_singleton] at h1
          exact Or.inr h1
      exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
        (fun hc => absurd hc hv2vac) (Or.inr (Or.inl ⟨b₀, by rw [he2', hV3b]⟩)) h hS33
    · -- `e2 = s(q₀, w)`: a `W3` edge with `v2 = q₀`.
      have he2' : e2 = s(q₀, w) := by
        rw [he2eq]
        exact Sym2.eq_swap (a := w) (b := q₀)
      obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
        Fin.exists_succAbove_eq_iff.mpr hyx
      obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = q₀ :=
        Fin.exists_succAbove_eq_iff.mpr hq₀x
      have hppq₁ : pp ≠ q₁ := by
        intro h1
        rw [h1] at hpp
        exact hq₀y (hq₁.symm.trans hpp).symm
      obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
        Fin.exists_succAbove_eq_iff.mpr hppq₁
      have hv2z : v2 x q₁ q₂ = q₀ := by simp only [v2, hq₂, hpp]
      obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
        refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
        · simp only [v1, hq₁]; exact Ne.symm hyw
        · rw [hv2z]; exact hpq₀
      have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
      have hW3b : W3 x q₁ q₂ b₀ = s(q₀, w) := by simp only [W3]; rw [hv2z, hb₀]
      obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ :=
        open_core hyx hyw hq₀x hq₀y hq₁ hv2z he2free
      have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
        intro t _
        refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
        rcases Finset.mem_union.mp hc with h1 | h1
        · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
        · rw [Finset.mem_singleton, he2'] at h1
          rw [← hv2z] at h1
          exact False.elim (up3_ne_v2 x q₁ q₂ h1)
      have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
          f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
        intro f hf1 _
        rcases Finset.mem_union.mp hf1 with h1 | h1
        · rw [Finset.mem_singleton] at h1
          subst h1
          exact Or.inl hU3b.symm
        · rw [Finset.mem_singleton] at h1
          exact Or.inr h1
      exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
        (fun hc => absurd hc hv2vac)
        (Or.inr (Or.inr (Or.inl ⟨b₀, by rw [he2', hW3b]⟩))) h hS33
  by_cases hq₀x : q₀ = x
  · -- The `X`-swap case: `e2 = s(x, p₀)` is a second edge at `u = x`.
    rw [hq₀x] at he2eq
    have he2' : e2 = s(x, p₀) := by
      rw [he2eq]
      exact Sym2.eq_swap (a := p₀) (b := x)
    obtain ⟨z, hpz, hxz, hyz, hwz⟩ :=
      exists_vertex_ne_four (m := n+3) (by omega) p₀ x y w
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
      Fin.exists_succAbove_eq_iff.mpr hyx
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = z :=
      Fin.exists_succAbove_eq_iff.mpr hxz
    have hppq₁ : pp ≠ q₁ := by
      intro h1
      rw [h1] at hpp
      exact hyz (hq₁.symm.trans hpp).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
      Fin.exists_succAbove_eq_iff.mpr hppq₁
    have hv2z : v2 x q₁ q₂ = z := by simp only [v2, hq₂, hpp]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
      refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hyw
      · rw [hv2z]; exact Ne.symm hwz
    obtain ⟨c, hc0⟩ : ∃ c, emb3 x q₁ q₂ c = p₀ := by
      refine emb3_range x q₁ q₂ hpx ?_ ?_
      · simp only [v1, hq₁]; exact hpy
      · rw [hv2z]; exact Ne.symm hpz
    have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
    have hU3c : U3 x q₁ q₂ c = s(x, p₀) := by simp only [U3]; rw [hc0]
    obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ := open_core hyx hyw hxz hyz hq₁ hv2z he2free
    have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
      intro t _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
      · rw [Finset.mem_singleton, he2'] at h1
        exact False.elim (up3_ne_u x q₁ q₂ h1)
    have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
        f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
      intro f hf1 _
      rcases Finset.mem_union.mp hf1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        subst h1
        exact Or.inl hU3b.symm
      · rw [Finset.mem_singleton] at h1
        exact Or.inr h1
    exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
      (fun hc => absurd hc hv2vac) (Or.inl ⟨c, by rw [he2', hU3c]⟩) h hS33
  by_cases hq₀y : q₀ = y
  · -- The `Y`-swap case: `e2 = s(y, p₀)` is an edge at `v1 = y`.
    rw [hq₀y] at he2eq
    have he2' : e2 = s(y, p₀) := by
      rw [he2eq]
      exact Sym2.eq_swap (a := p₀) (b := y)
    obtain ⟨z, hpz, hxz, hyz, hwz⟩ :=
      exists_vertex_ne_four (m := n+3) (by omega) p₀ x y w
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
      Fin.exists_succAbove_eq_iff.mpr hyx
    have hv1y : v1 x q₁ = y := hq₁
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = z :=
      Fin.exists_succAbove_eq_iff.mpr hxz
    have hppq₁ : pp ≠ q₁ := by
      intro h1
      rw [h1] at hpp
      exact hyz (hq₁.symm.trans hpp).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
      Fin.exists_succAbove_eq_iff.mpr hppq₁
    have hv2z : v2 x q₁ q₂ = z := by simp only [v2, hq₂, hpp]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
      refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hyw
      · rw [hv2z]; exact Ne.symm hwz
    obtain ⟨c, hc0⟩ : ∃ c, emb3 x q₁ q₂ c = p₀ := by
      refine emb3_range x q₁ q₂ hpx ?_ ?_
      · simp only [v1, hq₁]; exact hpy
      · rw [hv2z]; exact Ne.symm hpz
    have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
    have hV3c : V3 x q₁ q₂ c = s(y, p₀) := by simp only [V3, v1, hq₁]; rw [hc0]
    obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ := open_core hyx hyw hxz hyz hq₁ hv2z he2free
    have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
      intro t _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
      · rw [Finset.mem_singleton, he2'] at h1
        rw [← hv1y] at h1
        exact False.elim (up3_ne_v1 x q₁ q₂ h1)
    have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
        f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
      intro f hf1 _
      rcases Finset.mem_union.mp hf1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        subst h1
        exact Or.inl hU3b.symm
      · rw [Finset.mem_singleton] at h1
        exact Or.inr h1
    exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
      (fun hc => absurd hc hv2vac) (Or.inr (Or.inl ⟨c, by rw [he2', hV3c]⟩)) h hS33
  by_cases hq₀w : q₀ = w
  · -- The `Z`-swap case: `e2 = s(p₀, w)` is a `W3` edge with `v2 = p₀`.
    rw [hq₀w] at he2eq
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
      Fin.exists_succAbove_eq_iff.mpr hyx
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = p₀ :=
      Fin.exists_succAbove_eq_iff.mpr hpx
    have hppq₁ : pp ≠ q₁ := by
      intro h1
      rw [h1] at hpp
      exact hpy (hq₁.symm.trans hpp).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
      Fin.exists_succAbove_eq_iff.mpr hppq₁
    have hv2z : v2 x q₁ q₂ = p₀ := by simp only [v2, hq₂, hpp]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
      refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hyw
      · rw [hv2z]; exact Ne.symm hpw
    have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
    have hW3b : W3 x q₁ q₂ b₀ = s(p₀, w) := by simp only [W3]; rw [hv2z, hb₀]
    obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ :=
      open_core hyx hyw hpx hpy hq₁ hv2z he2free
    have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
      intro t _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
      · rw [Finset.mem_singleton, he2eq] at h1
        rw [← hv2z] at h1
        exact False.elim (up3_ne_v2 x q₁ q₂ h1)
    have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
        f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
      intro f hf1 _
      rcases Finset.mem_union.mp hf1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        subst h1
        exact Or.inl hU3b.symm
      · rw [Finset.mem_singleton] at h1
        exact Or.inr h1
    exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
      (fun hc => absurd hc hv2vac)
      (Or.inr (Or.inr (Or.inl ⟨b₀, by rw [he2eq, hW3b]⟩))) h hS33
  · -- The `D` case: both endpoints are fresh; `e2 = s(p₀, q₀)` is a `W3` edge with
    -- `v2 = p₀` and old endpoint `q₀`.
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : Fin (n+2), x.succAbove q₁ = y :=
      Fin.exists_succAbove_eq_iff.mpr hyx
    obtain ⟨pp, hpp⟩ : ∃ pp : Fin (n+2), x.succAbove pp = p₀ :=
      Fin.exists_succAbove_eq_iff.mpr hpx
    have hppq₁ : pp ≠ q₁ := by
      intro h1
      rw [h1] at hpp
      exact hpy (hq₁.symm.trans hpp).symm
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : Fin (n+1), q₁.succAbove q₂ = pp :=
      Fin.exists_succAbove_eq_iff.mpr hppq₁
    have hv2z : v2 x q₁ q₂ = p₀ := by simp only [v2, hq₂, hpp]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, emb3 x q₁ q₂ b₀ = w := by
      refine emb3_range x q₁ q₂ (Ne.symm hxw) ?_ ?_
      · simp only [v1, hq₁]; exact Ne.symm hyw
      · rw [hv2z]; exact Ne.symm hpw
    obtain ⟨c, hc0⟩ : ∃ c, emb3 x q₁ q₂ c = q₀ := by
      refine emb3_range x q₁ q₂ hq₀x ?_ ?_
      · simp only [v1, hq₁]; exact hq₀y
      · rw [hv2z]; exact fun h1 => hpq₀ h1.symm
    have hU3b : U3 x q₁ q₂ b₀ = s(x, w) := by simp only [U3]; rw [hb₀]
    have hW3c : W3 x q₁ q₂ c = s(p₀, q₀) := by simp only [W3]; rw [hv2z, hc0]
    obtain ⟨hPD, hb, hxyB, hBtri, hv2vac⟩ :=
      open_core hyx hyw hpx hpy hq₁ hv2z he2free
    have ha : ∀ t ∈ boardEdges n, t ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up3 x q₁ q₂ t ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))) := by
      intro t _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty t), fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact False.elim (up3_ne_u x q₁ q₂ (Finset.mem_singleton.mp h1))
      · rw [Finset.mem_singleton, he2eq] at h1
        rw [← hv2z] at h1
        exact False.elim (up3_ne_v2 x q₁ q₂ h1)
    have hAtri : ∀ f ∈ ({s(x, w)} ∪ {e2} : Finset (Sym2 (Fin (n+3)))),
        f ∉ (boardEdges n).image (up3 x q₁ q₂) → f = U3 x q₁ q₂ b₀ ∨ f = e2 := by
      intro f hf1 _
      rcases Finset.mem_union.mp hf1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        subst h1
        exact Or.inl hU3b.symm
      · rw [Finset.mem_singleton] at h1
        exact Or.inr h1
    exact mt3a_aux (by omega) x q₁ q₂ b₀ e2 j₃ false hfree ha hb hF hPD hxyB hAtri hBtri
      (fun hc => absurd hc hv2vac)
      (Or.inr (Or.inr (Or.inl ⟨c, by rw [he2eq, hW3c]⟩))) h hS33

end Erdos778Proof

/-- Bob steals Alice's winning strategy: if Alice wins the unbiased clique game on `K_n` for
some `n ≥ 25`, then Bob wins it on `K_{n+3}` [MaSp24, Proposition 7]. -/
theorem clique_add_three_proof {n : ℕ} (hn : 25 ≤ n) (h : Erdos778.AliceWinsClique n) :
    ¬ Erdos778.AliceWinsClique (n + 3) :=
  Erdos778Proof.not_alice_add_three hn h
