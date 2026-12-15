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

/-!
# A complete proof of `erdos_778.variants.star_succ`

If Alice wins the unbiased degree game on `K_n` for some `n ≥ 3`, then Bob wins it on
`K_{n+1}` and on `K_{n+2}` [MaSp24, Propositions 9 and 10].  Bob steals Alice's winning
strategy: he plays it as the first player on the vertices other than one (resp. two)
special vertices containing Alice's first move.  In the `K_{n+1}` game Bob answers every
move of Alice at the special vertex with another edge at the special vertex, so her degree
there stays at most two above his; in the `K_{n+2}` game he pairs the edges at the two
special vertices.
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778

/- Max-degree basics -/

/-- `graphOf` is monotone in its edge set. -/
theorem delta_mono {n : ℕ} {s t : Finset (Sym2 (Fin n))} (h : s ⊆ t) :
    (graphOf s).maxDegree ≤ (graphOf t).maxDegree :=
  SimpleGraph.maxDegree_mono (SimpleGraph.fromEdgeSet_mono h)

/-- Alice's winning condition in the degree game: her maximum degree is strictly larger
than Bob's. -/
def winS (n : ℕ) (red blue : Finset (Sym2 (Fin n))) : Prop :=
  (graphOf blue).maxDegree < (graphOf red).maxDegree

theorem winS_mono₁ {n : ℕ} {r r' b : Finset (Sym2 (Fin n))} (h : winS n r b) (hsub : r ⊆ r') :
    winS n r' b :=
  lt_of_lt_of_le h (delta_mono hsub)

theorem winS_mono₂ {n : ℕ} {r b b' : Finset (Sym2 (Fin n))} (h : winS n r b) (hsub : b' ⊆ b) :
    winS n r b' :=
  lt_of_le_of_lt (delta_mono hsub) h

/-- `AliceWinsStar n` is the unbiased first-player win with Alice's degree condition. -/
theorem alicewins_star_unfold {n : ℕ} :
    AliceWinsStar n ↔ FirstWins n 1 1 (winS n) (boardEdges n).card true ∅ ∅ :=
  Iff.rfl

/-- The degree of `graphOf S` at `w` counts the edges of `S` incident to `w`. -/
theorem degree_graphOf {m : ℕ} (S : Finset (Sym2 (Fin m))) (w : Fin m) :
    (graphOf S).degree w = (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ S)).card := by
  have hneigh : (graphOf S).neighborFinset w =
      Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ S) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.fromEdgeSet_adj, and_comm]
    exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩
  rw [SimpleGraph.degree, hneigh]

/- Handshake lemmas: sum of degrees is twice the edge count. -/

/-- Exactly one orientation of a non-loop edge `e` starts at a fixed endpoint `w`. -/
theorem card_other_filter {m : ℕ} {e : Sym2 (Fin m)} (hnd : ∀ a : Fin m, e ≠ s(a, a))
    (w : Fin m) :
    (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) = e)).card =
      if w ∈ e then 1 else 0 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin m, e = s(x, y) :=
    ⟨e.out.1, e.out.2, e.out_eq.symm⟩
  have hxy : x ≠ y := fun h => hnd x (by rw [← h])
  by_cases hw : w ∈ s(x, y)
  · rw [if_pos hw]
    rcases Sym2.mem_iff.mp hw with h1 | h1
    · rw [h1]
      have hff : Finset.univ.filter (fun u : Fin m => u ≠ x ∧ s(x, u) = s(x, y)) = {y} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h2⟩
          rcases Sym2.eq_iff.mp h2 with ⟨-, rfl⟩ | ⟨h3, rfl⟩
          · exact rfl
          · exact absurd h3 hxy
        · intro h
          exact ⟨fun h4 => hxy (h4.symm.trans h), by rw [h]⟩
      rw [hff, Finset.card_singleton]
    · rw [h1]
      have hff : Finset.univ.filter (fun u : Fin m => u ≠ y ∧ s(y, u) = s(x, y)) = {x} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h2⟩
          rcases Sym2.eq_iff.mp h2 with ⟨h3, rfl⟩ | ⟨-, rfl⟩
          · exact absurd h3 hxy.symm
          · exact rfl
        · intro h
          exact ⟨fun h4 => hxy (by rw [← h4]; exact h.symm),
            Sym2.eq_iff.mpr (Or.inr ⟨rfl, h⟩)⟩
      rw [hff, Finset.card_singleton]
  · rw [if_neg hw]
    have hff : Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) = s(x, y)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases Sym2.eq_iff.mp hu.2 with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact hw (Sym2.mem_iff.mpr (Or.inl h3))
      · exact hw (Sym2.mem_iff.mpr (Or.inr h3))
    rw [hff, Finset.card_empty]

/-- Adding a non-loop edge raises each degree by the incidence indicator. -/
theorem deg_add_edge {m : ℕ} {S : Finset (Sym2 (Fin m))} {e : Sym2 (Fin m)}
    (he : e ∉ S) (hnd : ∀ a : Fin m, e ≠ s(a, a)) (w : Fin m) :
    (graphOf (insert e S)).degree w = (graphOf S).degree w + (if w ∈ e then 1 else 0) := by
  rw [degree_graphOf, degree_graphOf]
  have hsplit : Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ insert e S)
      = Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ S)
        ∪ Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) = e) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union]
    tauto
  have hdisj : Disjoint (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ S))
      (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) = e)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact he (by rw [← h2.2]; exact h1.2)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_other_filter hnd]

/-- The sum of the incidence indicators of a non-loop edge over all vertices is two. -/
theorem sum_ind_edge {m : ℕ} {e : Sym2 (Fin m)} (hnd : ∀ a : Fin m, e ≠ s(a, a)) :
    ∑ w : Fin m, (if w ∈ e then 1 else 0) = 2 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin m, e = s(x, y) :=
    ⟨e.out.1, e.out.2, e.out_eq.symm⟩
  have hxy : x ≠ y := fun h => hnd x (by rw [← h])
  have hset : Finset.univ.filter (fun w : Fin m => w ∈ s(x, y)) = {x, y} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.mem_iff]
  rw [← Finset.sum_filter, hset, Finset.sum_const, Finset.card_insert_of_notMem (by simp [hxy]),
    Finset.card_singleton]
  simp

/-- Handshake lemma for `graphOf`: the sum of all degrees is twice the edge count. -/
theorem deg_sum {m : ℕ} {S : Finset (Sym2 (Fin m))}
    (hS : ∀ e ∈ S, ∃ x y : Fin m, x ≠ y ∧ e = s(x, y)) :
    ∑ w : Fin m, (graphOf S).degree w = 2 * S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have hdeg : ∀ w : Fin m, (graphOf (∅ : Finset (Sym2 (Fin m)))).degree w = 0 := by
      intro w
      rw [degree_graphOf]
      simp
    simp [hdeg]
  | insert e S he ih =>
    obtain ⟨x, y, hne, rfl⟩ := hS e (Finset.mem_insert_self e S)
    have hnd : ∀ a : Fin m, s(x, y) ≠ s(a, a) := by
      intro a ha
      rcases Sym2.eq_iff.mp ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h1.trans h2.symm)
    have hind : ∀ w : Fin m, (graphOf (insert (s(x, y)) S)).degree w =
        (graphOf S).degree w + (if w ∈ s(x, y) then 1 else 0) := fun w =>
      deg_add_edge he hnd w
    have hS' : ∀ e' ∈ S, ∃ x' y' : Fin m, x' ≠ y' ∧ e' = s(x', y') :=
      fun e' he' => hS e' (Finset.mem_insert_of_mem he')
    rw [Finset.sum_congr rfl (fun w _ => hind w), Finset.sum_add_distrib, ih hS',
      sum_ind_edge hnd,
      Finset.card_insert_of_notMem he]
    omega

/-- Handshake upper bound: the sum of all degrees is at most twice the edge count.  Loops in
`S` contribute nothing to the degrees, so no edge-set hypothesis is needed. -/
theorem deg_sum_le {m : ℕ} (S : Finset (Sym2 (Fin m))) :
    ∑ w : Fin m, (graphOf S).degree w ≤ 2 * S.card := by
  have hsplit : ∑ w : Fin m, (graphOf S).degree w
      = ∑ w : Fin m, (graphOf (S ∩ boardEdges m)).degree w := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [degree_graphOf, degree_graphOf]
    refine congrArg Finset.card ?_
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    refine and_congr_right fun hne => ?_
    exact
      ⟨fun h => ⟨h, mem_boardEdges_iff.mpr ⟨w, u, Ne.symm hne, rfl⟩⟩, fun h => h.1⟩
  have hcard := deg_sum (S := S ∩ boardEdges m)
    (fun e he => mem_boardEdges_iff.mp (Finset.mem_inter.mp he).2)
  have hle : (S ∩ boardEdges m).card ≤ S.card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [hsplit]
  omega

/-- When Alice's and Bob's sub-board edges partition `boardEdges n`, their sub-degrees
at every vertex are complementary. -/
theorem deg_compl {n : ℕ} {a b : Finset (Sym2 (Fin n))} (hdisj : Disjoint a b)
    (hcover : ∀ e ∈ boardEdges n, e ∈ a ∨ e ∈ b) (z : Fin n) :
    (graphOf a).degree z + (graphOf b).degree z = n - 1 := by
  rw [degree_graphOf, degree_graphOf]
  have hbd : ∀ u : Fin n, u ≠ z → s(z, u) ∈ boardEdges n := fun u huz =>
    mem_boardEdges_iff.mpr ⟨z, u, huz.symm, rfl⟩
  have hsplit : Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ boardEdges n)
      = Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ a)
        ∪ Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hne, hmem⟩
      rcases hcover _ (hbd u hne) with h1 | h1
      · exact Or.inl ⟨hne, h1⟩
      · exact Or.inr ⟨hne, h1⟩
    · rintro (⟨hne, h1⟩ | ⟨hne, h1⟩)
      · exact ⟨hne, hbd u hne⟩
      · exact ⟨hne, hbd u hne⟩
  have hdisj' : Disjoint (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ a))
      (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.2 h2.2
  have hmain : Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ boardEdges n)
      = Finset.univ.erase z := by
    ext u
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1, Finset.mem_univ u⟩, fun h => ⟨Finset.mem_univ u, h.1, hbd u h.1⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj', ← hsplit, hmain,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]

/- ## Invariance under vertex permutations -/

/-- A vertex permutation maps the edge board of the complete graph onto itself. -/
theorem mem_boardEdges_map {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ boardEdges n ↔ Sym2.map π e ∈ boardEdges n := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin n, e = s(x, y) := ⟨e.out.1, e.out.2, e.out_eq.symm⟩
  rw [mem_boardEdges_iff]
  constructor
  · rintro ⟨a, b, hab, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact mem_boardEdges_iff.mpr ⟨π a, π b, fun h => hab (Equiv.injective π h),
        Sym2.map_mk π a b⟩
    · rw [h1, h2]
      exact mem_boardEdges_iff.mpr ⟨π b, π a, fun h => hab (Equiv.injective π h).symm,
        Sym2.map_mk π b a⟩
  · intro h
    rw [Sym2.map_mk, mem_boardEdges_iff] at h
    obtain ⟨a, b, hab, heq⟩ := h
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hxy : x ≠ y := by
        intro h3
        apply hab
        rw [← h1, ← h2, h3]
      exact ⟨x, y, hxy, rfl⟩
    · have hxy : x ≠ y := by
        intro h3
        apply hab
        rw [← h2, ← h1, h3]
      exact ⟨x, y, hxy, rfl⟩

/-- Vertex permutations preserve degrees. -/
theorem degree_map {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Sym2 (Fin n))) (w : Fin n) :
    (graphOf S).degree w = (graphOf (S.image (Sym2.map ⇑π))).degree (π w) := by
  rw [degree_graphOf, degree_graphOf]
  have hmap : (Finset.univ.filter (fun u : Fin n => u ≠ w ∧ s(w, u) ∈ S)).image ⇑π
      = Finset.univ.filter
          (fun u : Fin n => u ≠ π w ∧ s(π w, u) ∈ S.image (Sym2.map ⇑π)) := by
    ext u'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, hu⟩
      subst hu
      refine ⟨?_, ?_⟩
      · intro hcon
        exact h1 (Equiv.injective π hcon)
      · exact ⟨s(w, u), h2, Sym2.map_mk π w u⟩
    · rintro ⟨h1, e, he, heq⟩
      refine ⟨⇑π.symm u', ⟨?_, ?_⟩, Equiv.apply_symm_apply π u'⟩
      · intro hcon
        apply h1
        rw [← Equiv.apply_symm_apply π u', hcon]
      · have he2 : Sym2.map π (s(w, ⇑π.symm u')) = Sym2.map π e := by
          rw [Sym2.map_mk, Equiv.apply_symm_apply, heq]
        have h4 : s(w, ⇑π.symm u') = e := Sym2.map.injective (Equiv.injective π) he2
        rw [h4]
        exact he
  rw [← hmap, Finset.card_image_of_injective _ (Equiv.injective π)]

/-- Vertex permutations preserve the maximum degree. -/
theorem delta_map {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Sym2 (Fin n))) :
    (graphOf (S.image (Sym2.map ⇑π))).maxDegree = (graphOf S).maxDegree := by
  have hdeg : ∀ u' : Fin n, (graphOf (S.image (Sym2.map ⇑π))).degree u'
      = (graphOf S).degree (⇑π.symm u') := by
    intro u'
    have h := degree_map π S (⇑π.symm u')
    rw [Equiv.apply_symm_apply π u'] at h
    exact h.symm
  have h2 : ∀ u : Fin n, (graphOf S).degree u
      = (graphOf (S.image (Sym2.map ⇑π))).degree (⇑π u) := by
    intro u
    rw [hdeg (⇑π u), Equiv.symm_apply_apply]
  refine le_antisymm ?_ ?_
  · refine (graphOf (S.image (Sym2.map ⇑π))).maxDegree_le_of_forall_degree_le _ ?_
    intro u'
    rw [hdeg u']
    exact (graphOf S).degree_le_maxDegree (⇑π.symm u')
  · refine (graphOf S).maxDegree_le_of_forall_degree_le _ ?_
    intro u
    rw [h2 u]
    exact (graphOf (S.image (Sym2.map ⇑π))).degree_le_maxDegree (⇑π u)

/-- `winS` is invariant under vertex permutations. -/
theorem winS_map {n : ℕ} (π : Equiv.Perm (Fin n)) (r s : Finset (Sym2 (Fin n))) :
    winS n r s ↔ winS n (r.image (Sym2.map ⇑π)) (s.image (Sym2.map ⇑π)) := by
  unfold winS
  rw [← delta_map π s, ← delta_map π r]

/-- A vertex permutation maps the edge board onto itself. -/
theorem boardEdges_image {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (boardEdges n).image (Sym2.map ⇑π) = boardEdges n := by
  ext e
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e', he', hcon⟩
    rw [← hcon]
    exact (mem_boardEdges_map π e').mp he'
  · intro he
    refine ⟨Sym2.map ⇑π.symm e, (mem_boardEdges_map (Equiv.symm π) e).mp he, ?_⟩
    have hcomp : (⇑π ∘ ⇑π.symm) = id := funext fun u => Equiv.apply_symm_apply π u
    rw [Sym2.map_map, congrArg (Sym2.map) hcomp, Sym2.map_id]
    rfl

/-- The free edge set transports along a vertex permutation. -/
theorem free_image {n : ℕ} (π : Equiv.Perm (Fin n)) (X Y : Finset (Sym2 (Fin n))) :
    boardEdges n \ (X.image (Sym2.map ⇑π) ∪ Y.image (Sym2.map ⇑π))
      = (boardEdges n \ (X ∪ Y)).image (Sym2.map ⇑π) := by
  rw [← Finset.image_union, Finset.image_sdiff _ _ (Sym2.map.injective (Equiv.injective π)),
    boardEdges_image]

/-- `FirstWins` is invariant under vertex permutations. -/
theorem firstwins_map {n : ℕ} {j : ℕ} {b : Bool} {X Y : Finset (Sym2 (Fin n))}
    (π : Equiv.Perm (Fin n)) (h : FirstWins n 1 1 (winS n) j b X Y) :
    FirstWins n 1 1 (winS n) j b (X.image (Sym2.map ⇑π)) (Y.image (Sym2.map ⇑π)) := by
  induction j generalizing b X Y with
  | zero =>
    have h' : winS n X Y := h
    exact (winS_map (r := X) (s := Y) π).mp h'
  | succ j ih =>
    rw [firstwins_succ] at h
    rw [firstwins_succ, free_image π X Y]
    by_cases hfree : boardEdges n \ (X ∪ Y) = ∅
    · have hfree' : (boardEdges n \ (X ∪ Y)).image (Sym2.map ⇑π) = ∅ := by
        rw [hfree, Finset.image_empty]
      rw [if_pos hfree] at h
      rw [if_pos hfree']
      exact (winS_map (r := X) (s := Y) π).mp h
    · rw [if_neg hfree] at h
      rw [if_neg (fun hcon => hfree (Finset.image_eq_empty.mp hcon))]
      cases b with
      | true =>
        obtain ⟨S, hS1, hS2, hchild⟩ := h
        refine ⟨S.image (Sym2.map ⇑π),
          Finset.image_subset_image_iff (Sym2.map.injective (Equiv.injective π)) |>.mpr hS1,
          ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (Sym2.map.injective (Equiv.injective π)), hS2,
            Finset.card_image_of_injective _ (Sym2.map.injective (Equiv.injective π))]
        · rw [← Finset.image_union]
          exact ih hchild
      | false =>
        intro S' hS1' hS2'
        have hcomp : (⇑π ∘ ⇑π.symm) = id := funext fun u => Equiv.apply_symm_apply π u
        have hSS' : (S'.image (Sym2.map ⇑π.symm)).image (Sym2.map ⇑π) = S' := by
          rw [Finset.image_image, ← Sym2.map_comp, congrArg (Sym2.map) hcomp, Sym2.map_id,
            Finset.image_id]
        have hsub : S'.image (Sym2.map ⇑π.symm) ⊆ boardEdges n \ (X ∪ Y) := by
          rw [← Finset.image_subset_image_iff (Sym2.map.injective (Equiv.injective π)), hSS']
          exact hS1'
        have hcard : (S'.image (Sym2.map ⇑π.symm)).card
            = min 1 (boardEdges n \ (X ∪ Y)).card := by
          rw [Finset.card_image_of_injective _ (Sym2.map.injective (Equiv.injective π.symm)),
            hS2', Finset.card_image_of_injective _ (Sym2.map.injective (Equiv.injective π))]
        have hun : (Y ∪ S'.image (Sym2.map ⇑π.symm)).image (Sym2.map ⇑π)
            = Y.image (Sym2.map ⇑π) ∪ S' := by
          rw [Finset.image_union, hSS']
        rw [← hun]
        exact ih (h (S'.image (Sym2.map ⇑π.symm)) hsub hcard)

/-- Any two board edges are related by a vertex permutation. -/
theorem exists_perm_map_edge {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π : Equiv.Perm (Fin n), Sym2.map ⇑π s(a, b) = s(c, d) := by
  by_cases hac : a = c
  · by_cases hbd : b = d
    · refine ⟨Equiv.swap a b, ?_⟩
      have h1 : ⇑(Equiv.swap a b) a = d := by rw [Equiv.swap_apply_left, hbd]
      have h2 : ⇑(Equiv.swap a b) b = c := by rw [Equiv.swap_apply_right, hac]
      rw [Sym2.map_mk]
      exact Sym2.eq_iff.mpr (Or.inr ⟨h1, h2⟩)
    · have had : a ≠ d := fun h => hcd (hac.symm.trans h)
      refine ⟨Equiv.swap b d, ?_⟩
      have h1 : ⇑(Equiv.swap b d) a = c := by
        rw [Equiv.swap_apply_of_ne_of_ne hab had, hac]
      have h2 : ⇑(Equiv.swap b d) b = d := Equiv.swap_apply_left b d
      rw [Sym2.map_mk]
      exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)
  · by_cases hbd : b = d
    · have hbc : b ≠ c := fun h => hcd (h.symm.trans hbd)
      refine ⟨Equiv.swap a c, ?_⟩
      have h1 : ⇑(Equiv.swap a c) a = c := Equiv.swap_apply_left a c
      have h2 : ⇑(Equiv.swap a c) b = d := by
        rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, hbd]
      rw [Sym2.map_mk]
      exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)
    · by_cases had : a = d
      · by_cases hbc : b = c
        · refine ⟨Equiv.swap a b, ?_⟩
          have h1 : ⇑(Equiv.swap a b) a = c := by rw [Equiv.swap_apply_left, hbc]
          have h2 : ⇑(Equiv.swap a b) b = d := by rw [Equiv.swap_apply_right, had]
          rw [Sym2.map_mk]
          exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)
        · refine ⟨(Equiv.swap a b).trans (Equiv.swap b c), ?_⟩
          have h1 : ⇑((Equiv.swap a b).trans (Equiv.swap b c)) a = c := by
            simp only [Equiv.trans_apply, Equiv.swap_apply_left]
          have h2 : ⇑((Equiv.swap a b).trans (Equiv.swap b c)) b = a := by
            simp only [Equiv.trans_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hab hac]
          rw [Sym2.map_mk]
          exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2.trans had⟩)
      · by_cases hbc : b = c
        · refine ⟨(Equiv.swap a b).trans (Equiv.swap a d), ?_⟩
          have h1 : ⇑((Equiv.swap a b).trans (Equiv.swap a d)) a = c := by
            simp only [Equiv.trans_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hab.symm hbd]
            exact hbc
          have h2 : ⇑((Equiv.swap a b).trans (Equiv.swap a d)) b = d := by
            simp only [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
          rw [Sym2.map_mk]
          exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)
        · refine ⟨(Equiv.swap a c).trans (Equiv.swap b d), ?_⟩
          have hcb : c ≠ b := fun h => hbc h.symm
          have h1 : ⇑((Equiv.swap a c).trans (Equiv.swap b d)) a = c := by
            simp only [Equiv.trans_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hcb hcd]
          have h2 : ⇑((Equiv.swap a c).trans (Equiv.swap b d)) b = d := by
            simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
              Equiv.swap_apply_left]
          rw [Sym2.map_mk]
          exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)

/-- Forcing lemma: if the first player wins the empty position with fuel `N + 1`,
then after any board edge is claimed the second player still loses with fuel `N`. -/
theorem firstwins_forcing {n N : ℕ}
    (h : FirstWins n 1 1 (winS n) (N + 1) true ∅ ∅)
    {e : Sym2 (Fin n)} (he : e ∈ boardEdges n) :
    FirstWins n 1 1 (winS n) N false {e} ∅ := by
  rw [firstwins_succ] at h
  rw [Finset.empty_union, Finset.sdiff_empty] at h
  have hne : boardEdges n ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨e, he⟩
  rw [if_neg hne, if_pos rfl] at h
  obtain ⟨S, hS1, hS2, hchild⟩ := h
  have hpos : 0 < (boardEdges n).card := Finset.card_pos.mpr ⟨e, he⟩
  have hS3 : S.card = 1 := by rw [hS2, Nat.min_eq_left (by omega)]
  obtain ⟨e0, rfl⟩ := Finset.card_eq_one.mp hS3
  rw [Finset.empty_union] at hchild
  by_cases he0 : e0 = e
  · rw [he0] at hchild
    exact hchild
  · obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp (hS1 (Finset.mem_singleton.mpr rfl))
    obtain ⟨c, d, hcd, rfl⟩ := mem_boardEdges_iff.mp he
    obtain ⟨π, hπ⟩ := exists_perm_map_edge hxy hcd
    have hT := firstwins_map π hchild
    rw [Finset.image_empty, Finset.image_singleton, hπ] at hT
    exact hT

/- ## Degree bookkeeping for the `K_{n+1}` sub-board -/

section Deg1

variable {n : ℕ} (v : Fin (n+1))

/-- A sub-board degree is bounded by the corresponding lifted real degree. -/
theorem deg_b_le_deg_B {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+1)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) (z : Fin n) :
    (graphOf b).degree z ≤ (graphOf B).degree (emb1 v z) := by
  rw [degree_graphOf b z, degree_graphOf B (emb1 v z)]
  have hc : (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).card =
      ((Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image (emb1 v)).card :=
    (Finset.card_image_of_injective _ (emb1_inj v)).symm
  refine hc.trans_le (Finset.card_le_card ?_)
  rw [Finset.image_subset_iff]
  intro u hu
  obtain ⟨-, huz, hub⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcon => huz (emb1_inj v hcon), ?_⟩
  have hbd : s(z, u) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z, u, Ne.symm huz, rfl⟩
  have hmem : up1 v (s(z, u)) ∈ B := (hb _ hbd).mp hub
  simpa only [up1, Sym2.map_mk] using hmem

/-- A real degree away from `v` is at most the mirrored sub-board degree plus one. -/
theorem deg_A_le_deg_a_add_one (hn0 : 0 < n) {a : Finset (Sym2 (Fin n))}
    {A : Finset (Sym2 (Fin (n+1)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A)
    {w : Fin (n+1)} {z : Fin n} (hzw : emb1 v z = w) :
    (graphOf A).degree w ≤ (graphOf a).degree z + 1 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hgu : ∀ u : Fin (n+1), u ≠ v → emb1 v (Function.invFun (emb1 v) u) = u := by
    intro u hu
    obtain ⟨z', hz'⟩ := Fin.exists_succAbove_eq_iff.mpr hu
    have hz1 : emb1 v z' = u := hz'
    calc emb1 v (Function.invFun (emb1 v) u)
        = emb1 v (Function.invFun (emb1 v) (emb1 v z')) := by rw [← hz1]
      _ = emb1 v z' := by rw [Function.leftInverse_invFun (emb1_inj v) z']
      _ = u := hz1
  rw [degree_graphOf A w, degree_graphOf a z]
  have hsub : ((Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ A)).erase v).image
      (Function.invFun (emb1 v)) ⊆
      Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ a) := by
    rw [Finset.image_subset_iff]
    intro u hu
    obtain ⟨huv, huNA⟩ := Finset.mem_erase.mp hu
    obtain ⟨-, huw, huA⟩ := Finset.mem_filter.mp huNA
    have heq : emb1 v (Function.invFun (emb1 v) u) = u := hgu u huv
    have hgz : Function.invFun (emb1 v) u ≠ z := by
      intro h0
      rw [h0] at heq
      exact huw (heq.symm.trans hzw)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, ?_⟩
    have hbd : s(z, Function.invFun (emb1 v) u) ∈ boardEdges n :=
      mem_boardEdges_iff.mpr ⟨z, Function.invFun (emb1 v) u, Ne.symm hgz, rfl⟩
    have hup : up1 v (s(z, Function.invFun (emb1 v) u)) = s(w, u) := by
      simp only [up1, Sym2.map_mk, hzw, heq]
    have hmem : up1 v (s(z, Function.invFun (emb1 v) u)) ∈ A := by rw [hup]; exact huA
    exact (ha _ hbd).mpr hmem
  have hinj : (((Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ A)).erase v).image
      (Function.invFun (emb1 v))).card =
      ((Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ A)).erase v).card := by
    refine Finset.card_image_of_injOn ?_
    intro u hu u' hu' h0
    exact (hgu u (Finset.mem_erase.mp hu).1).symm.trans <|
      (congrArg (emb1 v) h0).trans (hgu u' (Finset.mem_erase.mp hu').1)
  have h3 := Finset.card_le_card hsub
  by_cases hvv : v ∈ Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ A)
  · have h1 := Finset.card_erase_of_mem hvv
    omega
  · have h1 := congrArg Finset.card (Finset.erase_eq_of_notMem hvv)
    omega

/-- If Bob owns the star edge `s(v, w)`, his real degree at `w` is at least the mirrored
sub-board degree plus one. -/
theorem deg_B_ge_deg_b_add_one {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+1)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B)
    {w : Fin (n+1)} {z : Fin n} (hzw : emb1 v z = w) (hwv : s(v, w) ∈ B) :
    (graphOf b).degree z + 1 ≤ (graphOf B).degree w := by
  have hvw : v ≠ w := by rw [← hzw]; exact Ne.symm (Fin.succAbove_ne v z)
  rw [degree_graphOf B w, degree_graphOf b z]
  have hvNB : v ∈ Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ B) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, ?_⟩
    rw [Sym2.eq_swap]
    exact hwv
  have himg : (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image (emb1 v) ⊆
      Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ B) := by
    rw [Finset.image_subset_iff]
    intro u hu
    obtain ⟨-, huz, hub⟩ := Finset.mem_filter.mp hu
    have hbd : s(z, u) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z, u, Ne.symm huz, rfl⟩
    have hmem : up1 v (s(z, u)) ∈ B := (hb _ hbd).mp hub
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcon => huz ?_, ?_⟩
    · exact emb1_inj v (hcon.trans hzw.symm)
    · have hup : up1 v (s(z, u)) = s(w, emb1 v u) := by
        simp only [up1, Sym2.map_mk, hzw]
      rw [← hup]
      exact hmem
  have hvnot : v ∉ (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image (emb1 v) :=
    fun h => by
      obtain ⟨u, -, hu2⟩ := Finset.mem_image.mp h
      exact Fin.succAbove_ne v u hu2
  have hc1 : ((Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image (emb1 v)).card =
      (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).card :=
    Finset.card_image_of_injective _ (emb1_inj v)
  calc (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).card + 1
      = ((Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image (emb1 v)).card + 1 :=
        by rw [hc1]
    _ = (insert v ((Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image
          (emb1 v))).card := by rw [Finset.card_insert_of_notMem hvnot]
    _ ≤ (Finset.univ.filter (fun u : Fin (n+1) => u ≠ w ∧ s(w, u) ∈ B)).card := by
        refine Finset.card_le_card ?_
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hvNB
        · exact himg hx'

end Deg1

/- ## Maximum-degree bridges and the degree sum at `v` -/

section Deg2

variable {n : ℕ} (v : Fin (n+1))

/-- The virtual maximum degree is bounded by the real maximum degree. -/
theorem delta_b_le_delta_B (hn0 : 0 < n) {b : Finset (Sym2 (Fin n))}
    {B : Finset (Sym2 (Fin (n+1)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) :
    (graphOf b).maxDegree ≤ (graphOf B).maxDegree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨z, hz⟩ := (graphOf b).exists_maximal_degree_vertex
  rw [hz]
  exact (deg_b_le_deg_B v hb z).trans (SimpleGraph.degree_le_maxDegree _ _)

/-- On a fully and disjointly claimed board, the two degrees at any vertex `w` sum to
`m - 1`: every edge at `w` is owned by exactly one player. -/
theorem deg_sum_terminal {m : ℕ} {A B : Finset (Sym2 (Fin m))} (w : Fin m)
    (hfreeR : boardEdges m \ (A ∪ B) = ∅) (hdisj : Disjoint A B) :
    (graphOf A).degree w + (graphOf B).degree w = m - 1 := by
  rw [degree_graphOf A w, degree_graphOf B w]
  have hUcard : (Finset.univ.filter (fun u : Fin m => u ≠ w)).card = m - 1 := by
    rw [show Finset.univ.filter (fun u : Fin m => u ≠ w) = Finset.univ.erase w from by
      ext u; simp [Finset.mem_filter, Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
  have hunion : (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ A)) ∪
      (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ B)) =
      Finset.univ.filter (fun u : Fin m => u ≠ w) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact h1
      · exact h1
    · intro h2
      have hbe : s(w, u) ∈ boardEdges m := mem_boardEdges_iff.mpr ⟨w, u, Ne.symm h2, rfl⟩
      have hmem : s(w, u) ∈ A ∪ B := by
        by_contra habs
        have hsd := Finset.mem_sdiff.mpr ⟨hbe, habs⟩
        rw [hfreeR] at hsd
        exact Finset.notMem_empty _ hsd
      rcases Finset.mem_union.mp hmem with h3 | h3
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h2, h3⟩
  have hinter : (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ A)) ∩
      (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ B)) = ∅ := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hA⟩, ⟨-, hB⟩⟩
      exact (Finset.disjoint_left.mp hdisj hA hB).elim
    · exact fun h => absurd h (Finset.notMem_empty u)
  have hcard := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ A))
    (Finset.univ.filter (fun u : Fin m => u ≠ w ∧ s(w, u) ∈ B))
  rw [hunion, hinter, Finset.card_empty] at hcard
  omega

end Deg2

/- ## The terminal contradiction for `K_{n+1}` -/

section Extract1

variable {n : ℕ} (v : Fin (n+1))

/-- At an exhausted real board the virtual win contradicts Alice's real win. -/
theorem extract1s {A B : Finset (Sym2 (Fin (n+1)))} {b a : Finset (Sym2 (Fin n))}
    {F : ℕ} {τ : Bool}
    (hn : 3 ≤ n)
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B)
    (hfreeR : boardEdges (n+1) \ (A ∪ B) = ∅)
    (hdisj : Disjoint A B) (hdisjv : Disjoint a b)
    (hV : (graphOf A).degree v ≤ (graphOf B).degree v + 2)
    (hvirt : FirstWins n 1 1 (winS n) F τ b a)
    (hAB : winS (n+1) A B) : False := by
  have hn0 : 0 < n := by omega
  have hsub : boardEdges (n+1) ⊆ A ∪ B := by
    intro e he
    by_contra hce
    have hm : e ∈ boardEdges (n+1) \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨he, hce⟩
    rw [hfreeR] at hm
    exact Finset.notMem_empty e hm
  have hvfree : boardEdges n \ (b ∪ a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hc : up1 v x ∈ A ∪ B := hsub (up1_mem_board v hx1)
    rcases Finset.mem_union.mp hc with h1 | h1
    · exact hx2 (Finset.mem_union.mpr (Or.inr ((ha x hx1).mpr h1)))
    · exact hx2 (Finset.mem_union.mpr (Or.inl ((hb x hx1).mpr h1)))
  have hvirt2 : winS n b a := (firstwins_free_empty hvfree).mp hvirt
  have hdegA : ∀ w : Fin (n+1), (graphOf A).degree w ≤ (graphOf A).maxDegree :=
    fun w => SimpleGraph.degree_le_maxDegree _ w
  have hdegB : ∀ w : Fin (n+1), (graphOf B).degree w ≤ (graphOf B).maxDegree :=
    fun w => SimpleGraph.degree_le_maxDegree _ w
  have hdega : ∀ z : Fin n, (graphOf a).degree z ≤ (graphOf a).maxDegree :=
    fun z => SimpleGraph.degree_le_maxDegree _ z
  have hdegb : ∀ z : Fin n, (graphOf b).degree z ≤ (graphOf b).maxDegree :=
    fun z => SimpleGraph.degree_le_maxDegree _ z
  -- F1: the virtual win; F2: virtual max degree ≤ real Bob max degree
  have F1 : (graphOf a).maxDegree < (graphOf b).maxDegree := hvirt2
  have F2 : (graphOf b).maxDegree ≤ (graphOf B).maxDegree := delta_b_le_delta_B v hn0 hb
  -- F3: sub-board degree sums; F5: degree sum at v
  have hfree' : boardEdges n \ (a ∪ b) = ∅ := by
    rw [Finset.union_comm a b]
    exact hvfree
  have F3 : ∀ z : Fin n, (graphOf a).degree z + (graphOf b).degree z = n - 1 :=
    fun z => deg_sum_terminal z hfree' hdisjv
  have F5' : (graphOf A).degree v + (graphOf B).degree v = n + 1 - 1 :=
    deg_sum_terminal v hfreeR hdisj
  have F5 : (graphOf A).degree v + (graphOf B).degree v = n := by omega
  have hAB' : (graphOf B).maxDegree < (graphOf A).maxDegree := hAB
  by_cases hcase : (graphOf A).degree v ≤ (graphOf B).maxDegree
  · -- every real degree of Alice is at most Bob's maximum degree
    have hall : ∀ w : Fin (n+1), (graphOf A).degree w ≤ (graphOf B).maxDegree := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]; exact hcase
      · obtain ⟨z, hzw⟩ := Fin.exists_succAbove_eq_iff.mpr hwv
        have h1 := deg_A_le_deg_a_add_one v hn0 ha hzw
        have h4 := hdega z
        have h2 : (graphOf a).degree z + 1 ≤ (graphOf b).maxDegree := by omega
        exact (h1.trans h2).trans F2
    have := SimpleGraph.maxDegree_le_of_forall_degree_le (graphOf A)
      (graphOf B).maxDegree hall
    omega
  · -- Alice's degree at v exceeds Bob's maximum degree: only possible when n is even,
    -- and then Bob must own a star edge, which the mirrored degrees forbid.
    have hge : (graphOf B).maxDegree + 1 ≤ (graphOf A).degree v := by omega
    have hz0 := F3 ⟨0, hn0⟩
    have h1 := hdegb ⟨0, hn0⟩
    have h2 := hdega ⟨0, hn0⟩
    have h2db : n ≤ 2 * (graphOf b).maxDegree := by omega
    have hEq : n = 2 * (graphOf b).maxDegree ∧
        (graphOf b).maxDegree = (graphOf B).maxDegree := by omega
    have hbEq : ∀ z : Fin n, (graphOf b).degree z = (graphOf b).maxDegree := by
      intro z
      have h3 := F3 z
      have h4 := hdega z
      have h5 := hdegb z
      omega
    have hdBv1 : 0 < (graphOf B).degree v := by omega
    have hcard' := degree_graphOf B v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ B)).card from
        by omega)
    obtain ⟨-, hw1, hw2⟩ := Finset.mem_filter.mp hw
    obtain ⟨z0, hzw0⟩ := Fin.exists_succAbove_eq_iff.mpr hw1
    have h6 := deg_B_ge_deg_b_add_one v hb hzw0 hw2
    have h7 := hbEq z0
    have h8 := hdegB w
    omega

/-- If `v` is not full after Alice's star move, a free star edge for Bob exists. -/
theorem exists_free_vedge (v : Fin (n+1)) {A B : Finset (Sym2 (Fin (n+1)))}
    {e : Sym2 (Fin (n+1))} (hve : v ∈ e)
    (hlt : (graphOf A).degree v + 1 + (graphOf B).degree v < n) :
    ∃ w : Fin (n+1), w ≠ v ∧ s(v, w) ∈ boardEdges (n+1) \ (A ∪ {e} ∪ B) := by
  by_contra hcon
  obtain ⟨w0, hw0e⟩ : ∃ w0, s(v, w0) = e := by
    obtain ⟨p, q, hpq⟩ := sym2_eq_pair e
    have hmem : v ∈ s(p, q) := by rw [← hpq]; exact hve
    rcases Sym2.mem_iff.mp hmem with hv1 | hv1
    · subst hv1
      exact ⟨q, hpq.symm⟩
    · subst hv1
      exact ⟨p, by rw [Sym2.eq_swap]; exact hpq.symm⟩
  have hclaim : ∀ w : Fin (n+1), w ≠ v → s(v, w) ∈ A ∪ {e} ∪ B := by
    intro w hw
    have hbe : s(v, w) ∈ boardEdges (n+1) := mem_boardEdges_iff.mpr ⟨v, w, Ne.symm hw, rfl⟩
    by_contra hc
    exact hcon ⟨w, hw, Finset.mem_sdiff.mpr ⟨hbe, hc⟩⟩
  set WA := Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ A) with hWAdef
  set WB := Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ B) with hWBdef
  have hdA : WA.card = (graphOf A).degree v := (degree_graphOf A v).symm
  have hdB : WB.card = (graphOf B).degree v := (degree_graphOf B v).symm
  have hWsub : Finset.univ.filter (fun u : Fin (n+1) => u ≠ v) ⊆ WA ∪ insert w0 WB := by
    intro u hu
    obtain ⟨-, hu1⟩ := Finset.mem_filter.mp hu
    rcases Finset.mem_union.mp (hclaim u hu1) with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1' | h1'
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu1, h1'⟩⟩)
      · have hu2 : s(v, u) = e := Finset.mem_singleton.mp h1'
        rcases Sym2.eq_iff.mp (hu2.trans hw0e.symm) with ⟨-, hu3⟩ | ⟨-, hu4⟩
        · refine Finset.mem_union_right _ ?_
          rw [hu3]
          exact Finset.mem_insert_self w0 WB
        · exact (hu1 hu4).elim
    · exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu1, h1⟩⟩))
  have hcard := Finset.card_le_card hWsub
  have h1 : (WA ∪ insert w0 WB).card ≤ WA.card + 1 + WB.card := by
    have h2 := Finset.card_union_le WA (insert w0 WB)
    have h3 := Finset.card_insert_le w0 WB
    omega
  have hWcard : (Finset.univ.filter (fun u : Fin (n+1) => u ≠ v)).card = n := by
    rw [show Finset.univ.filter (fun u : Fin (n+1) => u ≠ v) = Finset.univ.erase v from by
      ext u; simp [Finset.mem_filter, Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  omega

/-- An edge of `K_{n+1}` containing `v` is `s(v, w)` with `w ≠ v`. -/
theorem vedge_exists (v : Fin (n+1)) {g : Sym2 (Fin (n+1))} (hg : g ∈ boardEdges (n+1))
    (hvg : v ∈ g) : ∃ w : Fin (n+1), w ≠ v ∧ g = s(v, w) := by
  obtain ⟨p, q, hpq0, rfl⟩ := mem_boardEdges_iff.mp hg
  rcases Sym2.mem_iff.mp hvg with hv1 | hv1
  · exact ⟨q, fun h0 => (hpq0 (hv1.symm.trans h0.symm)).elim, by rw [hv1]⟩
  · refine ⟨p, fun h0 => (hpq0 (h0.trans hv1)).elim, ?_⟩
    rw [hv1]
    exact Sym2.eq_swap

/-- A vertex degree in `K_{n+1}` is at most `n`. -/
theorem degree_v_le (v : Fin (n+1)) (S : Finset (Sym2 (Fin (n+1)))) :
    (graphOf S).degree v ≤ n := by
  have hsub : Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ S) ⊆
      Finset.univ.filter (fun u : Fin (n+1) => u ≠ v) := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [show Finset.univ.filter (fun u : Fin (n+1) => u ≠ v) = Finset.univ.erase v from by
    ext u; simp [Finset.mem_filter, Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  rw [degree_graphOf]
  omega

/-- Adding a fresh star edge at `v` raises the degree at `v` by exactly one. -/
theorem degree_v_union_singleton (v w : Fin (n+1)) (hw : w ≠ v)
    {S : Finset (Sym2 (Fin (n+1)))} (hg : s(v, w) ∉ S) :
    (graphOf (S ∪ {s(v, w)})).degree v = (graphOf S).degree v + 1 := by
  rw [degree_graphOf, degree_graphOf]
  have hfilter : Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ S ∪ {s(v, w)}) =
      Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ S) ∪ {w} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h1, h2 | h3⟩
      · exact Or.inl ⟨h1, h2⟩
      · rcases Sym2.eq_iff.mp h3 with ⟨-, hu3⟩ | ⟨-, hu4⟩
        · exact Or.inr hu3
        · exact absurd hu4 h1
    · rintro (⟨h1, h2⟩ | h3)
      · exact ⟨h1, Or.inl h2⟩
      · refine ⟨fun h0 => hw (h3.symm.trans h0), Or.inr ?_⟩
        rw [h3]
  have hwne : w ∉ Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ S) := by
    intro h0
    exact hg (Finset.mem_filter.mp h0).2.2
  rw [hfilter, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hwne),
    Finset.card_singleton]

/-- For disjoint edge sets the degrees at `v` add up. -/
theorem degree_v_union_disjoint (v : Fin (n+1)) {A B : Finset (Sym2 (Fin (n+1)))}
    (hdisj : Disjoint A B) :
    (graphOf (A ∪ B)).degree v = (graphOf A).degree v + (graphOf B).degree v := by
  rw [degree_graphOf, degree_graphOf, degree_graphOf]
  have hfilter : Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ A ∪ B) =
      Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ A) ∪
        Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ B) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2 | h3⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr h2⟩
  have hdisjF : Disjoint (Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ A))
      (Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ B)) :=
    Finset.disjoint_left.mpr fun u h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2.2
        (Finset.mem_filter.mp h2).2.2
  rw [hfilter, Finset.card_union_of_disjoint hdisjF]

/-- When the star at `v` is fully claimed by disjoint hands, no star edge is free. -/
theorem no_free_vedge_of_full (v : Fin (n+1)) {A B : Finset (Sym2 (Fin (n+1)))}
    (hdisj : Disjoint A B) (hfull : (graphOf A).degree v + (graphOf B).degree v = n)
    {g : Sym2 (Fin (n+1))} (hg : g ∈ boardEdges (n+1)) (hvg : v ∈ g) : g ∈ A ∪ B := by
  by_contra hcon
  obtain ⟨w, hw1, hw2⟩ := vedge_exists v hg hvg
  have hgS : s(v, w) ∉ A ∪ B := by
    intro hc
    rw [hw2] at hcon
    exact hcon hc
  have hdAB := degree_v_union_disjoint v hdisj
  have h1 := degree_v_union_singleton v w hw1 hgS
  rw [hdAB] at h1
  have h2 := degree_v_le v (A ∪ B ∪ {s(v, w)})
  omega

/-- A sub-edge (avoiding `v`) does not change the degree at `v`. -/
theorem degree_v_union_notv (v : Fin (n+1)) {g : Sym2 (Fin (n+1))} (hgv : v ∉ g)
    {S : Finset (Sym2 (Fin (n+1)))} :
    (graphOf (S ∪ {g})).degree v = (graphOf S).degree v := by
  rw [degree_graphOf, degree_graphOf]
  have hfilter : Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ S ∪ {g}) =
      Finset.univ.filter (fun u : Fin (n+1) => u ≠ v ∧ s(v, u) ∈ S) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h1, h2 | h3⟩
      · exact ⟨h1, h2⟩
      · exfalso
        have hv : v ∈ s(v, u) := Sym2.mem_iff.mpr (Or.inl rfl)
        rw [h3] at hv
        exact hgv hv
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inl h2⟩
  rw [hfilter]

end Extract1

/- ## The `K_{n+1}` master induction -/

section Master1s

variable {n : ℕ} (v : Fin (n+1))

/-- The star master induction.  At a real node with turn `τ` the virtual game has turn `!τ`:
real Bob drives the virtual first player on sub-edges, real Alice drives the virtual second
player on sub-edges, and star edges are absorbed by the degree invariant `hV1`/`hV2`. -/
theorem mt1s_aux (hn : 3 ≤ n) :
    ∀ r : ℕ, ∀ τ : Bool,
      ∀ {A B : Finset (Sym2 (Fin (n+1)))} {a b : Finset (Sym2 (Fin n))} {F : ℕ},
        (boardEdges (n+1) \ (A ∪ B)).card = r →
        (∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A) →
        (∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) →
        Disjoint A B → Disjoint a b →
        (boardEdges n \ (b ∪ a)).card = F →
        (graphOf A).degree v ≤ (graphOf B).degree v + 2 →
        ((graphOf A).degree v + (graphOf B).degree v < n →
          (graphOf A).degree v ≤ (graphOf B).degree v + 1) →
        FirstWins n 1 1 (winS n) F (!τ) b a →
        FirstWins (n+1) 1 1 (winS (n+1)) r τ A B → False := by
  have hn0 : 0 < n := by omega
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro τ A B a b F hfree ha hb hdisj hdisjv hF hV1 hV2 hvirt hreal
    by_cases hr0 : r = 0
    · -- The real board is exhausted: terminal contradiction.
      have hf : boardEdges (n+1) \ (A ∪ B) = ∅ := by
        rw [hr0] at hfree
        exact Finset.card_eq_zero.mp hfree
      exact extract1s v hn ha hb hf hdisj hdisjv hV1 hvirt
        ((firstwins_free_empty hf).mp hreal)
    · obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+1) \ (A ∪ B) ≠ ∅ := by
        intro h0
        rw [h0, Finset.card_empty] at hfree
        omega
      rw [if_neg hne] at hreal
      cases τ with
      | false =>
        rcases Finset.eq_empty_or_nonempty (boardEdges n \ (b ∪ a)) with hv0 | hvne
        · -- Virtual board done: Bob takes a free star edge.
          have hF0 : F = 0 := by rw [← hF, hv0, Finset.card_empty]
          rw [hF0] at hvirt
          obtain ⟨eB, heB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hvB : v ∈ eB := star_forced v ha hb hv0 heB
          have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B ∪ {eB} := ha_star v hb hvB
          have heBfree : eB ∉ A ∪ B := fun hc => (Finset.mem_sdiff.mp heB).2 hc
          have heBnA : eB ∉ A := fun hc => heBfree (Finset.mem_union.mpr (Or.inl hc))
          have hdisj' : Disjoint A (B ∪ {eB}) :=
            Finset.disjoint_union_right.mpr
              ⟨hdisj, Finset.disjoint_singleton_right.mpr heBnA⟩
          have hfree' : (boardEdges (n+1) \ (A ∪ (B ∪ {eB}))).card = j := by
            rw [free_right_card heB]
            omega
          obtain ⟨wB, hwB1, hwB2⟩ := vedge_exists v (Finset.mem_sdiff.mp heB).1 hvB
          have hdegB' : (graphOf (B ∪ {eB})).degree v = (graphOf B).degree v + 1 := by
            rw [hwB2]
            exact degree_v_union_singleton v wB hwB1
              (fun hc => heBfree (by rw [hwB2]; exact Finset.mem_union.mpr (Or.inr hc)))
          have hV1' : (graphOf A).degree v ≤ (graphOf (B ∪ {eB})).degree v + 2 := by
            rw [hdegB']
            omega
          have hV2' : (graphOf A).degree v + (graphOf (B ∪ {eB})).degree v < n →
              (graphOf A).degree v ≤ (graphOf (B ∪ {eB})).degree v + 1 := by
            intro hsum
            rw [hdegB'] at hsum ⊢
            have hlt := hV2 (by omega)
            omega
          have hF0' : (boardEdges n \ (b ∪ a)).card = 0 := by rw [hF]; exact hF0
          have hvirt' : FirstWins n 1 1 (winS n) 0 false b a := hvirt
          exact ih j (by omega) true hfree' ha hb' hdisj' hdisjv hF0' hV1' hV2' hvirt'
            (hreal {eB} (Finset.singleton_subset_iff.mpr heB)
              (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
        · -- Virtual board alive: the virtual first player answers through the sub-board.
          have hFpos : 0 < F := by
            rw [← hF]
            exact Finset.card_pos.mpr hvne
          obtain ⟨t, ht1, hvirt1⟩ := red_ply hFpos (Finset.nonempty_iff_ne_empty.mp hvne) hvirt
          have htb : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht1).1
          have heB : up1 v t ∈ boardEdges (n+1) \ (A ∪ B) := by
            refine Finset.mem_sdiff.mpr ⟨up1_mem_board v htb, fun hc => ?_⟩
            rcases Finset.mem_union.mp hc with h1 | h1
            · exact (Finset.mem_sdiff.mp ht1).2
                (Finset.mem_union.mpr (Or.inr ((ha t htb).mpr h1)))
            · exact (Finset.mem_sdiff.mp ht1).2
                (Finset.mem_union.mpr (Or.inl ((hb t htb).mpr h1)))
          have hb' : ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up1 v x ∈ B ∪ {up1 v t} :=
            hb_union v htb hb
          have hfree' : (boardEdges (n+1) \ (A ∪ (B ∪ {up1 v t}))).card = j := by
            rw [free_right_card heB]
            omega
          have hF' : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1 := by
            rw [free_left_card ht1]
            omega
          have hdisj' : Disjoint A (B ∪ {up1 v t}) :=
            Finset.disjoint_union_right.mpr ⟨hdisj, Finset.disjoint_singleton_right.mpr
              (fun hc => (Finset.mem_sdiff.mp heB).2 (Finset.mem_union.mpr (Or.inl hc)))⟩
          have hvnot : v ∉ up1 v t := by
            intro hc
            obtain ⟨w, -, hw2⟩ := vedge_exists v (up1_mem_board v htb) hc
            exact up1_ne_v v hw2
          have hdegB2 : (graphOf (B ∪ {up1 v t})).degree v = (graphOf B).degree v :=
            degree_v_union_notv v hvnot
          have hV1' : (graphOf A).degree v ≤ (graphOf (B ∪ {up1 v t})).degree v + 2 := by
            rw [hdegB2]
            exact hV1
          have hV2' : (graphOf A).degree v + (graphOf (B ∪ {up1 v t})).degree v < n →
              (graphOf A).degree v ≤ (graphOf (B ∪ {up1 v t})).degree v + 1 := by
            intro hsum
            rw [hdegB2] at hsum ⊢
            exact hV2 hsum
          have hdisjv' : Disjoint a (b ∪ {t}) :=
            Finset.disjoint_union_right.mpr ⟨hdisjv, Finset.disjoint_singleton_right.mpr
              (fun hc => (Finset.mem_sdiff.mp ht1).2 (Finset.mem_union.mpr (Or.inr hc)))⟩
          exact ih j (by omega) true hfree' ha hb' hdisj' hdisjv' hF' hV1' hV2' hvirt1
            (hreal {up1 v t} (Finset.singleton_subset_iff.mpr heB)
              (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
      | true =>
        rw [if_pos rfl] at hreal
        obtain ⟨S, hS1, hS2, hS3⟩ := hreal
        have hcard1 : S.card = 1 := move_card (by omega) hS2
        obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
        have he : e ∈ boardEdges (n+1) \ (A ∪ B) := hS1 (Finset.mem_singleton.mpr rfl)
        obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
        by_cases hve : v ∈ e
        · -- Alice plays a star edge.
          obtain ⟨w0, hw01, hw02⟩ := vedge_exists v he1 hve
          have heA : e ∉ A := fun hc => he2 (Finset.mem_union.mpr (Or.inl hc))
          have heB : e ∉ B := fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))
          have hdegA1 : (graphOf (A ∪ {e})).degree v = (graphOf A).degree v + 1 := by
            rw [hw02]
            exact degree_v_union_singleton v w0 hw01
              (fun hc => heA (by rw [hw02]; exact hc))
          have hfree1 : (boardEdges (n+1) \ (A ∪ {e} ∪ B)).card = j := by
            rw [free_left_card he]
            omega
          have hdisj1 : Disjoint (A ∪ {e}) B :=
            Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr heB⟩
          by_cases hlt : (graphOf A).degree v + 1 + (graphOf B).degree v < n
          · -- A free star edge remains: Bob answers with one; two-ply unroll.
            obtain ⟨m, hm1, hm2⟩ := exists_free_vedge v hve hlt
            have hvm : v ∈ s(v, m) := Sym2.mem_iff.mpr (Or.inl rfl)
            have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B ∪ {s(v, m)} :=
              ha_star v hb hvm
            have hj1 : 1 ≤ j := by
              have hc : 0 < (boardEdges (n+1) \ (A ∪ {e} ∪ B)).card :=
                Finset.card_pos.mpr ⟨s(v, m), hm2⟩
              omega
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            have hne1 : boardEdges (n+1) \ (A ∪ {e} ∪ B) ≠ ∅ :=
              Finset.nonempty_iff_ne_empty.mp ⟨s(v, m), hm2⟩
            rw [firstwins_succ] at hS3
            rw [if_neg hne1] at hS3
            have hchild := hS3 {s(v, m)} (Finset.singleton_subset_iff.mpr hm2)
              (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)])
            have heM : s(v, m) ∉ B := fun hc =>
              (Finset.mem_sdiff.mp hm2).2 (Finset.mem_union.mpr (Or.inr hc))
            have heM2 : s(v, m) ∉ A ∪ {e} := fun hc =>
              (Finset.mem_sdiff.mp hm2).2 (Finset.mem_union.mpr (Or.inl hc))
            have hdegB1 : (graphOf (B ∪ {s(v, m)})).degree v = (graphOf B).degree v + 1 :=
              degree_v_union_singleton v m hm1 heM
            have hV1' : (graphOf (A ∪ {e})).degree v ≤
                (graphOf (B ∪ {s(v, m)})).degree v + 2 := by
              rw [hdegA1, hdegB1]
              omega
            have hV2' : (graphOf (A ∪ {e})).degree v +
                (graphOf (B ∪ {s(v, m)})).degree v < n →
                (graphOf (A ∪ {e})).degree v ≤ (graphOf (B ∪ {s(v, m)})).degree v + 1 := by
              intro hsum
              rw [hdegA1, hdegB1] at hsum ⊢
              have hlt2 := hV2 (by omega)
              omega
            have hfree2 : (boardEdges (n+1) \ ((A ∪ {e}) ∪ (B ∪ {s(v, m)}))).card = i := by
              rw [free_right_card hm2]
              omega
            have hdisj2 : Disjoint (A ∪ {e}) (B ∪ {s(v, m)}) :=
              Finset.disjoint_union_right.mpr
                ⟨hdisj1, Finset.disjoint_singleton_right.mpr heM2⟩
            have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A ∪ {e} := ha_star v ha hve
            exact ih i (by omega) true hfree2 ha' hb' hdisj2 hdisjv hF hV1' hV2' hvirt hchild
          · -- The star at `v` is full after Alice's move: she passes, Bob answers below.
            have hfull : (graphOf (A ∪ {e})).degree v + (graphOf B).degree v = n := by
              have hle := degree_v_le v ((A ∪ {e}) ∪ B)
              rw [degree_v_union_disjoint v hdisj1] at hle
              omega
            have hfull' : (graphOf A).degree v + (graphOf B).degree v < n := by omega
            have hvirt' : FirstWins n 1 1 (winS n) F true b a :=
              flip (winS n) winS_mono₁ winS_mono₂ hF hvirt
            by_cases hfree1e : boardEdges (n+1) \ (A ∪ {e} ∪ B) = ∅
            · -- The real board is exhausted after Alice's move.
              have hreal1 : winS (n+1) (A ∪ {e}) B :=
                (firstwins_free_empty hfree1e).mp hS3
              exact extract1s v hn (ha_star v ha hve) hb hfree1e hdisj1 hdisjv
                (by rw [hdegA1]; have hlt2 := hV2 hfull'; omega) hvirt' hreal1
            · -- Bob answers through the sub-board; the virtual first player moves.
              obtain ⟨eB, heB0⟩ := Finset.nonempty_iff_ne_empty.mpr hfree1e
              have hj1 : 1 ≤ j := by
                have hc : 0 < (boardEdges (n+1) \ (A ∪ {e} ∪ B)).card :=
                  Finset.card_pos.mpr ⟨eB, heB0⟩
                omega
              obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
              have hvne : boardEdges n \ (b ∪ a) ≠ ∅ := by
                by_contra hc0
                have hvB : v ∈ eB := star_forced v (ha_star v ha hve) hb hc0 heB0
                exact absurd (no_free_vedge_of_full v hdisj1 hfull
                  (Finset.mem_sdiff.mp heB0).1 hvB) (Finset.mem_sdiff.mp heB0).2
              have hFpos : 0 < F := by
                rw [← hF]
                exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hvne)
              have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A ∪ {e} := ha_star v ha hve
              obtain ⟨t, ht1, hvirt1⟩ := red_ply hFpos hvne hvirt'
              have htb : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht1).1
              have heT : up1 v t ∈ boardEdges (n+1) \ (A ∪ {e} ∪ B) := by
                refine Finset.mem_sdiff.mpr ⟨up1_mem_board v htb, fun hc => ?_⟩
                rcases Finset.mem_union.mp hc with h1 | h1
                · exact (Finset.mem_sdiff.mp ht1).2
                    (Finset.mem_union.mpr (Or.inr ((ha' t htb).mpr h1)))
                · exact (Finset.mem_sdiff.mp ht1).2
                    (Finset.mem_union.mpr (Or.inl ((hb t htb).mpr h1)))
              have hb' : ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up1 v x ∈ B ∪ {up1 v t} :=
                hb_union v htb hb
              have hvnot : v ∉ up1 v t := by
                intro hc
                obtain ⟨w, -, hw2⟩ := vedge_exists v (up1_mem_board v htb) hc
                exact up1_ne_v v hw2
              have hdegB2 : (graphOf (B ∪ {up1 v t})).degree v = (graphOf B).degree v :=
                degree_v_union_notv v hvnot
              have hfree2 : (boardEdges (n+1) \ ((A ∪ {e}) ∪ (B ∪ {up1 v t}))).card = i := by
                rw [free_right_card heT]
                omega
              have hF'' : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1 := by
                rw [free_left_card ht1]
                omega
              have hdisj2 : Disjoint (A ∪ {e}) (B ∪ {up1 v t}) :=
                Finset.disjoint_union_right.mpr ⟨hdisj1, Finset.disjoint_singleton_right.mpr
                  (fun hc => (Finset.mem_sdiff.mp heT).2 (Finset.mem_union.mpr (Or.inl hc)))⟩
              have hV1' : (graphOf (A ∪ {e})).degree v ≤
                  (graphOf (B ∪ {up1 v t})).degree v + 2 := by
                rw [hdegB2]
                have hlt2 := hV2 hfull'
                omega
              have hV2' : (graphOf (A ∪ {e})).degree v +
                  (graphOf (B ∪ {up1 v t})).degree v < n →
                  (graphOf (A ∪ {e})).degree v ≤ (graphOf (B ∪ {up1 v t})).degree v + 1 := by
                intro hsum
                rw [hdegB2] at hsum
                omega
              have hdisjv' : Disjoint a (b ∪ {t}) :=
                Finset.disjoint_union_right.mpr ⟨hdisjv, Finset.disjoint_singleton_right.mpr
                  (fun hc => (Finset.mem_sdiff.mp ht1).2 (Finset.mem_union.mpr (Or.inr hc)))⟩
              rw [firstwins_succ] at hS3
              rw [if_neg hfree1e] at hS3
              exact ih i (by omega) true hfree2 ha' hb' hdisj2 hdisjv' hF'' hV1' hV2' hvirt1
                (hS3 {up1 v t} (Finset.singleton_subset_iff.mpr heT)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
        · -- Alice plays a sub-edge: the virtual second player claims its preimage.
          obtain ⟨u, hu1, hu2⟩ := sub_of_not_v v he1 hve
          have huF : u ∈ boardEdges n \ (b ∪ a) := by
            refine Finset.mem_sdiff.mpr ⟨hu1, fun hc => ?_⟩
            rcases Finset.mem_union.mp hc with h1 | h1
            · exact he2 (by rw [← hu2]; exact Finset.mem_union.mpr (Or.inr ((hb u hu1).mp h1)))
            · exact he2 (by rw [← hu2]; exact Finset.mem_union.mpr (Or.inl ((ha u hu1).mp h1)))
          have hne0 : boardEdges n \ (b ∪ a) ≠ ∅ := by
            intro h0
            rw [h0] at huF
            exact Finset.notMem_empty u huF
          have hFpos : 0 < F := by
            rw [← hF]
            exact Finset.card_pos.mpr ⟨u, huF⟩
          have hvirt1 : FirstWins n 1 1 (winS n) (F - 1) true b (a ∪ {u}) :=
            blue_ply hFpos hne0 huF hvirt
          have ha' : ∀ x ∈ boardEdges n, x ∈ a ∪ {u} ↔ up1 v x ∈ A ∪ {e} := by
            intro x hx
            rw [← hu2]
            exact hb_union v hu1 ha x hx
          have hfree' : (boardEdges (n+1) \ (A ∪ {e} ∪ B)).card = j := by
            rw [free_left_card he]
            omega
          have hF' : (boardEdges n \ (b ∪ (a ∪ {u}))).card = F - 1 := by
            rw [free_right_card huF]
            omega
          have hdisj' : Disjoint (A ∪ {e}) B :=
            Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr
              (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))⟩
          have hdisjv' : Disjoint (a ∪ {u}) b :=
            Finset.disjoint_union_left.mpr ⟨hdisjv, Finset.disjoint_singleton_left.mpr
              (fun hc => (Finset.mem_sdiff.mp huF).2 (Finset.mem_union.mpr (Or.inl hc)))⟩
          have hdegA0 : (graphOf (A ∪ {e})).degree v = (graphOf A).degree v :=
            degree_v_union_notv v hve
          have hV1' : (graphOf (A ∪ {e})).degree v ≤ (graphOf B).degree v + 2 := by
            rw [hdegA0]
            exact hV1
          have hV2' : (graphOf (A ∪ {e})).degree v + (graphOf B).degree v < n →
              (graphOf (A ∪ {e})).degree v ≤ (graphOf B).degree v + 1 := by
            intro hsum
            rw [hdegA0] at hsum ⊢
            exact hV2 hsum
          exact ih j (by omega) false hfree' ha' hb hdisj' hdisjv' hF' hV1' hV2' hvirt1
            hS3

end Master1s

/- ## The `K_{n+1}` assembly -/

/-- If Alice wins the degree game on `K_n` for some `n ≥ 3`, she does not win on `K_{n+1}`:
after her first move we pick a vertex `v` on it, and Bob plays Alice's winning strategy as the
first player on the `K_n` sub-board avoiding `v` (`mt1s_aux`), answering Alice's edges at `v`
with further edges at `v`. -/
theorem not_star_succ1 {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n+1) := by
  intro hNW
  rw [alicewins_star_unfold] at h hNW
  rcases Finset.eq_empty_or_nonempty (boardEdges (n+1)) with hbe | hne0
  · rw [hbe, Finset.card_empty] at hNW
    have hfree' : boardEdges (n+1) \ (∅ ∪ ∅) = ∅ := by rw [hbe]; simp
    exact Nat.lt_irrefl _ ((firstwins_free_empty hfree').mp hNW)
  · have hpos : 0 < (boardEdges (n+1)).card := Finset.card_pos.mpr hne0
    obtain ⟨j, hj⟩ : ∃ j, (boardEdges (n+1)).card = j + 1 :=
      ⟨(boardEdges (n+1)).card - 1, by omega⟩
    rw [hj, firstwins_succ, Finset.union_empty, Finset.sdiff_empty,
      if_neg (Finset.nonempty_iff_ne_empty.mp hne0), if_pos rfl] at hNW
    obtain ⟨S, hS1, hS2, hS3⟩ := hNW
    have hcard1 : S.card = 1 := move_card hpos hS2
    obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    have ha₀b : a₀ ∈ boardEdges (n+1) := hS1 (Finset.mem_singleton.mpr rfl)
    obtain ⟨x, y, hxy, ha₀⟩ := mem_boardEdges_iff.mp ha₀b
    subst ha₀
    rw [Finset.empty_union] at hS3
    -- the degree of Alice's first edge at `x`, and Bob's degree there
    have hdegB0 : (graphOf (∅ : Finset (Sym2 (Fin (n+1))))).degree x = 0 := by
      rw [degree_graphOf]
      have hempty : Finset.univ.filter
          (fun u : Fin (n+1) => u ≠ x ∧ s(x, u) ∈ (∅ : Finset (Sym2 (Fin (n+1))))) = ∅ := by
        ext u
        simp
      rw [hempty, Finset.card_empty]
    have hdegA0 : (graphOf ({s(x, y)} : Finset (Sym2 (Fin (n+1))))).degree x = 1 := by
      rw [degree_graphOf]
      have hset : Finset.univ.filter
          (fun u : Fin (n+1) => u ≠ x ∧ s(x, u) ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+1))))) =
          {y} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hu1, hu2⟩
          rcases Sym2.eq_iff.mp hu2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · exact absurd h1 hxy
        · intro hu
          rw [hu]
          exact ⟨fun hc => hxy hc.symm, rfl⟩
      rw [hset, Finset.card_singleton]
    have ha0' : ∀ z ∈ boardEdges n,
        (z ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up1 x z ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+1))))) := by
      intro z _
      refine ⟨fun hc => absurd hc (Finset.notMem_empty z), fun hc => ?_⟩
      rw [Finset.mem_singleton] at hc
      exact absurd hc (up1_ne_v x)
    have hb0' : ∀ z ∈ boardEdges n,
        (z ∈ (∅ : Finset (Sym2 (Fin n))) ↔ up1 x z ∈ (∅ : Finset (Sym2 (Fin (n+1))))) :=
      fun z _ => ⟨fun hc => absurd hc (Finset.notMem_empty z),
        fun hc => absurd hc (Finset.notMem_empty (up1 x z))⟩
    have hF0 : (boardEdges n \ (∅ ∪ ∅)).card = (boardEdges n).card := by
      rw [Finset.union_empty, Finset.sdiff_empty]
    have hfree0 : (boardEdges (n+1) \ ({s(x, y)} ∪ ∅)).card = j := by
      rw [Finset.union_empty,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀b),
        Finset.card_singleton]
      omega
    exact mt1s_aux x hn j false hfree0 ha0' hb0'
      (Finset.disjoint_singleton_left.mpr fun hc => Finset.notMem_empty _ hc)
      (Finset.disjoint_left.mpr fun u h1 _ => Finset.notMem_empty _ h1)
      hF0 (by have h1 := hdegA0; have h2 := hdegB0; omega)
      (by intro _; have h1 := hdegA0; have h2 := hdegB0; omega) h hS3

/- ## Degree bookkeeping for the `K_{n+2}` sub-board -/

section Deg2s

variable {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1))

/-- A sub-board degree is bounded by the corresponding lifted real degree. -/
theorem deg2_b_le_deg_B {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+2)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B) (z : Fin n) :
    (graphOf b).degree z ≤ (graphOf B).degree (emb2 p q' z) := by
  rw [degree_graphOf b z, degree_graphOf B (emb2 p q' z)]
  have hc : (Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).card =
      ((Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ b)).image (emb2 p q')).card :=
    (Finset.card_image_of_injective _ (emb2_inj p q')).symm
  refine hc.trans_le (Finset.card_le_card ?_)
  rw [Finset.image_subset_iff]
  intro u hu
  obtain ⟨-, huz, hub⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcon => huz (emb2_inj p q' hcon), ?_⟩
  have hbd : s(z, u) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z, u, Ne.symm huz, rfl⟩
  have hmem : up2 p q' (s(z, u)) ∈ B := (hb _ hbd).mp hub
  simpa only [up2, Sym2.map_mk] using hmem

/-- If Bob owns a star edge `s(u, emb2 p q' z)` with `u` one of the two special vertices,
his real degree at `emb2 p q' z` exceeds the mirrored sub-board degree by one. -/
theorem deg2_B_ge_aux {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+2)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B)
    {u : Fin (n+2)} (hu : ∀ w : Fin n, emb2 p q' w ≠ u)
    {z : Fin n} (hstar : s(u, emb2 p q' z) ∈ B) :
    (graphOf b).degree z + 1 ≤ (graphOf B).degree (emb2 p q' z) := by
  rw [degree_graphOf B (emb2 p q' z), degree_graphOf b z]
  have hune : u ≠ emb2 p q' z := (hu z).symm
  have humem : u ∈ Finset.univ.filter
      (fun w : Fin (n+2) => w ≠ emb2 p q' z ∧ s(emb2 p q' z, w) ∈ B) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hune, ?_⟩
    rw [Sym2.eq_swap]
    exact hstar
  have himg : (Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).image (emb2 p q') ⊆
      Finset.univ.filter (fun w : Fin (n+2) => w ≠ emb2 p q' z ∧ s(emb2 p q' z, w) ∈ B) := by
    rw [Finset.image_subset_iff]
    intro w hw
    obtain ⟨-, hwz, hwb⟩ := Finset.mem_filter.mp hw
    have hbd : s(z, w) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z, w, Ne.symm hwz, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcon => hwz (emb2_inj p q' hcon), ?_⟩
    · have hmem : up2 p q' (s(z, w)) ∈ B := (hb _ hbd).mp hwb
      simpa only [up2, Sym2.map_mk] using hmem
  have hvnot : u ∉ (Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).image
      (emb2 p q') := fun h => by
    obtain ⟨w, -, hw2⟩ := Finset.mem_image.mp h
    exact hu w hw2
  have hc1 : ((Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).image
      (emb2 p q')).card = (Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).card :=
    Finset.card_image_of_injective _ (emb2_inj p q')
  calc (Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).card + 1
      = ((Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).image
          (emb2 p q')).card + 1 := by rw [hc1]
    _ = (insert u ((Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ b)).image
          (emb2 p q'))).card := by
        rw [Finset.card_insert_of_notMem hvnot]
    _ ≤ (Finset.univ.filter (fun w : Fin (n+2) => w ≠ emb2 p q' z ∧
          s(emb2 p q' z, w) ∈ B)).card := by
        refine Finset.card_le_card ?_
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact humem
        · exact himg hx'

/-- If Bob owns at least one of the two star edges at `emb2 p q' z`, his real degree there
exceeds the mirrored sub-board degree by one. -/
theorem deg2_B_ge_deg_b_add_one {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+2)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B)
    {z : Fin n} (hB : X2 p q' z ∈ B ∨ Y2 p q' z ∈ B) :
    (graphOf b).degree z + 1 ≤ (graphOf B).degree (emb2 p q' z) := by
  rcases hB with h | h
  · exact deg2_B_ge_aux p q' hb (fun w hc => emb2_ne_p p q' w hc) h
  · exact deg2_B_ge_aux p q' hb (fun w hc => emb2_ne_q2 p q' w hc) h

/-- A real degree at `emb2 p q' z` is at most the mirrored sub-board degree plus two
(the two star edges at `emb2 p q' z`). -/
theorem deg2_A_le_deg_a_add_two (hn0 : 0 < n) {a : Finset (Sym2 (Fin n))}
    {A : Finset (Sym2 (Fin (n+2)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A)
    (z : Fin n) :
    (graphOf A).degree (emb2 p q' z) ≤ (graphOf a).degree z + 2 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hgu : ∀ u : Fin (n+2), u ≠ p → u ≠ q2 p q' →
      emb2 p q' (Function.invFun (emb2 p q') u) = u := by
    intro u hp hq
    obtain ⟨w, hw⟩ : ∃ w : Fin (n+1), p.succAbove w = u := Fin.exists_succAbove_eq_iff.mpr hp
    have hw' : w ≠ q' := by intro h0; rw [h0] at hw; exact hq hw.symm
    obtain ⟨g, hg⟩ : ∃ g : Fin n, q'.succAbove g = w := Fin.exists_succAbove_eq_iff.mpr hw'
    have heq : emb2 p q' g = u := by
      show p.succAbove (q'.succAbove g) = u
      rw [hg, hw]
    have h1 : emb2 p q' (Function.invFun (emb2 p q') u)
        = emb2 p q' (Function.invFun (emb2 p q') (emb2 p q' g)) := by rw [heq]
    rw [h1, Function.leftInverse_invFun (emb2_inj p q') g]
    exact heq
  rw [degree_graphOf A (emb2 p q' z), degree_graphOf a z]
  set hF : Finset (Fin (n+2)) :=
    Finset.univ.filter (fun u : Fin (n+2) => u ≠ emb2 p q' z ∧ s(emb2 p q' z, u) ∈ A) with hFdef
  set hS : Finset (Fin n) :=
    Finset.univ.filter (fun u : Fin n => u ≠ z ∧ s(z, u) ∈ a) with hSdef
  -- after erasing `p` and `q2 p q'`, the remaining neighbors mirror into the sub-board
  have hsub : ((hF.erase (q2 p q')).erase p).image (Function.invFun (emb2 p q')) ⊆ hS := by
    rw [Finset.image_subset_iff]
    intro u hu
    obtain ⟨hup, huNA⟩ := Finset.mem_erase.mp hu
    obtain ⟨huq2, huF⟩ := Finset.mem_erase.mp huNA
    obtain ⟨-, huw, huA⟩ := Finset.mem_filter.mp huF
    have heq : emb2 p q' (Function.invFun (emb2 p q') u) = u := hgu u hup huq2
    have hgz : Function.invFun (emb2 p q') u ≠ z := by
      intro h0
      rw [h0] at heq
      exact huw heq.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz, ?_⟩
    have hbd : s(z, Function.invFun (emb2 p q') u) ∈ boardEdges n :=
      mem_boardEdges_iff.mpr ⟨z, Function.invFun (emb2 p q') u, Ne.symm hgz, rfl⟩
    have hup2 : up2 p q' (s(z, Function.invFun (emb2 p q') u)) = s(emb2 p q' z, u) := by
      simp only [up2, Sym2.map_mk, heq]
    have hmem : up2 p q' (s(z, Function.invFun (emb2 p q') u)) ∈ A := by rw [hup2]; exact huA
    exact (ha _ hbd).mpr hmem
  have hinj : (((hF.erase (q2 p q')).erase p).image (Function.invFun (emb2 p q'))).card =
      ((hF.erase (q2 p q')).erase p).card := by
    refine Finset.card_image_of_injOn ?_
    intro u hu u' hu' h0
    obtain ⟨hup, huNA⟩ := Finset.mem_erase.mp hu
    obtain ⟨huq2, -⟩ := Finset.mem_erase.mp huNA
    obtain ⟨hup', huNA'⟩ := Finset.mem_erase.mp hu'
    obtain ⟨huq2', -⟩ := Finset.mem_erase.mp huNA'
    exact (hgu u hup huq2).symm.trans <| (congrArg (emb2 p q') h0).trans (hgu u' hup' huq2')
  have hcard1 := Finset.card_le_card hsub
  rw [hinj] at hcard1
  have lower : ∀ (s : Finset (Fin (n+2))) (a : Fin (n+2)), s.card ≤ (s.erase a).card + 1 := by
    intro s a
    by_cases h : a ∈ s
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have e1 := lower hF (q2 p q')
  have e2 := lower (hF.erase (q2 p q')) p
  omega

end Deg2s

/- ## Terminal degree decomposition for the `K_{n+2}` sub-board -/

section Deg2t

variable {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1))

/-- The real degree of an embedded vertex is the mirrored sub-board degree plus
the number of its two star edges owned by the same side. -/
theorem deg2_decomp {s : Finset (Sym2 (Fin n))} {S : Finset (Sym2 (Fin (n+2)))}
    (hs : ∀ x ∈ boardEdges n, x ∈ s ↔ up2 p q' x ∈ S)
    (z : Fin n) :
    (graphOf S).degree (emb2 p q' z) =
      (graphOf s).degree z + (if X2 p q' z ∈ S then 1 else 0)
        + (if Y2 p q' z ∈ S then 1 else 0) := by
  rw [degree_graphOf S (emb2 p q' z), degree_graphOf s z]
  set T : Finset (Fin n) :=
    Finset.univ.filter (fun w : Fin n => w ≠ z ∧ s(z, w) ∈ s) with Tdef
  set F : Finset (Fin (n+2)) :=
    Finset.univ.filter (fun u : Fin (n+2) => u ≠ emb2 p q' z ∧ s(emb2 p q' z, u) ∈ S) with Fdef
  have hswap1 : s(emb2 p q' z, p) = X2 p q' z := Sym2.eq_swap
  have hswap2 : s(emb2 p q' z, q2 p q') = Y2 p q' z := Sym2.eq_swap
  have hpe : p ∈ F ↔ X2 p q' z ∈ S := by
    constructor
    · intro h
      obtain ⟨-, -, hmem⟩ := Finset.mem_filter.mp h
      rw [hswap1] at hmem
      exact hmem
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb2_ne_p p q' z).symm, ?_⟩
      rw [hswap1]
      exact h
  have hqe : q2 p q' ∈ F ↔ Y2 p q' z ∈ S := by
    constructor
    · intro h
      obtain ⟨-, -, hmem⟩ := Finset.mem_filter.mp h
      rw [hswap2] at hmem
      exact hmem
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (emb2_ne_q2 p q' z).symm, ?_⟩
      rw [hswap2]
      exact h
  -- the non-star neighbours correspond exactly to the sub-board neighbourhood
  have hrest : (F.erase p).erase (q2 p q') = T.image (emb2 p q') := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu1, huNA⟩ := Finset.mem_erase.mp hu
      obtain ⟨hup, huF⟩ := Finset.mem_erase.mp huNA
      obtain ⟨-, huw, huA⟩ := Finset.mem_filter.mp huF
      obtain ⟨w, hw⟩ := emb2_range p q' hup hu1
      have hwz : w ≠ z := by
        intro h0
        rw [h0] at hw
        exact huw hw.symm
      have hsub : s(z, w) ∈ s := by
        have hbd : s(z, w) ∈ boardEdges n :=
          mem_boardEdges_iff.mpr ⟨z, w, Ne.symm hwz, rfl⟩
        have hmem : up2 p q' (s(z, w)) ∈ S := by
          have heq : up2 p q' (s(z, w)) = s(emb2 p q' z, u) := by
            simp only [up2, Sym2.map_mk, hw]
          rw [heq]
          exact huA
        exact (hs _ hbd).mpr hmem
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz, hsub⟩, hw⟩
    · intro hu
      obtain ⟨w, hwT, hw⟩ := Finset.mem_image.mp hu
      subst hw
      obtain ⟨-, hwz, hsub⟩ := Finset.mem_filter.mp hwT
      have hbd : s(z, w) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z, w, Ne.symm hwz, rfl⟩
      have hune : emb2 p q' w ≠ emb2 p q' z := by
        intro h0
        exact hwz (emb2_inj p q' h0)
      have hmem : s(emb2 p q' z, emb2 p q' w) ∈ S := by
        have heq : up2 p q' (s(z, w)) = s(emb2 p q' z, emb2 p q' w) := by
          simp only [up2, Sym2.map_mk]
        rw [← heq]
        exact (hs _ hbd).mp hsub
      refine Finset.mem_erase.mpr ⟨emb2_ne_q2 p q' w, Finset.mem_erase.mpr ⟨emb2_ne_p p q' w, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hune, hmem⟩
  have hcardT : (T.image (emb2 p q')).card = T.card :=
    Finset.card_image_of_injective _ (emb2_inj p q')
  have hq2p : q2 p q' ≠ p := (q2_ne_p p q').symm
  have c1 : (F.erase p).card + (if p ∈ F then 1 else 0) = F.card := by
    by_cases h : p ∈ F
    · have h1 : (if p ∈ F then 1 else 0 : ℕ) = 1 := if_pos h
      have h2 : 0 < F.card := Finset.card_pos.mpr ⟨p, h⟩
      rw [h1, Finset.card_erase_of_mem h]
      omega
    · have h1 : (if p ∈ F then 1 else 0 : ℕ) = 0 := if_neg h
      rw [h1, Finset.erase_eq_of_notMem h]
      omega
  have c2 : ((F.erase p).erase (q2 p q')).card +
      (if q2 p q' ∈ (F.erase p) then 1 else 0) = (F.erase p).card := by
    by_cases h : q2 p q' ∈ (F.erase p)
    · have h1 : (if q2 p q' ∈ (F.erase p) then 1 else 0 : ℕ) = 1 := if_pos h
      have h2 : 0 < (F.erase p).card := Finset.card_pos.mpr ⟨q2 p q', h⟩
      rw [h1, Finset.card_erase_of_mem h]
      omega
    · have h1 : (if q2 p q' ∈ (F.erase p) then 1 else 0 : ℕ) = 0 := if_neg h
      rw [h1, Finset.erase_eq_of_notMem h]
      omega
  have hif : (if q2 p q' ∈ (F.erase p) then 1 else 0) =
      (if q2 p q' ∈ F then 1 else 0) := by
    by_cases h : q2 p q' ∈ F
    · rw [if_pos (Finset.mem_erase.mpr ⟨hq2p, h⟩), if_pos h]
    · rw [if_neg (fun hc => h (Finset.mem_erase.mp hc).2), if_neg h]
  have c2' : T.card + (if q2 p q' ∈ F then 1 else 0) = (F.erase p).card := by
    rw [hrest, hcardT, hif] at c2
    exact c2
  have hconv1 : (if p ∈ F then 1 else 0) = (if X2 p q' z ∈ S then 1 else 0) := by
    by_cases h : X2 p q' z ∈ S
    · rw [if_pos (hpe.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hpe.mp hc)), if_neg h]
  have hconv2 : (if q2 p q' ∈ F then 1 else 0) =
      (if Y2 p q' z ∈ S then 1 else 0) := by
    by_cases h : Y2 p q' z ∈ S
    · rw [if_pos (hqe.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hqe.mp hc)), if_neg h]
  rw [hconv1] at c1
  rw [hconv2] at c2'
  omega

end Deg2t

/- ## The `K_{n+2}` master induction

The invariant tuple of `mt2s_aux` follows the pairing strategy of the paper's proof of
Proposition 10: outside the two fixed sub-vertices `z1`, `z2` the star pairs `(X2 z, Y2 z)`
are split by the two sides (`hN1`/`hN2`), the extra pair `(p1, p2)` obeys `hE1`/`hE2`, and
while the virtual game is alive (`F > 0`) Bob only owns a star edge as a response to Alice's
partner edge (`hsafeN`, `hsafeN'`, `hsafeE1`, `hsafeE2`). -/

section Master2s

variable {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1))

/-- The degree of one of the two special endpoints of the embedding equals the number of
its star edges owned by `S`. -/
theorem degree_star_endpoint_eq {S : Finset (Sym2 (Fin (n+2)))} (u : Fin (n+2))
    (hu : u = p ∨ u = q2 p q') (hPQ : s(p, q2 p q') ∉ S) :
    (graphOf S).degree u =
      (Finset.univ.filter (fun z : Fin n => s(u, emb2 p q' z) ∈ S)).card := by
  rw [degree_graphOf]
  have hrange : Finset.univ.filter (fun w : Fin (n+2) => w ≠ u ∧ s(u, w) ∈ S) =
      (Finset.univ.filter (fun z : Fin n => s(u, emb2 p q' z) ∈ S)).image (emb2 p q') := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hwu, hwS⟩
      have hw1 : w ≠ p := by
        rcases hu with hUP | hUQ
        · rw [← hUP]
          exact hwu
        · intro h0
          rw [h0, hUQ, Sym2.eq_swap] at hwS
          exact hPQ hwS
      have hw2 : w ≠ q2 p q' := by
        rcases hu with hUP | hUQ
        · intro h0
          rw [h0, hUP] at hwS
          exact hPQ hwS
        · rw [← hUQ]
          exact hwu
      obtain ⟨z, hz⟩ := emb2_range p q' hw1 hw2
      exact ⟨z, by rw [hz]; exact hwS, hz⟩
    · rintro ⟨z, hz1, hz2⟩
      refine ⟨?_, ?_⟩
      · rw [← hz2]
        rcases hu with hUP | hUQ
        · rw [hUP]
          exact emb2_ne_p p q' z
        · rw [hUQ]
          exact emb2_ne_q2 p q' z
      · rw [← hz2]
        exact hz1
  rw [hrange, Finset.card_image_of_injective _ (emb2_inj p q')]

/-- The pairing forbids `Y2 p q' z1` and both star edges at `z2` being Alice's. -/
theorem star2_pair_excl (z1 z2 : Fin n) (p1 p2 : Sym2 (Fin (n+2)))
    {A B : Finset (Sym2 (Fin (n+2)))} (hdisj : Disjoint A B)
    (hlink : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A) ∨
      (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A))
    (hE1 : p1 ∈ A → p2 ∈ B) (hE2 : p2 ∈ A → p1 ∈ B) :
    ¬(Y2 p q' z1 ∈ A ∧ X2 p q' z2 ∈ A ∧ Y2 p q' z2 ∈ A) := by
  rintro ⟨hY1, hX2, hY2⟩
  rcases hlink with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
  · exact (Finset.disjoint_left.mp hdisj
      (by rw [k1]; exact hX2) (hE2 (by rw [k2]; exact hY1))).elim
  · exact (Finset.disjoint_left.mp hdisj
      (by rw [k2]; exact hY2) (hE1 (by rw [k1]; exact hY1))).elim

/-- Alice's degrees at the two special endpoints of the embedding sum to at most `n + 1`:
their star-edge neighbourhoods are disjoint outside `z1`, `z2`, and the pairing excludes
both exceptional vertices from the intersection. -/
theorem deg_endpoints_le (z1 z2 : Fin n) (p1 p2 : Sym2 (Fin (n+2)))
    {A B : Finset (Sym2 (Fin (n+2)))}
    (hdisj : Disjoint A B)
    (hlink : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A) ∨
      (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A))
    (hN2 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 → Y2 p q' z ∈ A → X2 p q' z ∈ B)
    (hE1 : p1 ∈ A → p2 ∈ B) (hE2 : p2 ∈ A → p1 ∈ B)
    (hpq : s(p, q2 p q') ∈ B) :
    (graphOf A).degree p + (graphOf A).degree (q2 p q') ≤ n + 1 := by
  have hPQ : s(p, q2 p q') ∉ A := fun hc => Finset.disjoint_left.mp hdisj hc hpq
  set Tp : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => X2 p q' z ∈ A) with hTpdef
  set Tq : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => Y2 p q' z ∈ A) with hTqdef
  have hdp : (graphOf A).degree p = Tp.card := by
    rw [degree_star_endpoint_eq p q' p (Or.inl rfl) hPQ, hTpdef]
    rfl
  have hdq : (graphOf A).degree (q2 p q') = Tq.card := by
    rw [degree_star_endpoint_eq p q' (q2 p q') (Or.inr rfl) hPQ, hTqdef]
    rfl
  -- the two star-neighbourhoods only overlap at `z1`, `z2`, and not at both
  have hsub : ∀ z ∈ Tp ∩ Tq, z = z1 ∨ z = z2 := by
    intro z hz
    obtain ⟨hzp, hzq⟩ := Finset.mem_inter.mp hz
    have hXz : X2 p q' z ∈ A := (Finset.mem_filter.mp hzp).2
    have hYz : Y2 p q' z ∈ A := (Finset.mem_filter.mp hzq).2
    by_cases he1 : z = z1
    · exact Or.inl he1
    · by_cases he2 : z = z2
      · exact Or.inr he2
      · exact absurd (hN2 z he1 he2 hYz)
          (fun hB => Finset.disjoint_left.mp hdisj hXz hB)
  have hnotboth : ¬(z1 ∈ Tp ∩ Tq ∧ z2 ∈ Tp ∩ Tq) := by
    rintro ⟨h1, h2⟩
    have hY1 : Y2 p q' z1 ∈ A := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have hX2 : X2 p q' z2 ∈ A := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
    have hY2 : Y2 p q' z2 ∈ A := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
    exact star2_pair_excl p q' z1 z2 p1 p2 hdisj hlink hE1 hE2 ⟨hY1, hX2, hY2⟩
  have hicard : (Tp ∩ Tq).card ≤ 1 := by
    by_cases h1 : z1 ∈ Tp ∩ Tq
    · have hss : Tp ∩ Tq ⊆ {z1} := by
        intro z hz
        rcases hsub z hz with h | h
        · exact Finset.mem_singleton.mpr h
        · exfalso
          apply hnotboth
          exact ⟨h1, by rw [← h]; exact hz⟩
      have := Finset.card_le_card hss
      simpa using this
    · have hss : Tp ∩ Tq ⊆ {z2} := by
        intro z hz
        rcases hsub z hz with h | h
        · exfalso
          apply h1
          rw [← h]
          exact hz
        · exact Finset.mem_singleton.mpr h
      have := Finset.card_le_card hss
      simpa using this
  have hcard := Finset.card_union_add_card_inter Tp Tq
  have hu1 : (Tp ∪ Tq).card ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ (Tp ∪ Tq))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [hdp, hdq]
  omega

/-- At an exhausted real board the virtual win contradicts Alice's real win
(paper Proposition 10, final degree comparison). -/
theorem extract2s (hn : 3 ≤ n) (z1 z2 : Fin n) (p1 p2 : Sym2 (Fin (n+2)))
    {A B : Finset (Sym2 (Fin (n+2)))} {b a : Finset (Sym2 (Fin n))}
    {F : ℕ} {τ : Bool}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B)
    (haBd : a ⊆ boardEdges n)
    (hfreeR : boardEdges (n+2) \ (A ∪ B) = ∅)
    (hdisj : Disjoint A B) (hdisjv : Disjoint a b)
    (_hzz : z1 ≠ z2)
    (_hX1 : X2 p q' z1 ∈ A)
    (hlink : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A) ∨
      (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A))
    (_hN1 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 → X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (hN2 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 → Y2 p q' z ∈ A → X2 p q' z ∈ B)
    (hE1 : p1 ∈ A → p2 ∈ B) (hE2 : p2 ∈ A → p1 ∈ B)
    (hpq : s(p, q2 p q') ∈ B)
    (hcard : b.card ≤ a.card + 1)
    (hvirt : FirstWins n 1 1 (winS n) F τ b a)
    (hAB : winS (n+2) A B) : False := by
  have hn0 : 0 < n := by omega
  -- every real board edge is owned by one of the sides
  have hsub : boardEdges (n+2) ⊆ A ∪ B := by
    intro e he
    by_contra hce
    have hm : e ∈ boardEdges (n+2) \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨he, hce⟩
    rw [hfreeR] at hm
    exact Finset.notMem_empty e hm
  -- sub-board exhaustion via the mirrors
  have hvfree : boardEdges n \ (b ∪ a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hc : up2 p q' x ∈ A ∪ B := hsub (up2_mem_board p q' hx1)
    rcases Finset.mem_union.mp hc with h1 | h1
    · exact hx2 (Finset.mem_union.mpr (Or.inr ((ha x hx1).mpr h1)))
    · exact hx2 (Finset.mem_union.mpr (Or.inl ((hb x hx1).mpr h1)))
  -- the virtual game is over: its first player (real Bob) wins it
  have hvirt2 : winS n b a := (firstwins_free_empty hvfree).mp hvirt
  -- complementary degrees on both boards
  have hF3 : ∀ z : Fin n, (graphOf a).degree z + (graphOf b).degree z = n - 1 :=
    fun z => deg_sum_terminal z (by rw [Finset.union_comm a b]; exact hvfree) hdisjv
  have hF3R : ∀ w : Fin (n+2), (graphOf A).degree w + (graphOf B).degree w = n + 1 := by
    intro w
    have := deg_sum_terminal w hfreeR hdisj
    omega
  -- name the four maximum degrees
  obtain ⟨Δa, hΔa⟩ : ∃ x, x = (graphOf a).maxDegree := ⟨_, rfl⟩
  obtain ⟨Δb, hΔb⟩ : ∃ x, x = (graphOf b).maxDegree := ⟨_, rfl⟩
  obtain ⟨ΔA, hΔA⟩ : ∃ x, x = (graphOf A).maxDegree := ⟨_, rfl⟩
  obtain ⟨ΔB, hΔB⟩ : ∃ x, x = (graphOf B).maxDegree := ⟨_, rfl⟩
  have hAB' : ΔB < ΔA := by rw [hΔB, hΔA]; exact hAB
  have hv2 : Δa < Δb := by rw [hΔa, hΔb]; exact hvirt2
  -- each star edge is owned by exactly one side
  have hXA : ∀ z : Fin n, X2 p q' z ∈ A ∨ X2 p q' z ∈ B := fun z =>
    Finset.mem_union.mp (hsub (X2_mem_board p q' z))
  have hYA : ∀ z : Fin n, Y2 p q' z ∈ A ∨ Y2 p q' z ∈ B := fun z =>
    Finset.mem_union.mp (hsub (Y2_mem_board p q' z))
  -- degree decompositions at the embedded vertices; B-side ites converted to A-side
  have hdecA : ∀ z : Fin n, (graphOf A).degree (emb2 p q' z) =
      (graphOf a).degree z + (if X2 p q' z ∈ A then (1:Nat) else 0)
        + (if Y2 p q' z ∈ A then 1 else 0) := fun z => deg2_decomp p q' ha z
  have hdecB : ∀ z : Fin n, (graphOf B).degree (emb2 p q' z) +
      ((if X2 p q' z ∈ A then (1:Nat) else 0) + (if Y2 p q' z ∈ A then 1 else 0)) =
      (graphOf b).degree z + 2 := by
    intro z
    have h1 := deg2_decomp p q' hb z
    have h2 : (if X2 p q' z ∈ B then (1:Nat) else 0) + (if X2 p q' z ∈ A then 1 else 0) = 1 := by
      rcases hXA z with h | h
      · rw [if_pos h, if_neg (fun hc => Finset.disjoint_left.mp hdisj h hc)]
      · rw [if_pos h, if_neg (fun hc => Finset.disjoint_left.mp hdisj hc h)]
    have h3 : (if Y2 p q' z ∈ B then (1:Nat) else 0) + (if Y2 p q' z ∈ A then 1 else 0) = 1 := by
      rcases hYA z with h | h
      · rw [if_pos h, if_neg (fun hc => Finset.disjoint_left.mp hdisj h hc)]
      · rw [if_pos h, if_neg (fun hc => Finset.disjoint_left.mp hdisj hc h)]
    omega
  -- outside `{z1, z2}` at most one star edge of a pair belongs to Alice
  have hrA2 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 →
      (if X2 p q' z ∈ A then (1:Nat) else 0) + (if Y2 p q' z ∈ A then 1 else 0) ≤ 1 := by
    intro z h1 h2
    by_cases hX : X2 p q' z ∈ A
    · rw [if_pos hX, if_neg (fun hY => Finset.disjoint_left.mp hdisj hX (hN2 z h1 h2 hY))]
    · rw [if_neg hX]
      by_cases hY : Y2 p q' z ∈ A
      · rw [if_pos hY]
      · rw [if_neg hY]
        omega
  -- the pairing triple exclusion
  have hpair := star2_pair_excl p q' z1 z2 p1 p2 hdisj hlink hE1 hE2
  -- counting: Bob's virtual maximum degree is large: `n + 1 ≤ 2 * Δb`
  have hcount : n + 1 ≤ 2 * Δb := by
    have hlow : ∀ z : Fin n, n - Δb ≤ (graphOf b).degree z := by
      intro z
      have h1 := hF3 z
      have h2 : (graphOf a).degree z ≤ Δa := by
        rw [hΔa]; exact SimpleGraph.degree_le_maxDegree _ z
      omega
    have hsum1 : (n - Δb) * n ≤ ∑ w : Fin n, (graphOf b).degree w := by
      have h1 : ∑ w : Fin n, (n - Δb) ≤ ∑ w : Fin n, (graphOf b).degree w :=
        Finset.sum_le_sum (s := Finset.univ) (fun z _ => hlow z)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_comm] at h1
      exact h1
    have hsum2 : ∑ w : Fin n, (graphOf b).degree w ≤ 2 * b.card := deg_sum_le b
    have hsum3 : 2 * b.card ≤ 2 * a.card + 2 := by omega
    have hsum4 : 2 * a.card = ∑ w : Fin n, (graphOf a).degree w :=
      (deg_sum (fun e he => mem_boardEdges_iff.mp (haBd he))).symm
    have hsum5 : ∑ w : Fin n, (graphOf a).degree w ≤ (Δb - 1) * n := by
      have hpt : ∀ w : Fin n, (graphOf a).degree w ≤ Δb - 1 := by
        intro w
        have h1 : (graphOf a).degree w ≤ Δa := by
          rw [hΔa]; exact SimpleGraph.degree_le_maxDegree _ w
        omega
      have h1 : ∑ w : Fin n, (graphOf a).degree w ≤ ∑ w : Fin n, (Δb - 1) :=
        Finset.sum_le_sum (s := Finset.univ) (fun w _ => hpt w)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_comm] at h1
      exact h1
    by_cases hc : 2 * Δb ≤ n
    · have hnb : Δb ≤ n - Δb := by omega
      have h1 : Δb * n ≤ (n - Δb) * n := Nat.mul_le_mul_right n hnb
      have h2 : (Δb - 1) * n + 2 < Δb * n := by
        obtain ⟨d, rfl⟩ : ∃ d, Δb = d + 1 := ⟨Δb - 1, by omega⟩
        have hkey : (d + 1 - 1) * n + 2 < (d + 1) * n := by
          rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
          omega
        exact hkey
      omega
    · omega
  -- final assembly: pick a real maximum-degree vertex and refute every case
  have hn2 : Nonempty (Fin (n+2)) := ⟨⟨0, by omega⟩⟩
  have hnb0 : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨w, hw⟩ := (graphOf A).exists_maximal_degree_vertex
  have hwA : ΔA = (graphOf A).degree w := by rw [hΔA, hw]
  obtain ⟨z0, hz0⟩ := (graphOf b).exists_maximal_degree_vertex
  have hz0b : Δb = (graphOf b).degree z0 := by rw [hΔb, hz0]
  have hz0le : (graphOf B).degree (emb2 p q' z0) ≤ ΔB := by
    rw [hΔB]; exact SimpleGraph.degree_le_maxDegree _ _
  have hB0 : (graphOf B).degree (emb2 p q' z0) +
      ((if X2 p q' z0 ∈ A then (1:Nat) else 0)
        + (if Y2 p q' z0 ∈ A then 1 else 0)) = Δb + 2 := by
    have := hdecB z0
    rwa [← hz0b] at this
  have hF30 : (graphOf a).degree z0 + Δb = n - 1 := by
    have := hF3 z0
    rwa [← hz0b] at this
  by_cases hwp : w = p
  · -- Alice's maximum sits at `p`: compare with Bob's degree at `q2`
    rw [hwp] at hwA
    have h1 := deg_endpoints_le p q' z1 z2 p1 p2 hdisj hlink hN2 hE1 hE2 hpq
    have h2 := hF3R (q2 p q')
    have h3 : (graphOf B).degree (q2 p q') ≤ ΔB := by
      rw [hΔB]; exact SimpleGraph.degree_le_maxDegree _ _
    omega
  · by_cases hwq : w = q2 p q'
    · -- Alice's maximum sits at `q2`: compare with Bob's degree at `p`
      rw [hwq] at hwA
      have h1 := deg_endpoints_le p q' z1 z2 p1 p2 hdisj hlink hN2 hE1 hE2 hpq
      have h2 := hF3R p
      have h3 : (graphOf B).degree p ≤ ΔB := by
        rw [hΔB]; exact SimpleGraph.degree_le_maxDegree _ _
      omega
    · -- Alice's maximum sits at an embedded sub-vertex `emb2 p q' y`
      obtain ⟨y, rfl⟩ := emb2_range p q' hwp hwq
      have hyA : ΔA = (graphOf a).degree y + (if X2 p q' y ∈ A then (1:Nat) else 0)
          + (if Y2 p q' y ∈ A then 1 else 0) := by rw [hwA]; exact hdecA y
      have hyMax : (graphOf a).degree y ≤ Δa := by
        rw [hΔa]; exact SimpleGraph.degree_le_maxDegree _ y
      have hite1 : ∀ z : Fin n, (if X2 p q' z ∈ A then (1:Nat) else 0)
          + (if Y2 p q' z ∈ A then 1 else 0) ≤ 2 := by
        intro z
        split <;> split <;> omega
      by_cases hX0 : X2 p q' z0 ∈ A
      · by_cases hY0 : Y2 p q' z0 ∈ A
        · -- `z0` carries both star edges, so `z0 ∈ {z1, z2}`
          rw [if_pos hX0, if_pos hY0] at hB0
          by_cases hnez : y = z0
          · -- Alice's maximum is `z0` itself: the counting inequality fires
            rw [hnez, if_pos hX0, if_pos hY0] at hyA
            omega
          · -- or `y` is the other exceptional vertex and the pairing excludes it
            by_cases hXy : X2 p q' y ∈ A
            · by_cases hYy : Y2 p q' y ∈ A
              · have hz0s : z0 = z1 ∨ z0 = z2 := by
                  by_contra hcon
                  have hle := hrA2 z0 (fun h => hcon (Or.inl h))
                    (fun h => hcon (Or.inr h))
                  rw [if_pos hX0, if_pos hY0] at hle
                  omega
                have hyS : y = z1 ∨ y = z2 := by
                  by_contra hcon
                  have hle := hrA2 y (fun h => hcon (Or.inl h))
                    (fun h => hcon (Or.inr h))
                  rw [if_pos hXy, if_pos hYy] at hle
                  omega
                rcases hz0s with h0 | h0
                · have hy2 : y = z2 := by
                    rcases hyS with h | h
                    · exact absurd (h.trans h0.symm) hnez
                    · exact h
                  refine hpair ⟨?_, ?_, ?_⟩
                  · rw [← h0]; exact hY0
                  · rw [← hy2]; exact hXy
                  · rw [← hy2]; exact hYy
                · have hy1 : y = z1 := by
                    rcases hyS with h | h
                    · exact h
                    · exact absurd (h.trans h0.symm) hnez
                  refine hpair ⟨?_, ?_, ?_⟩
                  · rw [← hy1]; exact hYy
                  · rw [← h0]; exact hX0
                  · rw [← h0]; exact hY0
              · rw [if_pos hXy, if_neg hYy] at hyA
                omega
            · by_cases hYy : Y2 p q' y ∈ A
              · rw [if_neg hXy, if_pos hYy] at hyA
                omega
              · rw [if_neg hXy, if_neg hYy] at hyA
                omega
        · -- `z0` carries one star edge: Bob's degree there beats `Δb` by one
          rw [if_pos hX0, if_neg hY0] at hB0
          have hy2 := hite1 y
          omega
      · by_cases hY0 : Y2 p q' z0 ∈ A
        · rw [if_neg hX0, if_pos hY0] at hB0
          have hy2 := hite1 y
          omega
        · rw [if_neg hX0, if_neg hY0] at hB0
          have hy2 := hite1 y
          omega

/-- One round of the star pairing: Alice claims the free star edge `e` and Bob answers with
its partner `m`, the other element of the pair from the paper's pairing strategy.  All
pairing invariants are preserved with `e` added to `A` and `m` added to `B`. -/
theorem star2_round_inv (e m : Sym2 (Fin (n+2))) (z1 z2 : Fin n)
    (p1 p2 : Sym2 (Fin (n+2))) {A B : Finset (Sym2 (Fin (n+2)))} {F : ℕ}
    (hzz : z1 ≠ z2)
    (hshape : (∃ z : Fin n, e = X2 p q' z ∧ m = Y2 p q' z ∧ z ≠ z1 ∧ z ≠ z2) ∨
      (∃ z : Fin n, e = Y2 p q' z ∧ m = X2 p q' z ∧ z ≠ z1 ∧ z ≠ z2) ∨
      (e = p1 ∧ m = p2) ∨ (e = p2 ∧ m = p1))
    (hX1 : X2 p q' z1 ∈ A)
    (hlink : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A) ∨
      (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A))
    (hN1 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 → X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (hN2 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 → Y2 p q' z ∈ A → X2 p q' z ∈ B)
    (hE1 : p1 ∈ A → p2 ∈ B) (hE2 : p2 ∈ A → p1 ∈ B)
    (hsafeE1 : F > 0 → p2 ∈ B → p1 ∈ A) (hsafeE2 : F > 0 → p1 ∈ B → p2 ∈ A)
    (hsafeN : F > 0 → ∀ z : Fin n, Y2 p q' z ∈ B → X2 p q' z ∈ A)
    (hsafeN' : F > 0 → ∀ z : Fin n, X2 p q' z ∈ B → Y2 p q' z ∈ A) :
    (∀ z : Fin n, z ≠ z1 → z ≠ z2 → X2 p q' z ∈ A ∪ {e} → Y2 p q' z ∈ B ∪ {m}) ∧
    (∀ z : Fin n, z ≠ z1 → z ≠ z2 → Y2 p q' z ∈ A ∪ {e} → X2 p q' z ∈ B ∪ {m}) ∧
    (p1 ∈ A ∪ {e} → p2 ∈ B ∪ {m}) ∧ (p2 ∈ A ∪ {e} → p1 ∈ B ∪ {m}) ∧
    (F > 0 → p2 ∈ B ∪ {m} → p1 ∈ A ∪ {e}) ∧
    (F > 0 → p1 ∈ B ∪ {m} → p2 ∈ A ∪ {e}) ∧
    (F > 0 → ∀ z : Fin n, Y2 p q' z ∈ B ∪ {m} → X2 p q' z ∈ A ∪ {e}) ∧
    (F > 0 → ∀ z : Fin n, X2 p q' z ∈ B ∪ {m} → Y2 p q' z ∈ A ∪ {e}) := by
  have hstarP1 : p1 = X2 p q' z2 ∨ p1 = Y2 p q' z1 := by
    rcases hlink with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hstarP2 : p2 = Y2 p q' z1 ∨ p2 = Y2 p q' z2 := by
    rcases hlink with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
    · exact Or.inl h2
    · exact Or.inr h2
  have hp12 : p1 ≠ p2 := by
    rcases hlink with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
    · rw [k1, k2]
      exact X2_ne_Y2 p q' z2 z1
    · rw [k1, k2]
      exact fun hc => hzz (Y2_inj p q' hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z' h1 h2 hX
    rcases Finset.mem_union.mp hX with hX' | hX'
    · exact Finset.mem_union.mpr (Or.inl (hN1 z' h1 h2 hX'))
    · rw [Finset.mem_singleton] at hX'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [he1] at hX'
        rw [X2_inj p q' hX']
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hm1.symm))
      · rw [he1] at hX'
        exact absurd hX' (X2_ne_Y2 p q' z' w)
      · rw [he1] at hX'
        rcases hstarP1 with h | h
        · rw [h] at hX'
          exact absurd (X2_inj p q' hX') h2
        · rw [h] at hX'
          exact absurd hX' (X2_ne_Y2 p q' z' z1)
      · rw [he1] at hX'
        rcases hstarP2 with h | h
        · rw [h] at hX'
          exact absurd hX' (X2_ne_Y2 p q' z' z1)
        · rw [h] at hX'
          exact absurd hX' (X2_ne_Y2 p q' z' z2)
  · intro z' h1 h2 hY
    rcases Finset.mem_union.mp hY with hY' | hY'
    · exact Finset.mem_union.mpr (Or.inl (hN2 z' h1 h2 hY'))
    · rw [Finset.mem_singleton] at hY'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [he1] at hY'
        exact absurd hY'.symm (X2_ne_Y2 p q' w z')
      · rw [he1] at hY'
        rw [Y2_inj p q' hY']
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hm1.symm))
      · rw [he1] at hY'
        rcases hstarP1 with h | h
        · rw [h] at hY'
          exact absurd hY'.symm (X2_ne_Y2 p q' z2 z')
        · rw [h] at hY'
          exact absurd (Y2_inj p q' hY') h1
      · rw [he1] at hY'
        rcases hstarP2 with h | h
        · rw [h] at hY'
          exact absurd (Y2_inj p q' hY') h1
        · rw [h] at hY'
          exact absurd (Y2_inj p q' hY') h2
  · intro hP
    rcases Finset.mem_union.mp hP with hP' | hP'
    · exact Finset.mem_union.mpr (Or.inl (hE1 hP'))
    · rw [Finset.mem_singleton] at hP'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [he1] at hP'
        rcases hstarP1 with h | h
        · rw [h] at hP'
          exact absurd (X2_inj p q' hP').symm hw2
        · rw [h] at hP'
          exact absurd hP'.symm (X2_ne_Y2 p q' w z1)
      · rw [he1] at hP'
        rcases hstarP1 with h | h
        · rw [h] at hP'
          exact absurd hP' (X2_ne_Y2 p q' z2 w)
        · rw [h] at hP'
          exact absurd (Y2_inj p q' hP').symm hw1
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hm1.symm))
      · rw [he1] at hP'
        exact absurd hP' hp12
  · intro hP
    rcases Finset.mem_union.mp hP with hP' | hP'
    · exact Finset.mem_union.mpr (Or.inl (hE2 hP'))
    · rw [Finset.mem_singleton] at hP'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [he1] at hP'
        rcases hstarP2 with h | h
        · rw [h] at hP'
          exact absurd hP'.symm (X2_ne_Y2 p q' w z1)
        · rw [h] at hP'
          exact absurd hP'.symm (X2_ne_Y2 p q' w z2)
      · rw [he1] at hP'
        rcases hstarP2 with h | h
        · rw [h] at hP'
          exact absurd (Y2_inj p q' hP').symm hw1
        · rw [h] at hP'
          exact absurd (Y2_inj p q' hP').symm hw2
      · rw [he1] at hP'
        exact absurd hP' hp12.symm
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hm1.symm))
  · intro hF0 hP
    rcases Finset.mem_union.mp hP with hP' | hP'
    · exact Finset.mem_union.mpr (Or.inl (hsafeE1 hF0 hP'))
    · rw [Finset.mem_singleton] at hP'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [hm1] at hP'
        rcases hstarP2 with h | h
        · rw [h] at hP'
          exact absurd (Y2_inj p q' hP').symm hw1
        · rw [h] at hP'
          exact absurd (Y2_inj p q' hP').symm hw2
      · rw [hm1] at hP'
        rcases hstarP2 with h | h
        · rw [h] at hP'
          exact absurd hP'.symm (X2_ne_Y2 p q' w z1)
        · rw [h] at hP'
          exact absurd hP'.symm (X2_ne_Y2 p q' w z2)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr he1.symm))
      · rw [hm1] at hP'
        exact (hp12 hP'.symm).elim
  · intro hF0 hP
    rcases Finset.mem_union.mp hP with hP' | hP'
    · exact Finset.mem_union.mpr (Or.inl (hsafeE2 hF0 hP'))
    · rw [Finset.mem_singleton] at hP'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [hm1] at hP'
        rcases hstarP1 with h | h
        · rw [h] at hP'
          exact absurd hP' (X2_ne_Y2 p q' z2 w)
        · rw [h] at hP'
          exact absurd (Y2_inj p q' hP').symm hw1
      · rw [hm1] at hP'
        rcases hstarP1 with h | h
        · rw [h] at hP'
          exact absurd (X2_inj p q' hP').symm hw2
        · rw [h] at hP'
          exact absurd hP'.symm (X2_ne_Y2 p q' w z1)
      · rw [hm1] at hP'
        exact (hp12 hP').elim
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr he1.symm))
  · intro hF0 z' hY
    rcases Finset.mem_union.mp hY with hY' | hY'
    · exact Finset.mem_union.mpr (Or.inl (hsafeN hF0 z' hY'))
    · rw [Finset.mem_singleton] at hY'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [hm1] at hY'
        rw [Y2_inj p q' hY']
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr he1.symm))
      · rw [hm1] at hY'
        exact absurd hY'.symm (X2_ne_Y2 p q' w z')
      · rw [hm1] at hY'
        rcases hlink with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
        · rw [k2] at hY'
          rw [Y2_inj p q' hY']
          exact Finset.mem_union.mpr (Or.inl hX1)
        · rw [k2] at hY'
          rw [Y2_inj p q' hY']
          exact Finset.mem_union.mpr (Or.inl k3)
      · rw [hm1] at hY'
        rcases hlink with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
        · rw [k1] at hY'
          exact absurd hY'.symm (X2_ne_Y2 p q' z2 z')
        · rw [k1] at hY'
          rw [Y2_inj p q' hY']
          exact Finset.mem_union.mpr (Or.inl hX1)
  · intro hF0 z' hX
    rcases Finset.mem_union.mp hX with hX' | hX'
    · exact Finset.mem_union.mpr (Or.inl (hsafeN' hF0 z' hX'))
    · rw [Finset.mem_singleton] at hX'
      rcases hshape with ⟨w, he1, hm1, hw1, hw2⟩ | ⟨w, he1, hm1, hw1, hw2⟩ |
        ⟨he1, hm1⟩ | ⟨he1, hm1⟩
      · rw [hm1] at hX'
        exact absurd hX' (X2_ne_Y2 p q' z' w)
      · rw [hm1] at hX'
        rw [X2_inj p q' hX']
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr he1.symm))
      · rw [hm1] at hX'
        rcases hstarP2 with h | h
        · rw [h] at hX'
          exact absurd hX' (X2_ne_Y2 p q' z' z1)
        · rw [h] at hX'
          exact absurd hX' (X2_ne_Y2 p q' z' z2)
      · rw [hm1] at hX'
        rcases hlink with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
        · rw [k1] at hX'
          rw [X2_inj p q' hX']
          exact Finset.mem_union.mpr (Or.inl k3)
        · rw [k1] at hX'
          exact absurd hX' (X2_ne_Y2 p q' z' z1)

/-- The star master induction for `K_{n+2}`.  The real turn is always Alice's: her move and
Bob's pairing response (or the virtual first player's sub-board answer) are consumed together,
so every child node is again at turn `true`.  The virtual turn at a node is `false`: real Bob
drives the virtual first player on sub-edges and real Alice drives the virtual second player. -/
theorem mt2s_aux (hn : 3 ≤ n) (z1 z2 : Fin n) (p1 p2 : Sym2 (Fin (n+2))) :
    ∀ r : ℕ,
      ∀ {A B : Finset (Sym2 (Fin (n+2)))} {a b : Finset (Sym2 (Fin n))} {F : ℕ},
        (boardEdges (n+2) \ (A ∪ B)).card = r →
        (∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A) →
        (∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B) →
        a ⊆ boardEdges n →
        Disjoint A B → Disjoint a b →
        (boardEdges n \ (b ∪ a)).card = F →
        z1 ≠ z2 →
        X2 p q' z1 ∈ A →
        (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A) ∨
          (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A) →
        (∀ z : Fin n, z ≠ z1 → z ≠ z2 → X2 p q' z ∈ A → Y2 p q' z ∈ B) →
        (∀ z : Fin n, z ≠ z1 → z ≠ z2 → Y2 p q' z ∈ A → X2 p q' z ∈ B) →
        (p1 ∈ A → p2 ∈ B) →
        (p2 ∈ A → p1 ∈ B) →
        (F > 0 → p2 ∈ B → p1 ∈ A) →
        (F > 0 → p1 ∈ B → p2 ∈ A) →
        (F > 0 → ∀ z : Fin n, Y2 p q' z ∈ B → X2 p q' z ∈ A) →
        (F > 0 → ∀ z : Fin n, X2 p q' z ∈ B → Y2 p q' z ∈ A) →
        s(p, q2 p q') ∈ B →
        b.card ≤ a.card + 1 →
        FirstWins n 1 1 (winS n) F false b a →
        FirstWins (n+2) 1 1 (winS (n+2)) r true A B → False := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A B a b F hfree ha hb haBd hdisj hdisjv hF hzz hX1 hlink hN1 hN2
      hE1 hE2 hsafeE1 hsafeE2 hsafeN hsafeN' hpq hcard hvirt hreal
    by_cases hr0 : r = 0
    · -- The real board is exhausted: terminal contradiction.
      have hf : boardEdges (n+2) \ (A ∪ B) = ∅ := by
        rw [hr0] at hfree
        exact Finset.card_eq_zero.mp hfree
      exact extract2s p q' hn z1 z2 p1 p2 ha hb haBd hf hdisj hdisjv hzz hX1 hlink
        hN1 hN2 hE1 hE2 hpq hcard hvirt ((firstwins_free_empty hf).mp hreal)
    · obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+2) \ (A ∪ B) ≠ ∅ := by
        intro h0
        rw [h0, Finset.card_empty] at hfree
        omega
      rw [if_neg hne, if_pos rfl] at hreal
      obtain ⟨S, hS1, hS2, hS3⟩ := hreal
      have hcard1 : S.card = 1 := move_card (by omega) hS2
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
      have he : e ∈ boardEdges (n+2) \ (A ∪ B) := hS1 (Finset.mem_singleton.mpr rfl)
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      have heA : e ∉ A := fun hc => he2 (Finset.mem_union.mpr (Or.inl hc))
      have heB : e ∉ B := fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))
      have hstarP1 : p1 = X2 p q' z2 ∨ p1 = Y2 p q' z1 := by
        rcases hlink with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hstarP2 : p2 = Y2 p q' z1 ∨ p2 = Y2 p q' z2 := by
        rcases hlink with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
        · exact Or.inl h2
        · exact Or.inr h2
      have hup2np1 : ∀ u : Sym2 (Fin n), up2 p q' u ≠ p1 := by
        intro u hu
        rcases hstarP1 with h | h
        · rw [h] at hu
          exact up2_ne_p p q' hu
        · rw [h] at hu
          exact up2_ne_q2 p q' hu
      have hup2np2 : ∀ u : Sym2 (Fin n), up2 p q' u ≠ p2 := by
        intro u hu
        rcases hstarP2 with h | h
        · rw [h] at hu
          exact up2_ne_q2 p q' hu
        · rw [h] at hu
          exact up2_ne_q2 p q' hu
      have hp12 : p1 ≠ p2 := by
        rcases hlink with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
        · rw [k1, k2]
          exact X2_ne_Y2 p q' z2 z1
        · rw [k1, k2]
          exact fun hc => hzz (Y2_inj p q' hc)
      -- Completion of a star round: Alice's free star edge `e` with partner `m` (per the
      -- pairing shapes), where `m` is never Alice's and is free unless `F = 0` and Bob
      -- already holds it.
      have finish : ∀ m : Sym2 (Fin (n+2)),
          ((∃ z : Fin n, e = X2 p q' z ∧ m = Y2 p q' z ∧ z ≠ z1 ∧ z ≠ z2) ∨
            (∃ z : Fin n, e = Y2 p q' z ∧ m = X2 p q' z ∧ z ≠ z1 ∧ z ≠ z2) ∨
            (e = p1 ∧ m = p2) ∨ (e = p2 ∧ m = p1)) →
          m ∉ A → ((F = 0 ∧ m ∈ B) ∨ m ∉ B) → False := by
        intro m hshape hPA hmB
        have hup2e : ∀ x : Sym2 (Fin n), up2 p q' x ≠ e := by
          intro x hc
          rcases hshape with ⟨w, he1', -, -, -⟩ | ⟨w, he1', -, -, -⟩ |
            ⟨he1', -⟩ | ⟨he1', -⟩
          · rw [he1'] at hc
            exact up2_ne_p p q' hc
          · rw [he1'] at hc
            exact up2_ne_q2 p q' hc
          · rw [he1'] at hc
            rcases hstarP1 with h | h
            · rw [h] at hc
              exact up2_ne_p p q' hc
            · rw [h] at hc
              exact up2_ne_q2 p q' hc
          · rw [he1'] at hc
            rcases hstarP2 with h | h
            · rw [h] at hc
              exact up2_ne_q2 p q' hc
            · rw [h] at hc
              exact up2_ne_q2 p q' hc
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A ∪ {e} := by
          intro x hx
          constructor
          · intro h1
            exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h1))
          · intro h1
            rcases Finset.mem_union.mp h1 with h2 | h2
            · exact (ha x hx).mpr h2
            · rw [Finset.mem_singleton] at h2
              exact absurd h2 (hup2e x)
        rcases hmB with ⟨hF0, hmB⟩ | hmNB
        · -- The partner is already Bob's (only possible at `F = 0`).
          by_cases hfree0 : boardEdges (n+2) \ (A ∪ {e} ∪ B) = ∅
          · -- The real board is exhausted after Alice's move.
            have hAB' : winS (n+2) (A ∪ {e}) B := (firstwins_free_empty hfree0).mp hS3
            have hBeq : B ∪ {m} = B := by
              ext x
              simp only [Finset.mem_union, Finset.mem_singleton]
              constructor
              · rintro (h | h)
                · exact h
                · rw [h]
                  exact hmB
              · intro h
                exact Or.inl h
            obtain ⟨n1', n2', e1', e2', -, -, -, -⟩ :=
              star2_round_inv p q' e m z1 z2 p1 p2 hzz hshape hX1 hlink hN1 hN2
                hE1 hE2 hsafeE1 hsafeE2 hsafeN hsafeN'
            rw [hBeq] at n1' n2' e1' e2'
            have hlink' : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A ∪ {e}) ∨
                (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A ∪ {e}) := by
              rcases hlink with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
              · exact Or.inl ⟨k1, k2, Finset.mem_union.mpr (Or.inl k3)⟩
              · exact Or.inr ⟨k1, k2, Finset.mem_union.mpr (Or.inl k3)⟩
            exact extract2s p q' hn z1 z2 p1 p2 ha' hb haBd hfree0
              (Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr heB⟩)
              hdisjv hzz (Finset.mem_union.mpr (Or.inl hX1)) hlink'
              n1' n2' e1' e2' hpq hcard hvirt hAB'
          · -- The real board is alive: Bob grows `B` anywhere; the pairing survives.
            have hfree1 : (boardEdges (n+2) \ (A ∪ {e} ∪ B)).card = j := by
              rw [free_left_card he]
              omega
            have hj1 : 1 ≤ j := by
              have hc : 0 < (boardEdges (n+2) \ (A ∪ {e} ∪ B)).card :=
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree0)
              omega
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [firstwins_succ] at hS3
            rw [if_neg hfree0] at hS3
            obtain ⟨m', hm'0⟩ := Finset.nonempty_iff_ne_empty.mpr hfree0
            obtain ⟨hm'1, hm'2⟩ := Finset.mem_sdiff.mp hm'0
            have hm'A : m' ∉ A := fun hc => hm'2 (Finset.mem_union.mpr (Or.inl
              (Finset.mem_union.mpr (Or.inl hc))))
            have hm'E : m' ≠ e := fun hc => hm'2 (Finset.mem_union.mpr (Or.inl
              (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hc)))))
            have hfreeR' :
                (boardEdges (n+2) \ ((A ∪ {e}) ∪ (B ∪ {m'}))).card = i := by
              rw [free_right_card hm'0]
              omega
            have hsub : ∀ x : Sym2 (Fin (n+2)), x ∈ B ∪ {m} → x ∈ B ∪ {m'} := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h1
              · exact Finset.mem_union.mpr (Or.inl h1)
              · rw [Finset.mem_singleton] at h1
                rw [h1]
                exact Finset.mem_union.mpr (Or.inl hmB)
            have hb'' : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B ∪ {m'} := by
              intro x hx
              constructor
              · intro h1
                exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
              · intro h1
                rcases Finset.mem_union.mp h1 with h2 | h2
                · exact (hb x hx).mpr h2
                · rw [Finset.mem_singleton] at h2
                  by_contra h3
                  have hba : boardEdges n \ (b ∪ a) = ∅ :=
                    Finset.card_eq_zero.mp (by rw [hF, hF0])
                  have hsub2 : ∀ y ∈ boardEdges n, y ∈ b ∪ a := by
                    intro y hy
                    by_contra h5
                    have h6 : y ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨hy, h5⟩
                    rw [hba] at h6
                    exact Finset.notMem_empty y h6
                  have h7 : x ∈ a := by
                    rcases Finset.mem_union.mp (hsub2 x hx) with h8 | h8
                    · exact absurd h8 h3
                    · exact h8
                  exact hm'A (by
                    have h9 : up2 p q' x ∈ A := (ha x hx).mp h7
                    rw [h2] at h9
                    exact h9)
            have hdisj'' : Disjoint (A ∪ {e}) (B ∪ {m'}) :=
              disj_step hdisj heB hm'A hm'E
            obtain ⟨n1', n2', e1', e2', -, -, -, -⟩ :=
              star2_round_inv p q' e m z1 z2 p1 p2 hzz hshape hX1 hlink hN1 hN2
                hE1 hE2 hsafeE1 hsafeE2 hsafeN hsafeN'
            have hlink' : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A ∪ {e}) ∨
                (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A ∪ {e}) := by
              rcases hlink with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
              · exact Or.inl ⟨k1, k2, Finset.mem_union.mpr (Or.inl k3)⟩
              · exact Or.inr ⟨k1, k2, Finset.mem_union.mpr (Or.inl k3)⟩
            exact ih i (by omega) hfreeR' ha' hb'' haBd hdisj'' hdisjv hF hzz
              (Finset.mem_union.mpr (Or.inl hX1)) hlink'
              (fun z h1 h2 hX => hsub _ (n1' z h1 h2 hX))
              (fun z h1 h2 hY => hsub _ (n2' z h1 h2 hY))
              (fun hP => hsub _ (e1' hP))
              (fun hP => hsub _ (e2' hP))
              (fun h0 => absurd h0 (by omega))
              (fun h0 => absurd h0 (by omega))
              (fun h0 => absurd h0 (by omega))
              (fun h0 => absurd h0 (by omega))
              (Finset.mem_union.mpr (Or.inl hpq)) hcard hvirt
              (hS3 {m'} (Finset.singleton_subset_iff.mpr hm'0)
                (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
        · -- Bob answers with the partner `m`.
          have hup2m : ∀ x : Sym2 (Fin n), up2 p q' x ≠ m := by
            intro x hc
            rcases hshape with ⟨w, -, hm1', -, -⟩ | ⟨w, -, hm1', -, -⟩ |
              ⟨-, hm1'⟩ | ⟨-, hm1'⟩
            · rw [hm1'] at hc
              exact up2_ne_q2 p q' hc
            · rw [hm1'] at hc
              exact up2_ne_p p q' hc
            · rw [hm1'] at hc
              rcases hstarP2 with h | h
              · rw [h] at hc
                exact up2_ne_q2 p q' hc
              · rw [h] at hc
                exact up2_ne_q2 p q' hc
            · rw [hm1'] at hc
              rcases hstarP1 with h | h
              · rw [h] at hc
                exact up2_ne_p p q' hc
              · rw [h] at hc
                exact up2_ne_q2 p q' hc
          have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B ∪ {m} := by
            intro x hx
            constructor
            · intro h1
              exact Finset.mem_union.mpr (Or.inl ((hb x hx).mp h1))
            · intro h1
              rcases Finset.mem_union.mp h1 with h2 | h2
              · exact (hb x hx).mpr h2
              · rw [Finset.mem_singleton] at h2
                exact absurd h2 (hup2m x)
          have hme : m ≠ e := by
            intro hc
            rcases hshape with ⟨w, he1', hm1', -, -⟩ | ⟨w, he1', hm1', -, -⟩ |
              ⟨he1', hm1'⟩ | ⟨he1', hm1'⟩
            · rw [hm1', he1'] at hc
              exact (X2_ne_Y2 p q' w w) hc.symm
            · rw [hm1', he1'] at hc
              exact X2_ne_Y2 p q' w w hc
            · rw [hm1', he1'] at hc
              exact hp12 hc.symm
            · rw [hm1', he1'] at hc
              exact hp12 hc
          have hboard : m ∈ boardEdges (n+2) := by
            rcases hshape with ⟨w, -, hm1', -, -⟩ | ⟨w, -, hm1', -, -⟩ |
              ⟨-, hm1'⟩ | ⟨-, hm1'⟩
            · rw [hm1']
              exact Y2_mem_board p q' w
            · rw [hm1']
              exact X2_mem_board p q' w
            · rw [hm1']
              rcases hstarP2 with h | h
              · rw [h]
                exact Y2_mem_board p q' z1
              · rw [h]
                exact Y2_mem_board p q' z2
            · rw [hm1']
              rcases hstarP1 with h | h
              · rw [h]
                exact X2_mem_board p q' z2
              · rw [h]
                exact Y2_mem_board p q' z1
          have hmT : m ∈ boardEdges (n+2) \ ((A ∪ {e}) ∪ B) :=
            Finset.mem_sdiff.mpr ⟨hboard, fun hc => by
              rcases Finset.mem_union.mp hc with h1 | h1
              · rcases Finset.mem_union.mp h1 with h2 | h2
                · exact hPA h2
                · rw [Finset.mem_singleton] at h2
                  exact hme h2
              · exact hmNB h1⟩
          have hfree1 : (boardEdges (n+2) \ (A ∪ {e} ∪ B)).card = j := by
            rw [free_left_card he]
            omega
          have hj1 : 1 ≤ j := by
            have hc : 0 < (boardEdges (n+2) \ (A ∪ {e} ∪ B)).card :=
              Finset.card_pos.mpr ⟨m, hmT⟩
            omega
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [firstwins_succ] at hS3
          rw [if_neg (Finset.nonempty_iff_ne_empty.mp ⟨m, hmT⟩)] at hS3
          have hfreeR' :
              (boardEdges (n+2) \ ((A ∪ {e}) ∪ (B ∪ {m}))).card = i := by
            rw [free_right_card hmT]
            omega
          have hdisj' : Disjoint (A ∪ {e}) (B ∪ {m}) :=
            disj_step hdisj heB hPA hme
          obtain ⟨n1', n2', e1', e2', s1', s2', s3', s4'⟩ :=
            star2_round_inv p q' e m z1 z2 p1 p2 hzz hshape hX1 hlink hN1 hN2
              hE1 hE2 hsafeE1 hsafeE2 hsafeN hsafeN'
          have hlink' : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A ∪ {e}) ∨
              (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A ∪ {e}) := by
            rcases hlink with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
            · exact Or.inl ⟨k1, k2, Finset.mem_union.mpr (Or.inl k3)⟩
            · exact Or.inr ⟨k1, k2, Finset.mem_union.mpr (Or.inl k3)⟩
          exact ih i (by omega) hfreeR' ha' hb' haBd hdisj' hdisjv hF hzz
            (Finset.mem_union.mpr (Or.inl hX1)) hlink'
            n1' n2' e1' e2' s1' s2' s3' s4'
            (Finset.mem_union.mpr (Or.inl hpq)) hcard hvirt
            (hS3 {m} (Finset.singleton_subset_iff.mpr hmT)
              (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
      by_cases hp : p ∈ e
      · -- Alice plays a star edge through `p`: it is an `X2` edge.
        rcases star_p_decomp p q' he1 hp with h0 | ⟨z, hze⟩
        · exact heB (by rw [h0]; exact hpq)
        · by_cases hz1 : z = z1
          · rw [hz1] at hze
            exact heA (by rw [hze]; exact hX1)
          · by_cases hz2 : z = z2
            · rw [hz2] at hze
              rcases hlink with ⟨k1, -, -⟩ | ⟨-, -, k3⟩
              · have heq : e = p1 := hze.trans k1.symm
                have hPA : p2 ∉ A := fun hM => heB (by rw [heq]; exact hE2 hM)
                by_cases hPB : p2 ∈ B
                · have hF0 : F = 0 := by
                    by_contra hF1
                    exact heA (by rw [heq]; exact hsafeE1 (by omega) hPB)
                  exact finish p2 (Or.inr (Or.inr (Or.inl ⟨heq, rfl⟩))) hPA
                    (Or.inl ⟨hF0, hPB⟩)
                · exact finish p2 (Or.inr (Or.inr (Or.inl ⟨heq, rfl⟩))) hPA
                    (Or.inr hPB)
              · exact heA (by rw [hze]; exact k3)
            · have hPA : Y2 p q' z ∉ A :=
                fun hM => heB (by rw [hze]; exact hN2 z hz1 hz2 hM)
              by_cases hYB : Y2 p q' z ∈ B
              · have hF0 : F = 0 := by
                  by_contra hF1
                  exact heA (by rw [hze]; exact hsafeN (by omega) z hYB)
                exact finish (Y2 p q' z)
                  (Or.inl ⟨z, hze, rfl, hz1, hz2⟩) hPA (Or.inl ⟨hF0, hYB⟩)
              · exact finish (Y2 p q' z)
                  (Or.inl ⟨z, hze, rfl, hz1, hz2⟩) hPA (Or.inr hYB)
      · by_cases hq : q2 p q' ∈ e
        · -- Alice plays a star edge through `q2 p q'`: it is a `Y2` edge.
          rcases star_q2_decomp p q' he1 hq with h0 | ⟨z, hze⟩
          · exact heB (by rw [h0]; exact hpq)
          · by_cases hz1 : z = z1
            · rw [hz1] at hze
              rcases hlink with ⟨-, k2, -⟩ | ⟨k1, -, -⟩
              · have heq : e = p2 := hze.trans k2.symm
                have hPA : p1 ∉ A := fun hM => heB (by rw [heq]; exact hE1 hM)
                by_cases hPB : p1 ∈ B
                · have hF0 : F = 0 := by
                    by_contra hF1
                    exact heA (by rw [heq]; exact hsafeE2 (by omega) hPB)
                  exact finish p1 (Or.inr (Or.inr (Or.inr ⟨heq, rfl⟩))) hPA
                    (Or.inl ⟨hF0, hPB⟩)
                · exact finish p1 (Or.inr (Or.inr (Or.inr ⟨heq, rfl⟩))) hPA
                    (Or.inr hPB)
              · have heq : e = p1 := hze.trans k1.symm
                have hPA : p2 ∉ A := fun hM => heB (by rw [heq]; exact hE2 hM)
                by_cases hPB : p2 ∈ B
                · have hF0 : F = 0 := by
                    by_contra hF1
                    exact heA (by rw [heq]; exact hsafeE1 (by omega) hPB)
                  exact finish p2 (Or.inr (Or.inr (Or.inl ⟨heq, rfl⟩))) hPA
                    (Or.inl ⟨hF0, hPB⟩)
                · exact finish p2 (Or.inr (Or.inr (Or.inl ⟨heq, rfl⟩))) hPA
                    (Or.inr hPB)
            · by_cases hz2 : z = z2
              · rw [hz2] at hze
                rcases hlink with ⟨-, -, k3⟩ | ⟨-, k2, -⟩
                · exact heA (by rw [hze]; exact k3)
                · have heq : e = p2 := hze.trans k2.symm
                  have hPA : p1 ∉ A := fun hM => heB (by rw [heq]; exact hE1 hM)
                  by_cases hPB : p1 ∈ B
                  · have hF0 : F = 0 := by
                      by_contra hF1
                      exact heA (by rw [heq]; exact hsafeE2 (by omega) hPB)
                    exact finish p1 (Or.inr (Or.inr (Or.inr ⟨heq, rfl⟩))) hPA
                      (Or.inl ⟨hF0, hPB⟩)
                  · exact finish p1 (Or.inr (Or.inr (Or.inr ⟨heq, rfl⟩))) hPA
                      (Or.inr hPB)
              · have hPA : X2 p q' z ∉ A :=
                  fun hM => heB (by rw [hze]; exact hN1 z hz1 hz2 hM)
                by_cases hXB : X2 p q' z ∈ B
                · have hF0 : F = 0 := by
                    by_contra hF1
                    exact heA (by rw [hze]; exact hsafeN' (by omega) z hXB)
                  exact finish (X2 p q' z)
                    (Or.inr (Or.inl ⟨z, hze, rfl, hz1, hz2⟩)) hPA (Or.inl ⟨hF0, hXB⟩)
                · exact finish (X2 p q' z)
                    (Or.inr (Or.inl ⟨z, hze, rfl, hz1, hz2⟩)) hPA (Or.inr hXB)
        · -- Alice plays a sub-edge: mirror it, then the virtual first player answers.
          obtain ⟨u, hu1, hu2⟩ := sub_of_not2 p q' he1 hp hq
          subst hu2
          have huNb : u ∉ b := fun hc => heB ((hb u hu1).mp hc)
          have huNa : u ∉ a := fun hc => heA ((ha u hu1).mp hc)
          have huF : u ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨hu1, fun hc => by
            rcases Finset.mem_union.mp hc with h1 | h1
            · exact huNb h1
            · exact huNa h1⟩
          have hFpos : 0 < F := by
            rw [← hF]
            exact Finset.card_pos.mpr ⟨u, huF⟩
          have hne0 : boardEdges n \ (b ∪ a) ≠ ∅ := by
            intro hE
            rw [hE] at huF
            exact Finset.notMem_empty u huF
          have hvirt1 : FirstWins n 1 1 (winS n) (F - 1) true b (a ∪ {u}) :=
            blue_ply hFpos hne0 huF hvirt
          have ha' : ∀ x ∈ boardEdges n, x ∈ a ∪ {u} ↔ up2 p q' x ∈ A ∪ {up2 p q' u} :=
            mirror2_union p q' hu1 ha
          have hlink' : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ Y2 p q' z2 ∈ A ∪ {up2 p q' u}) ∨
              (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ X2 p q' z2 ∈ A ∪ {up2 p q' u}) := by
            rcases hlink with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl ⟨h1, h2, Finset.mem_union.mpr (Or.inl h3)⟩
            · exact Or.inr ⟨h1, h2, Finset.mem_union.mpr (Or.inl h3)⟩
          have hF1 : (boardEdges n \ (b ∪ (a ∪ {u}))).card = F - 1 := by
            rw [free_right_card huF]
            omega
          have hfree1 : (boardEdges (n+2) \ (A ∪ {up2 p q' u} ∪ B)).card = j := by
            rw [free_left_card he]
            omega
          have hacard : (a ∪ {u}).card = a.card + 1 := by
            rw [Finset.union_singleton, Finset.card_insert_of_notMem huNa]
          by_cases hFone : F = 1
          · -- The sub-board dies: the virtual game is over after the mirror.
            rw [hFone] at hvirt1
            rw [Nat.sub_self] at hvirt1
            have h0 : (boardEdges n \ (b ∪ (a ∪ {u}))).card = 0 := by
              rw [hF1, hFone]
            have hvf : boardEdges n \ (b ∪ (a ∪ {u})) = ∅ := Finset.card_eq_zero.mp h0
            have hF0' : (boardEdges n \ (b ∪ (a ∪ {u}))).card = 0 := by rw [hF1, hFone]
            by_cases hfree1e : boardEdges (n+2) \ (A ∪ {up2 p q' u} ∪ B) = ∅
            · -- The real board is exhausted after Alice's move.
              have hAB1 : winS (n+2) (A ∪ {up2 p q' u}) B :=
                (firstwins_free_empty hfree1e).mp hS3
              have hdisj1 : Disjoint (A ∪ {up2 p q' u}) B :=
                Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr heB⟩
              have hdisjv1 : Disjoint (a ∪ {u}) b :=
                Finset.disjoint_union_left.mpr ⟨hdisjv,
                  Finset.disjoint_singleton_left.mpr huNb⟩
              have haBdU : a ∪ {u} ⊆ boardEdges n :=
                Finset.union_subset haBd (Finset.singleton_subset_iff.mpr hu1)
              exact extract2s p q' hn z1 z2 p1 p2 ha' hb haBdU hfree1e hdisj1 hdisjv1 hzz
                (Finset.mem_union.mpr (Or.inl hX1)) hlink'
                (fun z h1 h2 hX => by
                  rcases Finset.mem_union.mp hX with hX' | hX'
                  · exact hN1 z h1 h2 hX'
                  · rw [Finset.mem_singleton] at hX'
                    exact absurd hX'.symm (up2_ne_p p q'))
                (fun z h1 h2 hY => by
                  rcases Finset.mem_union.mp hY with hY' | hY'
                  · exact hN2 z h1 h2 hY'
                  · rw [Finset.mem_singleton] at hY'
                    exact absurd hY'.symm (up2_ne_q2 p q'))
                (fun hP => by
                  rcases Finset.mem_union.mp hP with hP' | hP'
                  · exact hE1 hP'
                  · rw [Finset.mem_singleton] at hP'
                    exact absurd hP'.symm (hup2np1 u))
                (fun hP => by
                  rcases Finset.mem_union.mp hP with hP' | hP'
                  · exact hE2 hP'
                  · rw [Finset.mem_singleton] at hP'
                    exact absurd hP'.symm (hup2np2 u))
                hpq (by omega) hvirt1 hAB1
            · -- Bob takes any free edge; it is a star edge by `star2_forced`.
              have hj1 : 1 ≤ j := by
                have hc : 0 < (boardEdges (n+2) \ (A ∪ {up2 p q' u} ∪ B)).card :=
                  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree1e)
                omega
              obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
              rw [firstwins_succ] at hS3
              rw [if_neg hfree1e] at hS3
              obtain ⟨m, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr hfree1e
              obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.mp hm0
              have hme : m ≠ up2 p q' u := by
                intro hc
                rw [hc] at hm2
                have h1 : up2 p q' u ∈ A ∪ {up2 p q' u} :=
                  Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
                exact hm2 (Finset.mem_union.mpr (Or.inl h1))
              have hvB : p ∈ m ∨ q2 p q' ∈ m := star2_forced p q' ha' hb hvf hm0
              have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B ∪ {m} :=
                mirror2_star p q' hvB hb
              have hfreeR' :
                  (boardEdges (n+2) \ ((A ∪ {up2 p q' u}) ∪ (B ∪ {m}))).card = i := by
                rw [free_right_card hm0]
                omega
              have hdisj' : Disjoint (A ∪ {up2 p q' u}) (B ∪ {m}) :=
                disj_step hdisj heB
                  (fun hc =>
                    hm2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hc)))))
                  hme
              have hdisjv' : Disjoint (a ∪ {u}) b :=
                Finset.disjoint_union_left.mpr ⟨hdisjv,
                  Finset.disjoint_singleton_left.mpr huNb⟩
              have haBdU : a ∪ {u} ⊆ boardEdges n :=
                Finset.union_subset haBd (Finset.singleton_subset_iff.mpr hu1)
              exact ih i (by omega) hfreeR' ha' hb' haBdU hdisj' hdisjv' hF0' hzz
                (Finset.mem_union.mpr (Or.inl hX1)) hlink'
                (fun z h1 h2 hX => by
                  rcases Finset.mem_union.mp hX with hX' | hX'
                  · exact Finset.mem_union.mpr (Or.inl (hN1 z h1 h2 hX'))
                  · rw [Finset.mem_singleton] at hX'
                    exact absurd hX'.symm (up2_ne_p p q'))
                (fun z h1 h2 hY => by
                  rcases Finset.mem_union.mp hY with hY' | hY'
                  · exact Finset.mem_union.mpr (Or.inl (hN2 z h1 h2 hY'))
                  · rw [Finset.mem_singleton] at hY'
                    exact absurd hY'.symm (up2_ne_q2 p q'))
                (fun hP => by
                  rcases Finset.mem_union.mp hP with hP' | hP'
                  · exact Finset.mem_union.mpr (Or.inl (hE1 hP'))
                  · rw [Finset.mem_singleton] at hP'
                    exact absurd hP'.symm (hup2np1 u))
                (fun hP => by
                  rcases Finset.mem_union.mp hP with hP' | hP'
                  · exact Finset.mem_union.mpr (Or.inl (hE2 hP'))
                  · rw [Finset.mem_singleton] at hP'
                    exact absurd hP'.symm (hup2np2 u))
                (fun h0 => absurd h0 (Nat.lt_irrefl 0))
                (fun h0 => absurd h0 (Nat.lt_irrefl 0))
                (fun h0 => absurd h0 (Nat.lt_irrefl 0))
                (fun h0 => absurd h0 (Nat.lt_irrefl 0))
                (Finset.mem_union.mpr (Or.inl hpq)) (by omega) hvirt1
                (hS3 {m} (Finset.singleton_subset_iff.mpr hm0)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
          · -- The sub-board is still alive: the virtual first player answers.
            have hne1 : boardEdges n \ (b ∪ (a ∪ {u})) ≠ ∅ := by
              intro h0
              rw [h0, Finset.card_empty] at hF1
              omega
            obtain ⟨t, ht1, hvirt2⟩ := red_ply (by omega) hne1 hvirt1
            obtain ⟨htb, htN⟩ := Finset.mem_sdiff.mp ht1
            have htNb : t ∉ b := fun hc => htN (Finset.mem_union.mpr (Or.inl hc))
            have htNau : t ∉ a ∪ {u} := fun hc => htN (Finset.mem_union.mpr (Or.inr hc))
            have htu : t ≠ u := fun hc =>
              htNau (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hc)))
            have heT : up2 p q' t ∈ boardEdges (n+2) \ ((A ∪ {up2 p q' u}) ∪ B) := by
              refine Finset.mem_sdiff.mpr ⟨up2_mem_board p q' htb, fun hc => ?_⟩
              rcases Finset.mem_union.mp hc with h1 | h1
              · rcases Finset.mem_union.mp h1 with h2 | h2
                · exact htNau (Finset.mem_union.mpr (Or.inl ((ha t htb).mpr h2)))
                · rw [Finset.mem_singleton] at h2
                  exact htu (up2_inj p q' h2)
              · exact htNb ((hb t htb).mpr h1)
            have hfree1ne : boardEdges (n+2) \ (A ∪ {up2 p q' u} ∪ B) ≠ ∅ :=
              Finset.nonempty_iff_ne_empty.mp ⟨up2 p q' t, heT⟩
            have hj1 : 1 ≤ j := by
              have hc : 0 < (boardEdges (n+2) \ (A ∪ {up2 p q' u} ∪ B)).card :=
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree1ne)
              omega
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rw [firstwins_succ] at hS3
            rw [if_neg hfree1ne] at hS3
            have hb' : ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up2 p q' x ∈ B ∪ {up2 p q' t} :=
              mirror2_union p q' htb hb
            have hfreeR' :
                (boardEdges (n+2) \ ((A ∪ {up2 p q' u}) ∪ (B ∪ {up2 p q' t}))).card = i := by
              rw [free_right_card heT]
              omega
            have hdisj' : Disjoint (A ∪ {up2 p q' u}) (B ∪ {up2 p q' t}) :=
              disj_step hdisj heB
                (fun hc =>
                  (Finset.mem_sdiff.mp heT).2 (Finset.mem_union.mpr (Or.inl
                    (Finset.mem_union.mpr (Or.inl hc)))))
                (fun hc => htu (up2_inj p q' hc))
            have hdisjv' : Disjoint (a ∪ {u}) (b ∪ {t}) :=
              Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_union_left.mpr ⟨hdisjv,
                    Finset.disjoint_singleton_left.mpr huNb⟩,
                  Finset.disjoint_singleton_right.mpr htNau⟩
            have hF2' : (boardEdges n \ (b ∪ {t} ∪ (a ∪ {u}))).card = F - 1 - 1 := by
              rw [free_left_card ht1, hF1]
            have hBcard : (b ∪ {t}).card = b.card + 1 := by
              rw [Finset.union_singleton, Finset.card_insert_of_notMem htNb]
            have haBdU : a ∪ {u} ⊆ boardEdges n :=
              Finset.union_subset haBd (Finset.singleton_subset_iff.mpr hu1)
            exact ih i (by omega) hfreeR' ha' hb' haBdU hdisj' hdisjv' hF2' hzz
              (Finset.mem_union.mpr (Or.inl hX1)) hlink'
              (fun z h1 h2 hX => by
                rcases Finset.mem_union.mp hX with hX' | hX'
                · exact Finset.mem_union.mpr (Or.inl (hN1 z h1 h2 hX'))
                · rw [Finset.mem_singleton] at hX'
                  exact absurd hX'.symm (up2_ne_p p q'))
              (fun z h1 h2 hY => by
                rcases Finset.mem_union.mp hY with hY' | hY'
                · exact Finset.mem_union.mpr (Or.inl (hN2 z h1 h2 hY'))
                · rw [Finset.mem_singleton] at hY'
                  exact absurd hY'.symm (up2_ne_q2 p q'))
              (fun hP => by
                rcases Finset.mem_union.mp hP with hP' | hP'
                · exact Finset.mem_union.mpr (Or.inl (hE1 hP'))
                · rw [Finset.mem_singleton] at hP'
                  exact absurd hP'.symm (hup2np1 u))
              (fun hP => by
                rcases Finset.mem_union.mp hP with hP' | hP'
                · exact Finset.mem_union.mpr (Or.inl (hE2 hP'))
                · rw [Finset.mem_singleton] at hP'
                  exact absurd hP'.symm (hup2np2 u))
              (fun h0 hP => by
                have hF0 : 0 < F := by omega
                rcases Finset.mem_union.mp hP with hP' | hP'
                · exact Finset.mem_union.mpr (Or.inl (hsafeE1 hF0 hP'))
                · rw [Finset.mem_singleton] at hP'
                  exact absurd hP'.symm (hup2np2 t))
              (fun h0 hP => by
                have hF0 : 0 < F := by omega
                rcases Finset.mem_union.mp hP with hP' | hP'
                · exact Finset.mem_union.mpr (Or.inl (hsafeE2 hF0 hP'))
                · rw [Finset.mem_singleton] at hP'
                  exact absurd hP'.symm (hup2np1 t))
              (fun h0 z hY => by
                have hF0 : 0 < F := by omega
                rcases Finset.mem_union.mp hY with hY' | hY'
                · exact Finset.mem_union.mpr (Or.inl (hsafeN hF0 z hY'))
                · rw [Finset.mem_singleton] at hY'
                  exact absurd hY'.symm (up2_ne_q2 p q'))
              (fun h0 z hX => by
                have hF0 : 0 < F := by omega
                rcases Finset.mem_union.mp hX with hX' | hX'
                · exact Finset.mem_union.mpr (Or.inl (hsafeN' hF0 z hX'))
                · rw [Finset.mem_singleton] at hX'
                  exact absurd hX'.symm (up2_ne_p p q'))
              (Finset.mem_union.mpr (Or.inl hpq))
              (by omega) hvirt2
              (hS3 {up2 p q' t} (Finset.singleton_subset_iff.mpr heT)
                (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))

end Master2s

/- ## The `K_{n+2}` assembly -/

/-- Two edges with the same left endpoint have the same right endpoint. -/
theorem sym2_same_left {m : ℕ} {x y z : Fin m} (h : s(x, y) = s(x, z)) : y = z := by
  rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

/-- `Sym2` edges are invariant under swapping the endpoints. -/
theorem sym2_swap {m : ℕ} (x y : Fin m) : s(x, y) = s(y, x) :=
  Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- The endpoints of a board edge are distinct. -/
theorem boardEdges_endpoints_ne {m : ℕ} {e : Sym2 (Fin m)} (he : e ∈ boardEdges m)
    {x y : Fin m} (heq : e = s(x, y)) : x ≠ y := by
  obtain ⟨u, v, huv, he'⟩ := mem_boardEdges_iff.mp he
  intro h0
  rw [heq, h0] at he'
  rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact huv (h1.symm.trans h2)
  · exact huv (h2.symm.trans h1)

/-- A lifted edge differs from every edge meeting one of the two special vertices. -/
theorem up2_ne_of_mem_special {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1)) {u : Sym2 (Fin n)}
    {w : Sym2 (Fin (n+2))} (hw : p ∈ w ∨ q2 p q' ∈ w) : up2 p q' u ≠ w := by
  intro hc
  obtain ⟨z, rfl⟩ := Sym2.mk_surjective u
  obtain ⟨z1, z2⟩ := z
  have hu2 : Sym2.map (emb2 p q') (s(z1, z2)) = w := hc
  simp only [Sym2.map_mk] at hu2
  rcases hw with h | h
  · have hp : p ∈ s(emb2 p q' z1, emb2 p q' z2) := by rw [hu2]; exact h
    rcases Sym2.mem_iff.mp hp with h2 | h2
    · exact (emb2_ne_p p q' z1 h2.symm).elim
    · exact (emb2_ne_p p q' z2 h2.symm).elim
  · have hq : q2 p q' ∈ s(emb2 p q' z1, emb2 p q' z2) := by rw [hu2]; exact h
    rcases Sym2.mem_iff.mp hq with h2 | h2
    · exact (emb2_ne_q2 p q' z1 h2.symm).elim
    · exact (emb2_ne_q2 p q' z2 h2.symm).elim


/-- A finite type with more elements than a `Finset` has a vertex outside it. -/
theorem exists_notMem_finset {m : ℕ} (S : Finset (Fin m)) (hm : S.card < m) :
    ∃ w : Fin m, w ∉ S := by
  by_contra hcon
  have hsub : (Finset.univ : Finset (Fin m)) ⊆ S := by
    intro x _
    by_contra hx
    exact hcon ⟨x, hx⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- Two `Sym2` edges differ when the first endpoint of one differs from both endpoints of
the other. -/
theorem sym2_ne_ne {m : ℕ} {x y z w : Fin m} (h1 : x ≠ z) (h2 : x ≠ w) : s(x, y) ≠ s(z, w) := by
  intro hc
  rcases Sym2.eq_iff.mp hc with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact h1 e1
  · exact h2 e1

/-- The board `K_{n+2}` has at least four edges when `n ≥ 3`. -/
theorem boardEdges_card_ge {n : ℕ} (hn : 3 ≤ n) : 4 ≤ (boardEdges (n+2)).card := by
  have hmem : ∀ i : Fin 4,
      s((⟨0, by omega⟩ : Fin (n+2)), ⟨i.val + 1, by omega⟩) ∈ boardEdges (n+2) := by
    intro i
    refine mem_boardEdges_iff.mpr ⟨⟨0, by omega⟩, ⟨i.val + 1, by omega⟩, ?_, rfl⟩
    intro h0
    have hv : (0 : ℕ) = i.val + 1 := congrArg Fin.val h0
    omega
  have hinj : Function.Injective
      (fun i : Fin 4 => s((⟨0, by omega⟩ : Fin (n+2)), ⟨i.val + 1, by omega⟩)) := by
    intro i j hij
    have h1 := sym2_same_left hij
    have h2 : i.val + 1 = j.val + 1 := congrArg Fin.val h1
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.image
      (fun i : Fin 4 => s((⟨0, by omega⟩ : Fin (n+2)), ⟨i.val + 1, by omega⟩))) ⊆
      boardEdges (n+2) := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact hmem i
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin] at h1
  exact h1

/-- If Alice wins the degree game on `K_n` for some `n ≥ 3`, she does not win on `K_{n+2}`
[MaSp24, Proposition 10]: after her first move `e1 = s(a, b)` Bob claims `s(a, c)` with `c`
fresh, and after her second move the position realises one of the two pairing starts `S3`,
`S4` handled by `mt2s_aux`. -/
theorem not_star_succ2 {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n+2) := by
  intro hNW
  rw [alicewins_star_unfold] at h hNW
  rcases Finset.eq_empty_or_nonempty (boardEdges (n+2)) with hbe | hne0
  · rw [hbe, Finset.card_empty] at hNW
    have hfree' : boardEdges (n+2) \ (∅ ∪ ∅) = ∅ := by rw [hbe]; simp
    exact Nat.lt_irrefl _ ((firstwins_free_empty hfree').mp hNW)
  · -- Alice's first move is some edge `e1 = s(a, b)`
    have hpos : 0 < (boardEdges (n+2)).card := Finset.card_pos.mpr hne0
    obtain ⟨j, hj⟩ : ∃ j, (boardEdges (n+2)).card = j + 1 :=
      ⟨(boardEdges (n+2)).card - 1, by omega⟩
    rw [hj, firstwins_succ, Finset.union_empty, Finset.sdiff_empty,
      if_neg (Finset.nonempty_iff_ne_empty.mp hne0), if_pos rfl] at hNW
    obtain ⟨S, hS1, hS2, hS3⟩ := hNW
    have hcard1 : S.card = 1 := move_card (by omega) hS2
    obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    have ha₀b : a₀ ∈ boardEdges (n+2) := hS1 (Finset.mem_singleton.mpr rfl)
    obtain ⟨a, b, hab, ha₀⟩ := mem_boardEdges_iff.mp ha₀b
    subst ha₀
    rw [Finset.empty_union] at hS3
    -- fresh vertices: `c` for Bob's reply, `w0` for a spare free-edge witness
    have h5 : (5 : ℕ) ≤ n + 2 := by omega
    obtain ⟨c, hcab⟩ : ∃ c : Fin (n+2), c ∉ ({a, b} : Finset (Fin (n+2))) := by
      refine exists_notMem_finset _ ?_
      have h1 := Finset.card_insert_le a ({b} : Finset (Fin (n+2)))
      simp only [Finset.card_singleton] at h1
      omega
    have hca : c ≠ a := by
      intro hce; rw [hce] at hcab
      exact hcab (Finset.mem_insert_self a {b})
    have hcb : c ≠ b := by
      intro hce; rw [hce] at hcab
      exact hcab (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin (n+2), w₀ ∉ ({a, b, c} : Finset (Fin (n+2))) := by
      refine exists_notMem_finset _ ?_
      have h1 := Finset.card_insert_le a ({b, c} : Finset (Fin (n+2)))
      have h2 := Finset.card_insert_le b ({c} : Finset (Fin (n+2)))
      simp only [Finset.card_singleton] at h1 h2
      omega
    have hw₀a : w₀ ≠ a := by
      intro hce; rw [hce] at hw₀
      exact hw₀ (Finset.mem_insert_self a {b, c})
    have hw₀b : w₀ ≠ b := by
      intro hce; rw [hce] at hw₀
      exact hw₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
    have hw₀c : w₀ ≠ c := by
      intro hce; rw [hce] at hw₀
      exact hw₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton.mpr rfl)))
    -- Bob's first move: the edge `f = s(a, c)` incident to `e1`
    have he₁free : s(a, b) ∈ boardEdges (n+2) \ (∅ ∪ ∅) := by
      rw [Finset.empty_union, Finset.sdiff_empty]; exact ha₀b
    have hfcard0 : (boardEdges (n+2) \ ({s(a, b)} ∪ ∅)).card = j := by
      rw [Finset.union_empty,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀b),
        Finset.card_singleton]; omega
    have hf1 : s(a, c) ∈ boardEdges (n+2) :=
      mem_boardEdges_iff.mpr ⟨a, c, Ne.symm hca, rfl⟩
    have hfB : s(a, c) ∈ boardEdges (n+2) \ ({s(a, b)} ∪ ∅) := by
      rw [Finset.union_empty]
      refine Finset.mem_sdiff.mpr ⟨hf1, fun hc2 => ?_⟩
      exact hcb (sym2_same_left (Finset.mem_singleton.mp hc2))
    have hfrenz1 : boardEdges (n+2) \ ({s(a, b)} ∪ ∅) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨s(a, c), hfB⟩
    have hfcardpos : 0 < (boardEdges (n+2) \ ({s(a, b)} ∪ ∅)).card :=
      Finset.card_pos.mpr ⟨s(a, c), hfB⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [firstwins_succ] at hS3
    rw [if_neg hfrenz1, if_neg Bool.false_ne_true] at hS3
    -- Bob's first move `s(a, c)` at his turn
    have hreal2 := hS3 {s(a, c)} (Finset.singleton_subset_iff.mpr hfB)
      (by rw [Finset.card_singleton, Nat.min_eq_left hfcardpos])
    rw [Finset.empty_union] at hreal2
    -- Alice's second move: unroll and pick the single edge `e2`
    have hfcard1 : (boardEdges (n+2) \ ({s(a, b)} ∪ {s(a, c)})).card = i := by
      have h1 := free_right_card hfB
      rw [hfcard0] at h1
      rw [Finset.empty_union] at h1
      exact h1
    have hw₀free : s(a, w₀) ∈ boardEdges (n+2) \ ({s(a, b)} ∪ {s(a, c)}) := by
      refine Finset.mem_sdiff.mpr
        ⟨mem_boardEdges_iff.mpr ⟨a, w₀, Ne.symm hw₀a, rfl⟩, ?_⟩
      intro hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hw₀b (sym2_same_left (Finset.mem_singleton.mp hc))
      · exact hw₀c (sym2_same_left (Finset.mem_singleton.mp hc))
    have hfrenz2 : boardEdges (n+2) \ ({s(a, b)} ∪ {s(a, c)}) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨s(a, w₀), hw₀free⟩
    have hfcardpos2 : 0 < (boardEdges (n+2) \ ({s(a, b)} ∪ {s(a, c)})).card :=
      Finset.card_pos.mpr ⟨s(a, w₀), hw₀free⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [firstwins_succ] at hreal2
    rw [if_neg hfrenz2, if_pos rfl] at hreal2
    obtain ⟨S₂, hS₂1, hS₂2, hS₂3⟩ := hreal2
    have hS₂card : S₂.card = 1 := by
      rw [hS₂2, Nat.min_eq_left hfcardpos2]
    obtain ⟨e₂, rfl⟩ := Finset.card_eq_one.mp hS₂card
    obtain ⟨he₂bd, he₂nu⟩ := Finset.mem_sdiff.mp
      (hS₂1 (Finset.mem_singleton.mpr rfl))
    -- decompose `e2 = s(u, v)` and classify by its endpoints in `{a, b, c}`
    obtain ⟨u, v, huv, he₂eq⟩ := mem_boardEdges_iff.mp he₂bd
    have he₂sd : e₂ ∈ boardEdges (n+2) \ ({s(a, b)} ∪ {s(a, c)}) :=
      Finset.mem_sdiff.mpr ⟨he₂bd, he₂nu⟩
    have h₁ : e₂ ≠ s(a, b) := fun hc =>
      he₂nu (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hc)))
    have h₂ : e₂ ≠ s(a, c) := fun hc =>
      he₂nu (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hc)))
    -- free-edge count after Alice's second move, and the unroll of Bob's second turn
    have hfree2 : (boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)})).card = k := by
      have hx := free_left_card he₂sd
      rw [hfcard1] at hx
      omega
    have hpos3 : 0 < (boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)})).card := by
      have hcardge := boardEdges_card_ge hn
      omega
    have hne3 : boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hpos3)
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, k = ℓ + 1 := ⟨k - 1, by omega⟩
    rw [firstwins_succ] at hS₂3
    rw [if_neg hne3, if_neg Bool.false_ne_true] at hS₂3
    -- Shared assembly: from the shape data of one of the five cases, run `mt2s_aux`.
    have finish : ∀ (p : Fin (n+2)) (q' : Fin (n+1)) (z1 z2 : Fin n)
        (p1 p2 : Sym2 (Fin (n+2))) (t : Sym2 (Fin n)) (g : Sym2 (Fin (n+2))),
        X2 p q' z1 = s(a, b) →
        (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧ e₂ = Y2 p q' z2) ∨
          (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧ e₂ = X2 p q' z2) →
        z1 ≠ z2 →
        (∀ z : Fin n, Y2 p q' z ∉ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2))))) →
        (∀ z : Fin n, X2 p q' z ∉ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2))))) →
        Disjoint ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) ({s(a, c)} ∪ {g}) →
        g ∈ boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) →
        t ∈ boardEdges n →
        (∀ x ∈ boardEdges n,
            x ∈ (∅ : Finset (Sym2 (Fin n))) ↔
              up2 p q' x ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))) →
        (∀ x ∈ boardEdges n,
            x ∈ ({t} : Finset (Sym2 (Fin n))) ↔
              up2 p q' x ∈ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2))))) →
        s(p, q2 p q') ∈ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2)))) →
        False := by
      intro p q' z1 z2 p1 p2 t g hX1eq hshape hzz hY2nB hX2nB hdisj hgfree htv ham hbm hpqB
      -- fuel and the real-game node after Bob's second move
      have hfree : (boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ ({s(a, c)} ∪ {g}))).card = ℓ := by
        have h1 := free_right_card hgfree
        rw [hfree2] at h1
        omega
      have hgcard : ({g} : Finset (Sym2 (Fin (n+2)))).card
          = min 1 (boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)})).card := by
        rw [Finset.card_singleton, Nat.min_eq_left hpos3]
      have node := hS₂3 {g} (Finset.singleton_subset_iff.mpr hgfree) hgcard
      -- virtual bookkeeping: `a = ∅`, `b = {t}`, fuel `(boardEdges n).card - 1`
      have haBd : (∅ : Finset (Sym2 (Fin n))) ⊆ boardEdges n := Finset.empty_subset _
      have hdisjv : Disjoint (∅ : Finset (Sym2 (Fin n))) ({t} : Finset (Sym2 (Fin n))) :=
        Finset.disjoint_singleton_right.mpr (Finset.notMem_empty t)
      have hbposn : 0 < (boardEdges n).card :=
        Finset.card_pos.mpr (boardEdges_nonempty (by omega))
      obtain ⟨N, hN⟩ : ∃ N, (boardEdges n).card = N + 1 :=
        ⟨(boardEdges n).card - 1, by omega⟩
      have hF : (boardEdges n \ ({t} ∪ ∅)).card = N := by
        rw [Finset.union_empty,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr htv),
          Finset.card_singleton]
        omega
      rw [hN] at h
      have hvirt : FirstWins n 1 1 (winS n) N false {t} ∅ := firstwins_forcing h htv
      have hcard : ({t} : Finset (Sym2 (Fin n))).card ≤ (∅ : Finset (Sym2 (Fin n))).card + 1 := by
        simp
      -- the two fixed Alice edges and the link shape
      have hX1 : X2 p q' z1 ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        rw [hX1eq]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr rfl))
      have hlink : (p1 = X2 p q' z2 ∧ p2 = Y2 p q' z1 ∧
            Y2 p q' z2 ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))) ∨
          (p1 = Y2 p q' z1 ∧ p2 = Y2 p q' z2 ∧
            X2 p q' z2 ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))) := by
        rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
        · refine Or.inl ⟨s1, s2, ?_⟩
          rw [← s3]
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        · refine Or.inr ⟨s1, s2, ?_⟩
          rw [← s3]
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
      have hAchar : ∀ w ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))),
          w = X2 p q' z1 ∨ w = e₂ := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact Or.inl (by rw [hX1eq]; exact Finset.mem_singleton.mp hw)
        · exact Or.inr (Finset.mem_singleton.mp hw)
      -- the relation hypotheses of `mt2s_aux`; all antecedents are refuted
      have hN1 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 →
          X2 p q' z ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) →
          Y2 p q' z ∈ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hne1 hne2 hX
        rcases hAchar _ hX with hw | hw
        · exact absurd (X2_inj p q' hw) hne1
        · rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
          · exact absurd (hw.trans s3) (X2_ne_Y2 p q' z z2)
          · exact absurd (X2_inj p q' (hw.trans s3)) hne2
      have hN2 : ∀ z : Fin n, z ≠ z1 → z ≠ z2 →
          Y2 p q' z ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) →
          X2 p q' z ∈ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hne1 hne2 hY
        rcases hAchar _ hY with hw | hw
        · exact absurd hw (X2_ne_Y2 p q' z1 z).symm
        · rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
          · exact absurd (Y2_inj p q' (hw.trans s3)) hne2
          · exact absurd (hw.trans s3) (X2_ne_Y2 p q' z2 z).symm
      have hp1nA : p1 ∉ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro hp
        rcases hAchar _ hp with hw | hw
        · rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
          · exact hzz (X2_inj p q' (s1.symm.trans hw)).symm
          · exact absurd (s1.symm.trans hw) (X2_ne_Y2 p q' z1 z1).symm
        · rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
          · exact absurd (s1.symm.trans (hw.trans s3)) (X2_ne_Y2 p q' z2 z2)
          · exact absurd (s1.symm.trans (hw.trans s3)) (X2_ne_Y2 p q' z2 z1).symm
      have hp2nA : p2 ∉ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro hp
        rcases hAchar _ hp with hw | hw
        · rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
          · exact absurd (s2.symm.trans hw) (X2_ne_Y2 p q' z1 z1).symm
          · exact absurd (s2.symm.trans hw) (X2_ne_Y2 p q' z1 z2).symm
        · rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
          · exact hzz (Y2_inj p q' (s2.symm.trans (hw.trans s3)))
          · exact absurd (s2.symm.trans (hw.trans s3)) (X2_ne_Y2 p q' z2 z2).symm
      have hp2nB : p2 ∉ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2)))) := by
        rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
        · intro hp
          rw [s2] at hp
          exact hY2nB z1 hp
        · intro hp
          rw [s2] at hp
          exact hY2nB z2 hp
      have hp1nB : p1 ∉ ({s(a, c)} ∪ {g} : Finset (Sym2 (Fin (n+2)))) := by
        rcases hshape with ⟨s1, s2, s3⟩ | ⟨s1, s2, s3⟩
        · intro hp
          rw [s1] at hp
          exact hX2nB z2 hp
        · intro hp
          rw [s1] at hp
          exact hY2nB z1 hp
      exact mt2s_aux p q' hn z1 z2 p1 p2 ℓ hfree ham hbm haBd hdisj hdisjv hF hzz hX1 hlink
        hN1 hN2 (fun hp => absurd hp hp1nA) (fun hp => absurd hp hp2nA)
        (fun _ hp => absurd hp hp2nB) (fun _ hp => absurd hp hp1nB)
        (fun _ z hY => absurd hY (hY2nB z)) (fun _ z hX => absurd hX (hX2nB z))
        hpqB hcard hvirt node
    -- The five cases for Alice's second move.
    have caseA : ∀ x : Fin (n+2), e₂ = s(a, x) → False := by
      intro x heq
      have hxa : a ≠ x := boardEdges_endpoints_ne he₂bd heq
      have hxb : x ≠ b := by
        intro h0
        exact h₁ (heq.trans (by rw [h0]))
      have hxc : x ≠ c := by
        intro h0
        exact h₂ (heq.trans (by rw [h0]))
      have habc : s(a, b) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hcb h2.symm
        · exact hca h1.symm
      have hng1 : s(b, x) ≠ s(a, b) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hab.symm h1
        · exact hxa h2.symm
      have hng2 : s(b, x) ≠ e₂ := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab h1.symm
        · exact hxb h1.symm
      have hng3 : s(b, x) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab h1.symm
        · exact hcb.symm h1
      obtain ⟨q', hq'⟩ : ∃ q' : Fin (n+1), q2 a q' = c := Fin.exists_succAbove_eq_iff.mpr hca
      have hbq : b ≠ q2 a q' := by rw [hq']; exact hcb.symm
      have hax : x ≠ q2 a q' := by rw [hq']; exact hxc
      obtain ⟨z1, hz1⟩ := emb2_range a q' (Ne.symm hab) hbq
      obtain ⟨z2, hz2⟩ := emb2_range a q' (Ne.symm hxa) hax
      have hzz : z1 ≠ z2 := by
        intro h0
        exact hxb (by rw [← hz1, ← hz2, h0])
      have hX1eq : X2 a q' z1 = s(a, b) := by
        show s(a, emb2 a q' z1) = s(a, b)
        rw [hz1]
      have hX2e : X2 a q' z2 = e₂ := by
        show s(a, emb2 a q' z2) = e₂
        rw [hz2, heq]
      have hY2nB : ∀ z : Fin n,
          Y2 a q' z ∉ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h0 := Y2_ne_PQ a q' z
          rw [hq'] at h0
          exact h0 (Finset.mem_singleton.mp hc)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hcb (hq'.symm.trans h1)
          · exact hxc (h1.symm.trans hq')
      have hX2nB : ∀ z : Fin n,
          X2 a q' z ∉ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h0 := X2_ne_PQ a q' z
          rw [hq'] at h0
          exact h0 (Finset.mem_singleton.mp hc)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hab h1
          · exact hxa h1
      have hgfree : s(b, x) ∈ boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) := by
        refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨b, x, hxb.symm, rfl⟩, ?_⟩
        intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact hng1 (Finset.mem_singleton.mp hc)
          · exact hng2 (Finset.mem_singleton.mp hc)
        · exact hng3 (Finset.mem_singleton.mp hc)
      have hdisj : Disjoint ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))
          ({s(a, c)} ∪ {s(b, x)}) := by
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr habc,
            Finset.disjoint_singleton.mpr (Ne.symm hng1)⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h₂,
            Finset.disjoint_singleton.mpr (Ne.symm hng2)⟩
      have htv : s(z1, z2) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z1, z2, hzz, rfl⟩
      have hupg : up2 a q' s(z1, z2) = s(b, x) := by
        show Sym2.map (emb2 a q') s(z1, z2) = s(b, x)
        rw [Sym2.map_mk, hz1, hz2]
      have ham : ∀ y ∈ boardEdges n, y ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up2 a q' y ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro h0
          exact absurd h0 (Finset.notMem_empty y)
        · intro hc
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p a q' hc).elim
          · rw [Finset.mem_singleton] at hc
            rw [heq] at hc
            exact (up2_ne_p a q' hc).elim
      have hbm : ∀ y ∈ boardEdges n, y ∈ ({s(z1, z2)} : Finset (Sym2 (Fin n))) ↔
          up2 a q' y ∈ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro hc
          rw [Finset.mem_singleton] at hc
          subst hc
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hupg))
        · intro hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p a q' hc).elim
          · rw [Finset.mem_singleton] at hc
            exact up2_inj a q' (hc.trans hupg.symm)
      have hpqB : s(a, q2 a q') ∈ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr ?_))
        rw [hq']
      exact finish a q' z1 z2 (Y2 a q' z1) (Y2 a q' z2) s(z1, z2) s(b, x)
        hX1eq (Or.inr ⟨rfl, rfl, hX2e.symm⟩) hzz hY2nB hX2nB hdisj hgfree htv ham hbm hpqB
    have caseB : ∀ x : Fin (n+2), e₂ = s(c, x) → x ≠ b → False := by
      intro x heq hxb
      have hxc : c ≠ x := boardEdges_endpoints_ne he₂bd heq
      have hxnA : x ≠ a := by
        intro h0
        exact h₂ (by rw [heq, h0, sym2_swap])
      have habc : s(a, b) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hcb h2.symm
        · exact hca h1.symm
      have hng1 : s(b, x) ≠ s(a, b) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hab.symm h1
        · exact hxnA h2
      have hng2 : s(b, x) ≠ e₂ := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hcb.symm h1
        · exact hxb h1.symm
      have hng3 : s(b, x) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab h1.symm
        · exact hcb.symm h1
      obtain ⟨q', hq'⟩ : ∃ q' : Fin (n+1), q2 a q' = c := Fin.exists_succAbove_eq_iff.mpr hca
      have hbq : b ≠ q2 a q' := by rw [hq']; exact hcb.symm
      have hax : x ≠ q2 a q' := by rw [hq']; exact hxc.symm
      obtain ⟨z1, hz1⟩ := emb2_range a q' (Ne.symm hab) hbq
      obtain ⟨z2, hz2⟩ := emb2_range a q' hxnA hax
      have hzz : z1 ≠ z2 := by
        intro h0
        exact hxb (by rw [← hz1, ← hz2, h0])
      have hX1eq : X2 a q' z1 = s(a, b) := by
        show s(a, emb2 a q' z1) = s(a, b)
        rw [hz1]
      have hY2e : Y2 a q' z2 = e₂ := by
        show s(q2 a q', emb2 a q' z2) = e₂
        rw [hq', hz2, heq]
      have hY2nB : ∀ z : Fin n,
          Y2 a q' z ∉ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h0 := Y2_ne_PQ a q' z
          rw [hq'] at h0
          exact h0 (Finset.mem_singleton.mp hc)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hcb (hq'.symm.trans h1)
          · exact hxc (hq'.symm.trans h1)
      have hX2nB : ∀ z : Fin n,
          X2 a q' z ∉ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h0 := X2_ne_PQ a q' z
          rw [hq'] at h0
          exact h0 (Finset.mem_singleton.mp hc)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hab h1
          · exact hxnA h1.symm
      have hgfree : s(b, x) ∈ boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) := by
        refine Finset.mem_sdiff.mpr ⟨mem_boardEdges_iff.mpr ⟨b, x, hxb.symm, rfl⟩, ?_⟩
        intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact hng1 (Finset.mem_singleton.mp hc)
          · exact hng2 (Finset.mem_singleton.mp hc)
        · exact hng3 (Finset.mem_singleton.mp hc)
      have hdisj : Disjoint ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))
          ({s(a, c)} ∪ {s(b, x)}) := by
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr habc,
            Finset.disjoint_singleton.mpr (Ne.symm hng1)⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h₂,
            Finset.disjoint_singleton.mpr (Ne.symm hng2)⟩
      have htv : s(z1, z2) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨z1, z2, hzz, rfl⟩
      have hupg : up2 a q' s(z1, z2) = s(b, x) := by
        show Sym2.map (emb2 a q') s(z1, z2) = s(b, x)
        rw [Sym2.map_mk, hz1, hz2]
      have ham : ∀ y ∈ boardEdges n, y ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up2 a q' y ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro h0
          exact absurd h0 (Finset.notMem_empty y)
        · intro hc
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p a q' hc).elim
          · rw [Finset.mem_singleton] at hc
            rw [heq] at hc
            rw [← hq'] at hc
            exact (up2_ne_q2 a q' hc).elim
      have hbm : ∀ y ∈ boardEdges n, y ∈ ({s(z1, z2)} : Finset (Sym2 (Fin n))) ↔
          up2 a q' y ∈ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro hc
          rw [Finset.mem_singleton] at hc
          subst hc
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hupg))
        · intro hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p a q' hc).elim
          · rw [Finset.mem_singleton] at hc
            exact up2_inj a q' (hc.trans hupg.symm)
      have hpqB : s(a, q2 a q') ∈ ({s(a, c)} ∪ {s(b, x)} : Finset (Sym2 (Fin (n+2)))) := by
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr ?_))
        rw [hq']
      exact finish a q' z1 z2 (X2 a q' z2) (Y2 a q' z1) s(z1, z2) s(b, x)
        hX1eq (Or.inl ⟨rfl, rfl, hY2e.symm⟩) hzz hY2nB hX2nB hdisj hgfree htv ham hbm hpqB
    have caseC : e₂ = s(b, c) → False := by
      intro heq
      -- choose `p := b`, `q2 := w0`; lift `a` and `c` to the sub-board
      obtain ⟨q', hq'⟩ : ∃ q' : Fin (n+1), q2 b q' = w₀ :=
        Fin.exists_succAbove_eq_iff.mpr hw₀b
      obtain ⟨z1, hz1⟩ := emb2_range b q' hab (by rw [hq']; exact hw₀a.symm)
      obtain ⟨z2, hz2⟩ := emb2_range b q' hcb (by rw [hq']; exact hw₀c.symm)
      have hzz : z1 ≠ z2 := by
        intro h0
        exact hca (by rw [← hz1, ← hz2, h0])
      -- the virtual edge `t0` lifting `s(a, c)`
      have hbt : b ∉ s(a, c) := by
        intro h0
        rcases Sym2.mem_iff.mp h0 with h1 | h1
        · exact hab h1.symm
        · exact hcb.symm h1
      have hwt : w₀ ∉ s(a, c) := by
        intro h0
        rcases Sym2.mem_iff.mp h0 with h1 | h1
        · exact hw₀a h1
        · exact hw₀c h1
      obtain ⟨t₀, ht₀b, ht₀eq⟩ := sub_of_not2 b q' hf1 hbt (by rw [hq']; exact hwt)
      have hX1eq : X2 b q' z1 = s(a, b) := by
        show s(b, emb2 b q' z1) = s(a, b)
        rw [hz1, sym2_swap]
      have hX2e : X2 b q' z2 = e₂ := by
        show s(b, emb2 b q' z2) = e₂
        rw [hz2, heq]
      have hY2nB : ∀ z : Fin n,
          Y2 b q' z ∉ ({s(a, c)} ∪ {s(b, w₀)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hw₀a (by rw [← hq']; exact h1)
          · exact hw₀c (by rw [← hq']; exact h1)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hw₀b (by rw [← hq']; exact h1)
          · exact emb2_ne_p b q' z h2
      have hX2nB : ∀ z : Fin n,
          X2 b q' z ∉ ({s(a, c)} ∪ {s(b, w₀)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hab h1.symm
          · exact hcb.symm h1
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact emb2_ne_q2 b q' z (by rw [hq']; exact h2)
          · exact hw₀b h1.symm
      have habc : s(a, b) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hcb h2.symm
        · exact hca h1.symm
      have hng1 : s(b, w₀) ≠ s(a, b) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hab h1.symm
        · exact hw₀a h2
      have hng2 : s(b, w₀) ≠ e₂ := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hw₀c h2
        · exact hcb.symm h1
      have hng3 : s(b, w₀) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab h1.symm
        · exact hcb.symm h1
      have hnge : e₂ ≠ s(b, w₀) := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hw₀c h2.symm
        · exact hw₀b h1.symm
      have hgfree : s(b, w₀) ∈ boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) := by
        refine Finset.mem_sdiff.mpr
          ⟨mem_boardEdges_iff.mpr ⟨b, w₀, hw₀b.symm, rfl⟩, ?_⟩
        intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact hng1 (Finset.mem_singleton.mp hc)
          · exact hng2 (Finset.mem_singleton.mp hc)
        · exact hng3 (Finset.mem_singleton.mp hc)
      have hdisj : Disjoint ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))
          ({s(a, c)} ∪ {s(b, w₀)}) := by
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr habc,
            Finset.disjoint_singleton.mpr (Ne.symm hng1)⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h₂,
            Finset.disjoint_singleton.mpr hnge⟩
      have ham : ∀ y ∈ boardEdges n, y ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up2 b q' y ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro h0
          exact absurd h0 (Finset.notMem_empty y)
        · intro hc
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            rw [sym2_swap] at hc
            exact (up2_ne_p b q' hc).elim
          · rw [Finset.mem_singleton] at hc
            rw [heq] at hc
            exact (up2_ne_p b q' hc).elim
      have hbm : ∀ y ∈ boardEdges n, y ∈ ({t₀} : Finset (Sym2 (Fin n))) ↔
          up2 b q' y ∈ ({s(a, c)} ∪ {s(b, w₀)} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro hc
          rw [Finset.mem_singleton] at hc
          subst hc
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr ht₀eq))
        · intro hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact up2_inj b q' (hc.trans ht₀eq.symm)
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p b q' hc).elim
      have hpqB : s(b, q2 b q') ∈ ({s(a, c)} ∪ {s(b, w₀)} : Finset (Sym2 (Fin (n+2)))) := by
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        rw [hq']
      exact finish b q' z1 z2 (Y2 b q' z1) (Y2 b q' z2) t₀ s(b, w₀)
        hX1eq (Or.inr ⟨rfl, rfl, hX2e.symm⟩) hzz hY2nB hX2nB hdisj hgfree ht₀b ham hbm hpqB
    have caseD : ∀ x : Fin (n+2), e₂ = s(b, x) → x ≠ c → False := by
      intro x heq hxc
      have hxnA : x ≠ a := by
        intro h0
        exact h₁ (by rw [heq, h0, sym2_swap])
      have hxb : b ≠ x := boardEdges_endpoints_ne he₂bd heq
      -- a fresh vertex outside `{a, b, c, x}`
      have hcard4 : ({a, b, c, x} : Finset (Fin (n+2))).card ≤ 4 := by
        have h1 := Finset.card_insert_le a ({b, c, x} : Finset (Fin (n+2)))
        have h2 := Finset.card_insert_le b ({c, x} : Finset (Fin (n+2)))
        have h3 := Finset.card_insert_le c ({x} : Finset (Fin (n+2)))
        simp only [Finset.card_singleton] at h1 h2 h3
        omega
      have hxnu : x ∉ ({a, b, c} : Finset (Fin (n+2))) := by
        intro hc
        simp only [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with h | h | h
        exacts [hxnA h, hxb.symm h, hxc h]
      obtain ⟨w, hw⟩ := exists_notMem_finset ({a, b, c, x} : Finset (Fin (n+2)))
        (by omega)
      have hwa : w ≠ a := by
        intro hce; rw [hce] at hw
        exact hw (Finset.mem_insert_self a ({b, c, x} : Finset (Fin (n+2))))
      have hwb : w ≠ b := by
        intro hce; rw [hce] at hw
        exact hw (Finset.mem_insert_of_mem
          (Finset.mem_insert_self b ({c, x} : Finset (Fin (n+2)))))
      have hwc : w ≠ c := by
        intro hce; rw [hce] at hw
        exact hw (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self c ({x} : Finset (Fin (n+2))))))
      have hwx : w ≠ x := by
        intro hce; rw [hce] at hw
        exact hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))))
      -- lift data with `p := b`, `q2 := w`
      obtain ⟨q', hq'⟩ : ∃ q' : Fin (n+1), q2 b q' = w :=
        Fin.exists_succAbove_eq_iff.mpr hwb
      obtain ⟨z1, hz1⟩ := emb2_range b q' hab (by rw [hq']; exact hwa.symm)
      obtain ⟨z2, hz2⟩ := emb2_range b q' hxb.symm (by rw [hq']; exact hwx.symm)
      have hzz : z1 ≠ z2 := by
        intro h0
        exact hxnA (by rw [← hz1, ← hz2, h0])
      have hbt : b ∉ s(a, c) := by
        intro h0
        rcases Sym2.mem_iff.mp h0 with h1 | h1
        · exact hab h1.symm
        · exact hcb.symm h1
      have hwt : w ∉ s(a, c) := by
        intro h0
        rcases Sym2.mem_iff.mp h0 with h1 | h1
        · exact hwa h1
        · exact hwc h1
      obtain ⟨t₀, ht₀b, ht₀eq⟩ := sub_of_not2 b q' hf1 hbt (by rw [hq']; exact hwt)
      have hX1eq : X2 b q' z1 = s(a, b) := by
        show s(b, emb2 b q' z1) = s(a, b)
        rw [hz1, sym2_swap]
      have hX2e : X2 b q' z2 = e₂ := by
        show s(b, emb2 b q' z2) = e₂
        rw [hz2, heq]
      have hY2nB : ∀ z : Fin n,
          Y2 b q' z ∉ ({s(a, c)} ∪ {s(b, w)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hwa (by rw [← hq']; exact h1)
          · exact hwc (by rw [← hq']; exact h1)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hwb (by rw [← hq']; exact h1)
          · exact emb2_ne_p b q' z h2
      have hX2nB : ∀ z : Fin n,
          X2 b q' z ∉ ({s(a, c)} ∪ {s(b, w)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hab h1.symm
          · exact hcb.symm h1
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact emb2_ne_q2 b q' z (by rw [hq']; exact h2)
          · exact hwb h1.symm
      have habc : s(a, b) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hcb h2.symm
        · exact hca h1.symm
      have hng1 : s(b, w) ≠ s(a, b) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hab h1.symm
        · exact hwa h2
      have hng2 : s(b, w) ≠ e₂ := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hwx h2
        · exact hxb h1
      have hng3 : s(b, w) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab h1.symm
        · exact hcb.symm h1
      have hnge : e₂ ≠ s(b, w) := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hwx h2.symm
        · exact hwb h1.symm
      have hgfree : s(b, w) ∈ boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) := by
        refine Finset.mem_sdiff.mpr
          ⟨mem_boardEdges_iff.mpr ⟨b, w, hwb.symm, rfl⟩, ?_⟩
        intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact hng1 (Finset.mem_singleton.mp hc)
          · exact hng2 (Finset.mem_singleton.mp hc)
        · exact hng3 (Finset.mem_singleton.mp hc)
      have hdisj : Disjoint ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))
          ({s(a, c)} ∪ {s(b, w)}) := by
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr habc,
            Finset.disjoint_singleton.mpr (Ne.symm hng1)⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h₂,
            Finset.disjoint_singleton.mpr hnge⟩
      have ham : ∀ y ∈ boardEdges n, y ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up2 b q' y ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro h0
          exact absurd h0 (Finset.notMem_empty y)
        · intro hc
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            rw [sym2_swap] at hc
            exact (up2_ne_p b q' hc).elim
          · rw [Finset.mem_singleton] at hc
            rw [heq] at hc
            exact (up2_ne_p b q' hc).elim
      have hbm : ∀ y ∈ boardEdges n, y ∈ ({t₀} : Finset (Sym2 (Fin n))) ↔
          up2 b q' y ∈ ({s(a, c)} ∪ {s(b, w)} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro hc
          rw [Finset.mem_singleton] at hc
          subst hc
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr ht₀eq))
        · intro hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact up2_inj b q' (hc.trans ht₀eq.symm)
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p b q' hc).elim
      have hpqB : s(b, q2 b q') ∈ ({s(a, c)} ∪ {s(b, w)} : Finset (Sym2 (Fin (n+2)))) := by
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        rw [hq']
      exact finish b q' z1 z2 (Y2 b q' z1) (Y2 b q' z2) t₀ s(b, w)
        hX1eq (Or.inr ⟨rfl, rfl, hX2e.symm⟩) hzz hY2nB hX2nB hdisj hgfree ht₀b ham hbm hpqB
    have caseE : ∀ d e : Fin (n+2), e₂ = s(d, e) →
        d ∉ ({a, b, c} : Finset (Fin (n+2))) →
        e ∉ ({a, b, c} : Finset (Fin (n+2))) → False := by
      intro d e heq hd he'
      have hda : d ≠ a := by
        intro h0; rw [h0] at hd
        exact hd (Finset.mem_insert_self a ({b, c} : Finset (Fin (n+2))))
      have hdb : d ≠ b := by
        intro h0; rw [h0] at hd
        exact hd (Finset.mem_insert_of_mem
          (Finset.mem_insert_self b ({c} : Finset (Fin (n+2)))))
      have hdc : d ≠ c := by
        intro h0; rw [h0] at hd
        exact hd (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)))
      have hea : e ≠ a := by
        intro h0; rw [h0] at he'
        exact he' (Finset.mem_insert_self a ({b, c} : Finset (Fin (n+2))))
      have heb : e ≠ b := by
        intro h0; rw [h0] at he'
        exact he' (Finset.mem_insert_of_mem
          (Finset.mem_insert_self b ({c} : Finset (Fin (n+2)))))
      have hde : d ≠ e := boardEdges_endpoints_ne he₂bd heq
      -- lift data with `p := b`, `q2 := d`
      obtain ⟨q', hq'⟩ : ∃ q' : Fin (n+1), q2 b q' = d :=
        Fin.exists_succAbove_eq_iff.mpr hdb
      obtain ⟨z1, hz1⟩ := emb2_range b q' hab (by rw [hq']; exact hda.symm)
      obtain ⟨z2, hz2⟩ := emb2_range b q' heb (by rw [hq']; exact hde.symm)
      have hzz : z1 ≠ z2 := by
        intro h0
        exact hea (by rw [← hz1, ← hz2, h0])
      have hbt : b ∉ s(a, c) := by
        intro h0
        rcases Sym2.mem_iff.mp h0 with h1 | h1
        · exact hab h1.symm
        · exact hcb.symm h1
      have hdt : d ∉ s(a, c) := by
        intro h0
        rcases Sym2.mem_iff.mp h0 with h1 | h1
        · exact hda h1
        · exact hdc h1
      obtain ⟨t₀, ht₀b, ht₀eq⟩ := sub_of_not2 b q' hf1 hbt (by rw [hq']; exact hdt)
      have hX1eq : X2 b q' z1 = s(a, b) := by
        show s(b, emb2 b q' z1) = s(a, b)
        rw [hz1, sym2_swap]
      have hY2e : Y2 b q' z2 = e₂ := by
        show s(q2 b q', emb2 b q' z2) = e₂
        rw [hq', hz2, heq]
      have hY2nB : ∀ z : Fin n,
          Y2 b q' z ∉ ({s(a, c)} ∪ {s(b, d)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hda (hq'.symm.trans h1)
          · exact hdc (hq'.symm.trans h1)
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hdb (hq'.symm.trans h1)
          · exact emb2_ne_p b q' z h2
      have hX2nB : ∀ z : Fin n,
          X2 b q' z ∉ ({s(a, c)} ∪ {s(b, d)} : Finset (Sym2 (Fin (n+2)))) := by
        intro z hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hab h1.symm
          · exact hcb.symm h1
        · rw [Finset.mem_singleton] at hc
          rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact emb2_ne_q2 b q' z (by rw [hq']; exact h2)
          · exact hdb h1.symm
      have habc : s(a, b) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hcb h2.symm
        · exact hca h1.symm
      have hng1 : s(b, d) ≠ s(a, b) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hab h1.symm
        · exact hda h2
      have hng2 : s(b, d) ≠ e₂ := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hdb h1.symm
        · exact heb h1.symm
      have hng3 : s(b, d) ≠ s(a, c) := by
        intro h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab h1.symm
        · exact hcb.symm h1
      have hnge : e₂ ≠ s(b, d) := by
        intro h0
        rw [heq] at h0
        rcases Sym2.eq_iff.mp h0 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hdb h1
        · exact heb h2
      have hgfree : s(b, d) ∈ boardEdges (n+2) \ (({s(a, b)} ∪ {e₂}) ∪ {s(a, c)}) := by
        refine Finset.mem_sdiff.mpr
          ⟨mem_boardEdges_iff.mpr ⟨b, d, hdb.symm, rfl⟩, ?_⟩
        intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact hng1 (Finset.mem_singleton.mp hc)
          · exact hng2 (Finset.mem_singleton.mp hc)
        · exact hng3 (Finset.mem_singleton.mp hc)
      have hdisj : Disjoint ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2))))
          ({s(a, c)} ∪ {s(b, d)}) := by
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr habc,
            Finset.disjoint_singleton.mpr (Ne.symm hng1)⟩
        · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr h₂,
            Finset.disjoint_singleton.mpr hnge⟩
      have ham : ∀ y ∈ boardEdges n, y ∈ (∅ : Finset (Sym2 (Fin n))) ↔
          up2 b q' y ∈ ({s(a, b)} ∪ {e₂} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro h0
          exact absurd h0 (Finset.notMem_empty y)
        · intro hc
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            rw [sym2_swap] at hc
            exact (up2_ne_p b q' hc).elim
          · rw [Finset.mem_singleton] at hc
            rw [heq] at hc
            rw [← hq'] at hc
            exact (up2_ne_q2 b q' hc).elim
      have hbm : ∀ y ∈ boardEdges n, y ∈ ({t₀} : Finset (Sym2 (Fin n))) ↔
          up2 b q' y ∈ ({s(a, c)} ∪ {s(b, d)} : Finset (Sym2 (Fin (n+2)))) := by
        intro y _
        constructor
        · intro hc
          rw [Finset.mem_singleton] at hc
          subst hc
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr ht₀eq))
        · intro hc
          rw [Finset.mem_singleton]
          rcases Finset.mem_union.mp hc with hc | hc
          · rw [Finset.mem_singleton] at hc
            exact up2_inj b q' (hc.trans ht₀eq.symm)
          · rw [Finset.mem_singleton] at hc
            exact (up2_ne_p b q' hc).elim
      have hpqB : s(b, q2 b q') ∈ ({s(a, c)} ∪ {s(b, d)} : Finset (Sym2 (Fin (n+2)))) := by
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        rw [hq']
      exact finish b q' z1 z2 (X2 b q' z2) (Y2 b q' z1) t₀ s(b, d)
        hX1eq (Or.inl ⟨rfl, rfl, hY2e.symm⟩) hzz hY2nB hX2nB hdisj hgfree ht₀b ham hbm hpqB
    -- Dispatch on the endpoints of `e2` against `{a, b, c}`.
    by_cases hua : u = a
    · exact caseA v (he₂eq.trans (by rw [hua]))
    by_cases hub : u = b
    · by_cases hvc : v = c
      · exact caseC (he₂eq.trans (by rw [hub, hvc]))
      · exact caseD v (he₂eq.trans (by rw [hub])) hvc
    by_cases huc : u = c
    · by_cases hvb : v = b
      · exact caseC (he₂eq.trans (by rw [huc, hvb, sym2_swap]))
      · exact caseB v (he₂eq.trans (by rw [huc])) hvb
    by_cases hva : v = a
    · exact caseA u (he₂eq.trans (by rw [hva, sym2_swap]))
    by_cases hvb : v = b
    · exact caseD u (he₂eq.trans (by rw [hvb, sym2_swap])) huc
    by_cases hvc : v = c
    · exact caseB u (he₂eq.trans (by rw [hvc, sym2_swap])) hub
    · have hnu : u ∉ ({a, b, c} : Finset (Fin (n+2))) := by
        intro hc
        simp only [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with h | h | h
        exacts [hua h, hub h, huc h]
      have hnv : v ∉ ({a, b, c} : Finset (Fin (n+2))) := by
        intro hc
        simp only [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with h | h | h
        exacts [hva h, hvb h, hvc h]
      exact caseE u v he₂eq hnu hnv

end Erdos778Proof

/-- Bob steals Alice's winning strategy: if Alice wins the degree game on `K_n` for some `n ≥ 3`,
then Bob wins it on `K_{n+1}` and on `K_{n+2}` [MaSp24, Propositions 9 and 10]. -/
theorem star_succ_proof {n : ℕ} (hn : 3 ≤ n) (h : Erdos778.AliceWinsStar n) :
    ¬ Erdos778.AliceWinsStar (n + 1) ∧ ¬ Erdos778.AliceWinsStar (n + 2) :=
  ⟨Erdos778Proof.not_star_succ1 (by omega) h, Erdos778Proof.not_star_succ2 hn h⟩
