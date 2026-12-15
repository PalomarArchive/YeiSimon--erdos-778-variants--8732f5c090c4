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
# Game-generic machinery for the edge-claiming games

Lemmas about `FirstWins` with one edge per turn that do not depend on the winning
condition, and the sub-board relabelling machinery for one and two distinguished
vertices.  Both `Erdos778Proof.CliqueSucc` and `Erdos778Proof.StarSucc` import this
file.
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778

/- Game-normalisation lemmas, parameterised by an arbitrary winning condition `win`
for the first player. -/

theorem firstwins_free_empty {n j : ℕ} {b : Bool} {X Y : Finset (Sym2 (Fin n))}
    {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (hfree : boardEdges n \ (X ∪ Y) = ∅) :
    FirstWins n 1 1 win j b X Y ↔ win X Y := by
  cases j with
  | zero => exact Iff.rfl
  | succ j =>
    simp only [FirstWins]
    rw [if_pos hfree]

/-- One-step unfolding of `FirstWins` for the fair game. -/
theorem firstwins_succ {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (b : Bool) (X Y : Finset (Sym2 (Fin n))) (j : ℕ) :
    FirstWins n 1 1 win (j + 1) b X Y =
      if boardEdges n \ (X ∪ Y) = ∅ then win X Y
      else if b then
        ∃ S ⊆ boardEdges n \ (X ∪ Y),
          S.card = min 1 (boardEdges n \ (X ∪ Y)).card ∧
            FirstWins n 1 1 win j false (X ∪ S) Y
      else
        ∀ S ⊆ boardEdges n \ (X ∪ Y),
          S.card = min 1 (boardEdges n \ (X ∪ Y)).card →
            FirstWins n 1 1 win j true X (Y ∪ S) := rfl

/-- In the fair game every move is a single edge. -/
theorem move_card {n : ℕ} {free S : Finset (Sym2 (Fin n))} (hfree : 0 < free.card)
    (hS : S.card = min 1 free.card) : S.card = 1 := by
  rw [hS, Nat.min_eq_left (by omega)]

/-- Claiming the single free edge `S` reduces the number of free edges by one, whichever
side of the board the move lands on. -/
theorem free_child_card {n : ℕ} {X Y S : Finset (Sym2 (Fin n))}
    (hS : S ⊆ boardEdges n \ (X ∪ Y)) (hScard : S.card = 1) :
    (boardEdges n \ (X ∪ S ∪ Y)).card < (boardEdges n \ (X ∪ Y)).card ∧
      (boardEdges n \ (X ∪ (Y ∪ S))).card < (boardEdges n \ (X ∪ Y)).card := by
  have hSn : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpos : 0 < (boardEdges n \ (X ∪ Y)).card := by
    obtain ⟨e, he⟩ := hSn
    exact Finset.card_pos.mpr ⟨e, hS he⟩
  constructor
  · have h1 : boardEdges n \ (X ∪ S ∪ Y) = (boardEdges n \ (X ∪ Y)) \ S := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [h1, Finset.card_sdiff_of_subset hS]
    omega
  · have h2 : boardEdges n \ (X ∪ (Y ∪ S)) = (boardEdges n \ (X ∪ Y)) \ S := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [h2, Finset.card_sdiff_of_subset hS]
    omega

/-- Claiming the edge `f` on the left side of the board removes it from the free set. -/
theorem free_left_eq {n : ℕ} (X Y : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n)) :
    boardEdges n \ (X ∪ {f} ∪ Y) = (boardEdges n \ (X ∪ Y)) \ {f} := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Claiming the edge `f` on the right side of the board removes it from the free set. -/
theorem free_right_eq {n : ℕ} (X Y : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n)) :
    boardEdges n \ (X ∪ (Y ∪ {f})) = (boardEdges n \ (X ∪ Y)) \ {f} := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Claiming the edge `f` on the left side of the board reduces the number of free edges by
exactly one. -/
theorem free_left_card {n : ℕ} {X Y : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)}
    (hf : f ∈ boardEdges n \ (X ∪ Y)) :
    (boardEdges n \ (X ∪ {f} ∪ Y)).card = (boardEdges n \ (X ∪ Y)).card - 1 := by
  rw [free_left_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hf),
    Finset.card_singleton]

/-- Claiming the edge `f` on the right side of the board reduces the number of free edges by
exactly one. -/
theorem free_right_card {n : ℕ} {X Y : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)}
    (hf : f ∈ boardEdges n \ (X ∪ Y)) :
    (boardEdges n \ (X ∪ (Y ∪ {f}))).card = (boardEdges n \ (X ∪ Y)).card - 1 := by
  rw [free_right_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hf),
    Finset.card_singleton]

theorem fuel_down {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop} :
    ∀ (j : ℕ) (b : Bool) (X Y : Finset (Sym2 (Fin n))),
    (boardEdges n \ (X ∪ Y)).card < j →
    FirstWins n 1 1 win j b X Y → FirstWins n 1 1 win (j - 1) b X Y := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro b X Y hj h
    by_cases hfree : boardEdges n \ (X ∪ Y) = ∅
    · rw [firstwins_free_empty hfree] at h ⊢
      exact h
    · have hpos : 0 < (boardEdges n \ (X ∪ Y)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
      have hj1 : 1 ≤ j := by omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      rcases j' with _ | j'
      · exact absurd (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hj)) hfree
      · rw [firstwins_succ] at h
        rw [firstwins_succ]
        rw [if_neg hfree] at h
        rw [if_neg hfree]
        cases b with
        | true =>
          obtain ⟨S, hS1, hS2, hchild⟩ := h
          refine ⟨S, hS1, hS2, ?_⟩
          have hc := (free_child_card hS1 (move_card hpos hS2)).1
          exact ih (j' + 1) (by omega) false (X ∪ S) Y (by omega) hchild
        | false =>
          intro S hS1 hS2
          have hc := (free_child_card hS1 (move_card hpos hS2)).2
          exact ih (j' + 1) (by omega) true X (Y ∪ S) (by omega) (h S hS1 hS2)

theorem fuel_up {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop} :
    ∀ (j : ℕ) (b : Bool) (X Y : Finset (Sym2 (Fin n))),
    (boardEdges n \ (X ∪ Y)).card ≤ j →
    FirstWins n 1 1 win j b X Y → FirstWins n 1 1 win (j + 1) b X Y := by
  intro j
  induction j with
  | zero =>
    intro b X Y hj h
    have hfree : boardEdges n \ (X ∪ Y) = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [firstwins_succ, if_pos hfree]
    rw [firstwins_free_empty hfree] at h
    exact h
  | succ j ih =>
    intro b X Y hj h
    by_cases hfree : boardEdges n \ (X ∪ Y) = ∅
    · rw [firstwins_succ, if_pos hfree]
      rw [firstwins_free_empty hfree] at h
      exact h
    · have hpos : 0 < (boardEdges n \ (X ∪ Y)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
      rw [firstwins_succ] at h
      rw [if_neg hfree] at h
      rw [firstwins_succ]
      rw [if_neg hfree]
      cases b with
      | true =>
        obtain ⟨S, hS1, hS2, hchild⟩ := h
        refine ⟨S, hS1, hS2, ?_⟩
        have hc := (free_child_card hS1 (move_card hpos hS2)).1
        exact ih false (X ∪ S) Y (by omega) hchild
      | false =>
        intro S hS1 hS2
        have hc := (free_child_card hS1 (move_card hpos hS2)).2
        exact ih true X (Y ∪ S) (by omega) (h S hS1 hS2)

/- Growing the first player's edge set -/

/-- A spare free edge stays free when the first player claims another edge. -/
theorem free_union_left {n : ℕ} {P R : Finset (Sym2 (Fin n))} {e x : Sym2 (Fin n)}
    (he : e ∈ boardEdges n \ (P ∪ R)) (hxe : e ≠ x) :
    e ∈ boardEdges n \ (P ∪ {x} ∪ R) := by
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at he ⊢
  tauto

/-- Mutual induction on the fuel: an extra already-claimed edge for the first player never
hurts the first player, in either turn state. -/
theorem grow_red {n : ℕ} (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (mono₁ : ∀ {r r' b : Finset (Sym2 (Fin n))}, win r b → r ⊆ r' → win r' b)
    (mono₂ : ∀ {r b b' : Finset (Sym2 (Fin n))}, win r b → b' ⊆ b → win r b') (j : ℕ) :
    (∀ P R : Finset (Sym2 (Fin n)), ∀ e ∈ boardEdges n \ (P ∪ R),
        FirstWins n 1 1 win j true P R → FirstWins n 1 1 win j true (P ∪ {e}) R) ∧
    (∀ P R : Finset (Sym2 (Fin n)), ∀ e ∈ boardEdges n \ (P ∪ R),
        FirstWins n 1 1 win j false P R → FirstWins n 1 1 win j false (P ∪ {e}) R) := by
  induction j with
  | zero =>
    constructor
    · intro P R e _ h
      exact mono₁ h (Finset.subset_union_left)
    · intro P R e _ h
      exact mono₁ h (Finset.subset_union_left)
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · -- RG₁ (j+1): Alice's-turn state.
      intro P R e he h
      have hne : boardEdges n \ (P ∪ R) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨e, he⟩
      have hpos : 0 < (boardEdges n \ (P ∪ R)).card := Finset.card_pos.mpr ⟨e, he⟩
      rw [firstwins_succ] at h
      rw [if_neg hne] at h
      rw [firstwins_succ]
      by_cases hfree : boardEdges n \ (P ∪ {e} ∪ R) = ∅
      · rw [if_pos hfree]
        obtain ⟨S, hS1, hS2, hchild⟩ := h
        have hScard : S.card = 1 := move_card hpos hS2
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hScard
        have hse : s = e := by
          by_contra hne'
          exact absurd hfree (Finset.nonempty_iff_ne_empty.mp ⟨s,
            free_union_left (hS1 (Finset.mem_singleton.mpr rfl)) hne'⟩)
        rw [hse] at hchild
        exact (firstwins_free_empty hfree).mp hchild
      · rw [if_neg hfree]
        have hpos' : 0 < (boardEdges n \ (P ∪ {e} ∪ R)).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
        obtain ⟨S, hS1, hS2, hchild⟩ := h
        have hScard : S.card = 1 := move_card hpos hS2
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hScard
        by_cases hse : s = e
        · rw [hse] at hchild
          obtain ⟨e'', he''⟩ := Finset.nonempty_iff_ne_empty.mpr hfree
          refine ⟨{e''}, ?_, ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            rw [hx]
            exact he''
          · rw [Finset.card_singleton]
            omega
          · exact ih2 (P ∪ {e}) R e'' he'' hchild
        · have hs' : s ∈ boardEdges n \ (P ∪ {e} ∪ R) :=
            free_union_left (hS1 (Finset.mem_singleton.mpr rfl)) hse
          refine ⟨{s}, ?_, ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            rw [hx]
            exact hs'
          · rw [Finset.card_singleton]
            omega
          · have hgrown : FirstWins n 1 1 win j false ((P ∪ {s}) ∪ {e}) R :=
              ih2 (P ∪ {s}) R e (free_union_left he (Ne.symm hse)) hchild
            rw [Finset.union_comm (P ∪ {s}) {e}, Finset.union_left_comm {e} P {s},
              ← Finset.union_assoc] at hgrown
            exact hgrown
    · -- RG₂ (j+1): Bob's-turn state.
      intro P R e he h
      have hne : boardEdges n \ (P ∪ R) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨e, he⟩
      have hpos : 0 < (boardEdges n \ (P ∪ R)).card := Finset.card_pos.mpr ⟨e, he⟩
      rw [firstwins_succ] at h
      rw [if_neg hne] at h
      rw [firstwins_succ]
      by_cases hfree : boardEdges n \ (P ∪ {e} ∪ R) = ∅
      · rw [if_pos hfree]
        have hfree_sub : boardEdges n \ (P ∪ R) ⊆ {e} := by
          intro x hx
          by_contra hxe
          exact absurd hfree (Finset.nonempty_iff_ne_empty.mp ⟨x,
            free_union_left hx (fun h0 => hxe (by simp [h0]))⟩)
        have hcardP : (boardEdges n \ (P ∪ R)).card = 1 := by
          have h1 := Finset.card_le_card hfree_sub
          simp only [Finset.card_singleton] at h1
          have h2 : 0 < (boardEdges n \ (P ∪ R)).card := Finset.card_pos.mpr ⟨e, he⟩
          omega
        have hchild := h {e} (Finset.singleton_subset_iff.mpr he) (by
          rw [Finset.card_singleton, hcardP]
          omega)
        have hset : P ∪ (R ∪ {e}) = P ∪ {e} ∪ R := by
          ext x
          simp only [Finset.mem_union, Finset.mem_singleton]
          tauto
        have hfree' : boardEdges n \ (P ∪ (R ∪ {e})) = ∅ := by
          rw [hset]
          exact hfree
        exact mono₂ (mono₁ ((firstwins_free_empty hfree').mp hchild)
          (Finset.subset_union_left)) (Finset.subset_union_left)
      · rw [if_neg hfree]
        have hpos' : 0 < (boardEdges n \ (P ∪ {e} ∪ R)).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
        intro S hS1 hS2
        have hScard : S.card = 1 := move_card hpos' hS2
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hScard
        have hsfree : s ∈ boardEdges n \ (P ∪ {e} ∪ R) := hS1 (Finset.mem_singleton.mpr rfl)
        have hsne : s ≠ e := by
          intro h0
          rw [h0] at hsfree
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hsfree
          exact hsfree.2 (by simp)
        have hsPR : s ∈ boardEdges n \ (P ∪ R) := by
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hsfree ⊢
          refine ⟨hsfree.1, fun h0 => ?_⟩
          rcases h0 with h0 | h0
          · exact hsfree.2 (Or.inl (Or.inl h0))
          · exact hsfree.2 (Or.inr h0)
        have hchild := h {s} (Finset.singleton_subset_iff.mpr hsPR) (by
          rw [Finset.card_singleton]
          omega)
        have he' : e ∈ boardEdges n \ (P ∪ (R ∪ {s})) := by
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at he ⊢
          refine ⟨he.1, fun h0 => ?_⟩
          rcases h0 with h0 | h0 | h0
          · exact he.2 (Or.inl h0)
          · exact he.2 (Or.inr h0)
          · exact hsne h0.symm
        exact ih1 P (R ∪ {s}) e he' hchild

/-- One ply before a second-player turn, the first player may pre-claim an edge for free. -/
theorem swap_give {n j : ℕ} (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (mono₁ : ∀ {r r' b : Finset (Sym2 (Fin n))}, win r b → r ⊆ r' → win r' b)
    (mono₂ : ∀ {r b b' : Finset (Sym2 (Fin n))}, win r b → b' ⊆ b → win r b')
    {P Q : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (hcard : (boardEdges n \ (P ∪ Q)).card = j + 1) (he : e ∈ boardEdges n \ (P ∪ Q))
    (h : ∀ e' ∈ boardEdges n \ (P ∪ Q), FirstWins n 1 1 win j true P (Q ∪ {e'})) :
    FirstWins n 1 1 win (j + 1) false (P ∪ {e}) Q := by
  rw [firstwins_succ]
  by_cases hfree : boardEdges n \ (P ∪ {e} ∪ Q) = ∅
  · rw [if_pos hfree]
    have hfree_sub : boardEdges n \ (P ∪ Q) ⊆ {e} := by
      intro x hx
      by_contra hxe
      exact absurd hfree (Finset.nonempty_iff_ne_empty.mp ⟨x,
        free_union_left hx (fun h0 => hxe (by simp [h0]))⟩)
    have hcard1 : (boardEdges n \ (P ∪ Q)).card = 1 := by
      have h1 := Finset.card_le_card hfree_sub
      simp only [Finset.card_singleton] at h1
      have h2 : 0 < (boardEdges n \ (P ∪ Q)).card := Finset.card_pos.mpr ⟨e, he⟩
      omega
    have hj0 : j = 0 := by omega
    subst hj0
    have h0 := h e he
    exact mono₂ (mono₁ h0 (Finset.subset_union_left)) (Finset.subset_union_left)
  · rw [if_neg hfree]
    have hpos' : 0 < (boardEdges n \ (P ∪ {e} ∪ Q)).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
    intro S hS1 hS2
    have hScard : S.card = 1 := move_card hpos' hS2
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hScard
    have hsfree : s ∈ boardEdges n \ (P ∪ {e} ∪ Q) := hS1 (Finset.mem_singleton.mpr rfl)
    have hsne : s ≠ e := by
      intro h0
      rw [h0] at hsfree
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hsfree
      exact hsfree.2 (by simp)
    have hsPQ : s ∈ boardEdges n \ (P ∪ Q) := by
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hsfree ⊢
      refine ⟨hsfree.1, fun h0 => ?_⟩
      rcases h0 with h0 | h0
      · exact hsfree.2 (Or.inl (Or.inl h0))
      · exact hsfree.2 (Or.inr h0)
    have he' : e ∈ boardEdges n \ (P ∪ (Q ∪ {s})) := by
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at he ⊢
      refine ⟨he.1, fun h0 => ?_⟩
      rcases h0 with h0 | h0 | h0
      · exact he.2 (Or.inl h0)
      · exact he.2 (Or.inr h0)
      · exact hsne h0.symm
    exact (grow_red win mono₁ mono₂ j).1 P (Q ∪ {s}) e he' (h s hsPQ)

/-- Turn flip at normalised fuel: if the first player still wins when the second player is
to move, they also win when they are to move themselves. -/
theorem flip {n j : ℕ} (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (mono₁ : ∀ {r r' b : Finset (Sym2 (Fin n))}, win r b → r ⊆ r' → win r' b)
    (mono₂ : ∀ {r b b' : Finset (Sym2 (Fin n))}, win r b → b' ⊆ b → win r b')
    {P Q : Finset (Sym2 (Fin n))}
    (hcard : (boardEdges n \ (P ∪ Q)).card = j)
    (h : FirstWins n 1 1 win j false P Q) :
    FirstWins n 1 1 win j true P Q := by
  cases j with
  | zero =>
    have hfree : boardEdges n \ (P ∪ Q) = ∅ := Finset.card_eq_zero.mp hcard
    rw [firstwins_free_empty hfree] at h ⊢
    exact h
  | succ j =>
    rw [firstwins_succ] at h
    rw [firstwins_succ]
    have hpos : 0 < (boardEdges n \ (P ∪ Q)).card := by omega
    have hne : boardEdges n \ (P ∪ Q) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hpos)
    rw [if_neg hne] at h
    rw [if_neg hne, if_pos rfl]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    refine ⟨{e}, Finset.singleton_subset_iff.mpr he, ?_, ?_⟩
    · rw [Finset.card_singleton]
      omega
    · have hsub : ∀ e' ∈ boardEdges n \ (P ∪ Q),
          FirstWins n 1 1 win j true P (Q ∪ {e'}) := fun e' he' =>
        h {e'} (Finset.singleton_subset_iff.mpr he') (by rw [Finset.card_singleton]; omega)
      have hsg := swap_give win mono₁ mono₂ hcard he hsub
      have hcc := (free_child_card (Finset.singleton_subset_iff.mpr he)
        (by rw [Finset.card_singleton])).1
      rw [hcard] at hcc
      have hfd := fuel_down (j + 1) false (P ∪ {e}) Q hcc hsg
      rwa [Nat.add_sub_cancel] at hfd

/- ## The `K_{n+1}` sub-board

For the `K_{n+1}` game we fix a vertex `v`.  The other `n` vertices form a sub-board
isomorphic to `K_n`; its edges are exactly the edges of `K_{n+1}` not incident to `v`. -/

/-- Every unordered pair is represented by some two vertices. -/
theorem sym2_eq_pair {α : Type*} (e : Sym2 α) : ∃ a b : α, e = s(a, b) :=
  ⟨e.out.1, e.out.2, e.out_eq.symm⟩

/-- Every edge of a complete graph is an unordered pair of distinct vertices. -/
theorem mem_boardEdges_iff {m : ℕ} {e : Sym2 (Fin m)} :
    e ∈ boardEdges m ↔ ∃ a b : Fin m, a ≠ b ∧ e = s(a, b) := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin m, e = s(a, b) := ⟨e.out.1, e.out.2, e.out_eq.symm⟩
    have h' : s(a, b) ∈ (⊤ : SimpleGraph (Fin m)).edgeSet := SimpleGraph.mem_edgeFinset.mp h
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at h'
    exact ⟨a, b, h', rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    have h' : (⊤ : SimpleGraph (Fin m)).Adj a b := (SimpleGraph.top_adj a b).mpr hab
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := ⊤)).mpr h')

/-- The edge board of `K_m` is nonempty once `m ≥ 2`. -/
theorem boardEdges_nonempty {m : ℕ} (hm : 2 ≤ m) : (boardEdges m).Nonempty := by
  refine ⟨s((⟨0, by omega⟩ : Fin m), (⟨1, by omega⟩ : Fin m)),
    mem_boardEdges_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩⟩
  intro h0
  have h1 : (⟨0, by omega⟩ : Fin m).val = (⟨1, by omega⟩ : Fin m).val := congrArg Fin.val h0
  have h2 : (⟨0, by omega⟩ : Fin m).val = 0 := rfl
  have h3 : (⟨1, by omega⟩ : Fin m).val = 1 := rfl
  omega

section Sub1

variable {n : ℕ} (v : Fin (n+1))

/-- The embedding of the `K_n` sub-board into `K_{n+1}` whose image misses `v`. -/
def emb1 : Fin n → Fin (n+1) := v.succAbove

/-- Lifting an edge of the sub-board to the full board. -/
def up1 : Sym2 (Fin n) → Sym2 (Fin (n+1)) := Sym2.map (emb1 v)

/-- The edges of `K_{n+1}` avoiding `v`; exactly the lifted sub-board edges. -/
def SubE1 : Finset (Sym2 (Fin (n+1))) := (boardEdges n).image (up1 v)

theorem emb1_inj : Function.Injective (emb1 v) := Fin.succAbove_right_injective (p := v)

theorem up1_inj : Function.Injective (up1 v) := Sym2.map.injective (emb1_inj v)

/-- Lifted edges avoid `v`. -/
theorem up1_ne_v {x : Sym2 (Fin n)} {w : Fin (n+1)} : up1 v x ≠ s(v, w) := by
  obtain ⟨a, b, rfl⟩ := sym2_eq_pair x
  intro h0
  have hv : v ∈ up1 v (s(a, b)) := by rw [h0]; exact Sym2.mem_mk_left v w
  simp only [up1, Sym2.map_mk] at hv
  rcases Sym2.mem_iff.mp hv with h1 | h1
  · exact Fin.succAbove_ne v a h1.symm
  · exact Fin.succAbove_ne v b h1.symm

theorem up1_mem_board {x : Sym2 (Fin n)} (h : x ∈ boardEdges n) :
    up1 v x ∈ boardEdges (n+1) := by
  obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp h
  refine mem_boardEdges_iff.mpr ⟨emb1 v a, emb1 v b, fun h0 => hab (emb1_inj v h0), ?_⟩
  simp only [up1]
  exact (Sym2.map_mk _ _ _).symm

theorem mem_subE1_iff {e : Sym2 (Fin (n+1))} :
    e ∈ SubE1 v ↔ e ∈ boardEdges (n+1) ∧ ∀ w : Fin (n+1), e ≠ s(v, w) := by
  constructor
  · intro h
    simp only [SubE1, Finset.mem_image] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨up1_mem_board v hx, fun _ => up1_ne_v v⟩
  · rintro ⟨hb, hv⟩
    obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp hb
    have ha : a ≠ v := fun h0 => hv b (by rw [h0])
    have hb' : b ≠ v := fun h0 => hv a (by rw [h0, Sym2.eq_swap])
    obtain ⟨ga, hga⟩ : ∃ ga : Fin n, v.succAbove ga = a :=
      Fin.exists_succAbove_eq_iff.mpr ha
    obtain ⟨gb, hgb⟩ : ∃ gb : Fin n, v.succAbove gb = b :=
      Fin.exists_succAbove_eq_iff.mpr hb'
    have hne : ga ≠ gb := fun h0 =>
      hab (hga.symm.trans ((congrArg v.succAbove h0).trans hgb))
    have hup : up1 v (s(ga, gb)) = s(a, b) := by
      simp only [up1, emb1, Sym2.map_mk, hga, hgb]
    exact Finset.mem_image.mpr ⟨s(ga, gb),
      mem_boardEdges_iff.mpr ⟨ga, gb, hne, rfl⟩, hup⟩

/-- Sub-board edges lift from genuine sub-board edges. -/
theorem up1_preimage {e : Sym2 (Fin (n+1))} (h : e ∈ SubE1 v) :
    ∃ x ∈ boardEdges n, up1 v x = e := by
  simp only [SubE1, Finset.mem_image] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

end Sub1

/- ## The virtual free edge count

The virtual sub-board state mirrors the real state on the edges avoiding `v`, and
both boards then have the same number of free edges. -/

section Sub1Corr

variable {n : ℕ} (v : Fin (n+1))

/-- If the virtual positions mirror the real ones on sub-board edges, then the
virtual free edge count equals the number of real free edges avoiding `v`. -/
theorem free_count_eq {a b : Finset (Sym2 (Fin n))} {A B : Finset (Sym2 (Fin (n+1)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) :
    ((boardEdges n) \ (a ∪ b)).card = ((SubE1 v) \ (A ∪ B)).card := by
  have hset : ((SubE1 v) \ (A ∪ B)) =
      ((boardEdges n) \ (a ∪ b)).image (up1 v) := by
    ext e
    constructor
    · intro h
      obtain ⟨hsub, hfree⟩ := Finset.mem_sdiff.mp h
      obtain ⟨x, hx, hxe⟩ := up1_preimage v hsub
      refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hc => hfree ?_⟩, hxe⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact Finset.mem_union.mpr (Or.inl (by rw [← hxe]; exact (ha x hx).mp h1))
      · exact Finset.mem_union.mpr (Or.inr (by rw [← hxe]; exact (hb x hx).mp h1))
    · intro h
      simp only [Finset.mem_image] at h
      obtain ⟨x, hx, hxe⟩ := h
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      rw [← hxe]
      have hm : up1 v x ∈ SubE1 v := by
        refine (mem_subE1_iff v).mpr ?_
        exact ⟨up1_mem_board v hx1, fun _ => up1_ne_v v⟩
      refine Finset.mem_sdiff.mpr ⟨hm, fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact hx2 (Finset.mem_union.mpr (Or.inl ((ha x hx1).mpr h1)))
      · exact hx2 (Finset.mem_union.mpr (Or.inr ((hb x hx1).mpr h1)))
  rw [hset, Finset.card_image_of_injective _ (up1_inj v)]

end Sub1Corr

/- ## One-ply helpers at a fixed vertex

Fix a vertex `v` of `K_{n+1}`.  The sub-board on the other `n` vertices mirrors the
virtual game; every real edge outside the sub-board image is incident to `v`. -/

section Master1

variable {n : ℕ} (v : Fin (n+1))

/-- When the virtual board is exhausted, every remaining real edge is incident to `v`. -/
theorem star_forced {a b : Finset (Sym2 (Fin n))} {A B : Finset (Sym2 (Fin (n+1)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B)
    (hvf : boardEdges n \ (b ∪ a) = ∅)
    {e : Sym2 (Fin (n+1))} (he : e ∈ boardEdges (n+1) \ (A ∪ B)) : v ∈ e := by
  by_contra hve
  obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
  obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp he1
  have hx : x ≠ v := by
    intro h0; rw [h0] at hve; exact hve (Sym2.mem_mk_left v y)
  have hy : y ≠ v := by
    intro h0; rw [h0] at hve; exact hve (Sym2.mem_mk_right x v)
  obtain ⟨gx, hgx⟩ : ∃ gx : Fin n, v.succAbove gx = x := Fin.exists_succAbove_eq_iff.mpr hx
  obtain ⟨gy, hgy⟩ : ∃ gy : Fin n, v.succAbove gy = y := Fin.exists_succAbove_eq_iff.mpr hy
  have hgxy : gx ≠ gy := by
    intro h0
    exact hxy (by rw [← hgx, ← hgy, h0])
  have htfree : s(gx, gy) ∈ boardEdges n := mem_boardEdges_iff.mpr ⟨gx, gy, hgxy, rfl⟩
  have hup : up1 v (s(gx, gy)) = s(x, y) := by
    simp only [up1, emb1, Sym2.map_mk, hgx, hgy]
  have hnotA : up1 v (s(gx, gy)) ∉ A := by
    rw [hup]; exact fun hc => he2 (Finset.mem_union.mpr (Or.inl hc))
  have hnotB : up1 v (s(gx, gy)) ∉ B := by
    rw [hup]; exact fun hc => he2 (Finset.mem_union.mpr (Or.inr hc))
  have hna : s(gx, gy) ∉ a := fun hc => hnotA ((ha _ htfree).mp hc)
  have hnb : s(gx, gy) ∉ b := fun hc => hnotB ((hb _ htfree).mp hc)
  have hmem : s(gx, gy) ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨htfree,
    fun hc => by
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact hnb h1
      · exact hna h1⟩
  rw [hvf] at hmem
  exact Finset.notMem_empty _ hmem

/-- At an exhausted real board the virtual win contradicts Alice's real win. -/
theorem red_ply {F : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {b a : Finset (Sym2 (Fin n))}
    (hF : 0 < F) (hne : boardEdges n \ (b ∪ a) ≠ ∅)
    (hvirt : FirstWins n 1 1 win F true b a) :
    ∃ t ∈ boardEdges n \ (b ∪ a),
      FirstWins n 1 1 win (F - 1) false (b ∪ {t}) a := by
  obtain ⟨j, rfl⟩ : ∃ j, F = j + 1 := ⟨F - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [firstwins_succ] at hvirt
  rw [if_neg hne] at hvirt
  rw [if_pos rfl] at hvirt
  obtain ⟨S, hS1, hS2, hS3⟩ := hvirt
  have hc : 0 < (boardEdges n \ (b ∪ a)).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have h1 : S.card = 1 := move_card hc hS2
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
  exact ⟨t, hS1 (Finset.mem_singleton.mpr rfl), hS3⟩

/-- The virtual first player claims `t` out of turn when the second player is to move. -/
theorem red_ply_out {F : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (mono₁ : ∀ {r r' b : Finset (Sym2 (Fin n))}, win r b → r ⊆ r' → win r' b)
    (mono₂ : ∀ {r b b' : Finset (Sym2 (Fin n))}, win r b → b' ⊆ b → win r b')
    {b a : Finset (Sym2 (Fin n))} {t : Sym2 (Fin n)}
    (hF : 0 < F) (ht : t ∈ boardEdges n \ (b ∪ a))
    (hcard : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1)
    (hvirt : FirstWins n 1 1 win F false b a) :
    FirstWins n 1 1 win (F - 1) false (b ∪ {t}) a := by
  refine fuel_down F false (b ∪ {t}) a ?_ ((grow_red win mono₁ mono₂ F).2 b a t ht hvirt)
  rw [hcard]
  omega

/-- The virtual second player claims `u` on turn. -/
theorem blue_ply {F : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    {b a : Finset (Sym2 (Fin n))} {u : Sym2 (Fin n)}
    (hF : 0 < F) (hne : boardEdges n \ (b ∪ a) ≠ ∅) (hu : u ∈ boardEdges n \ (b ∪ a))
    (hvirt : FirstWins n 1 1 win F false b a) :
    FirstWins n 1 1 win (F - 1) true b (a ∪ {u}) := by
  obtain ⟨j, rfl⟩ : ∃ j, F = j + 1 := ⟨F - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [firstwins_succ] at hvirt
  rw [if_neg hne] at hvirt
  rw [if_neg Bool.false_ne_true] at hvirt
  refine hvirt {u} (Finset.singleton_subset_iff.mpr hu) ?_
  have hc : 0 < (boardEdges n \ (b ∪ a)).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  rw [Finset.card_singleton]
  omega

/-- An edge avoiding `v` lifts from a sub-board edge. -/
theorem sub_of_not_v {e : Sym2 (Fin (n+1))} (he : e ∈ boardEdges (n+1)) (hve : v ∉ e) :
    ∃ u ∈ boardEdges n, up1 v u = e := by
  obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp he
  have hx : x ≠ v := by
    intro h0; rw [h0] at hve; exact hve (Sym2.mem_mk_left v y)
  have hy : y ≠ v := by
    intro h0; rw [h0] at hve; exact hve (Sym2.mem_mk_right x v)
  obtain ⟨gx, hgx⟩ : ∃ gx : Fin n, v.succAbove gx = x := Fin.exists_succAbove_eq_iff.mpr hx
  obtain ⟨gy, hgy⟩ : ∃ gy : Fin n, v.succAbove gy = y := Fin.exists_succAbove_eq_iff.mpr hy
  have hgxy : gx ≠ gy := by
    intro h0
    exact hxy (by rw [← hgx, ← hgy, h0])
  exact ⟨s(gx, gy), mem_boardEdges_iff.mpr ⟨gx, gy, hgxy, rfl⟩, by
    simp only [up1, emb1, Sym2.map_mk, hgx, hgy]⟩

/-- A star move by Alice leaves the `a`-mirror intact. -/
theorem ha_star {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+1)))}
    {e' : Sym2 (Fin (n+1))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A) (hve' : v ∈ e') :
    ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A ∪ {e'} := by
  have hne : ∀ u : Sym2 (Fin n), up1 v u ≠ e' := by
    intro u hu
    obtain ⟨p, rfl⟩ := Sym2.mk_surjective u
    obtain ⟨p1, p2⟩ := p
    have hu2 : Sym2.map (emb1 v) (s(p1, p2)) = e' := hu
    simp only [Sym2.map_mk] at hu2
    have hv : v ∈ s(emb1 v p1, emb1 v p2) := by
      rw [hu2]; exact hve'
    rcases Sym2.mem_iff.mp hv with h2 | h2
    · exact Fin.succAbove_ne v p1 h2.symm
    · exact Fin.succAbove_ne v p2 h2.symm
  intro x hx
  constructor
  · intro h
    exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h))
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · exact (ha x hx).mpr h1
    · rw [Finset.mem_singleton] at h1
      exact absurd h1 (hne x)

/-- Claiming the sub-edge `up1 v t` updates the `b`-mirror. -/
theorem hb_union {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+1)))}
    {t : Sym2 (Fin n)} (htb : t ∈ boardEdges n)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) :
    ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up1 v x ∈ B ∪ {up1 v t} := by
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
      have hx' : x = t := up1_inj v h1
      subst hx'
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

end Master1

/- ## The `K_{n+2}` sub-board

Fix two special vertices `p` and `q2 p q'` (where `p.succAbove q' = q2 p q'`).  The other `n`
vertices form a sub-board isomorphic to `K_n`; its edges are exactly the edges of `K_{n+2}`
avoiding both special vertices.  The edges meeting exactly one special vertex come in pairs
`s(p, w)` and `s(q2 p q', w)`. -/

section Sub2

variable {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1))

/-- The second special vertex. -/
def q2 : Fin (n+2) := p.succAbove q'

/-- Embedding of the sub-board vertices into `Fin (n+2)`, skipping both special vertices. -/
def emb2 (z : Fin n) : Fin (n+2) := p.succAbove (q'.succAbove z)

/-- Lift of a sub-board edge to the `K_{n+2}` board. -/
def up2 (x : Sym2 (Fin n)) : Sym2 (Fin (n+2)) := Sym2.map (emb2 p q') x

theorem q2_ne_p : p ≠ q2 p q' := (Fin.succAbove_ne p q').symm

theorem emb2_inj : Function.Injective (emb2 p q') :=
  Function.Injective.comp (Fin.succAbove_right_injective (p := p))
    (Fin.succAbove_right_injective (p := q'))

theorem up2_inj : Function.Injective (up2 p q') := Sym2.map.injective (emb2_inj p q')

theorem emb2_ne_p (z : Fin n) : emb2 p q' z ≠ p := Fin.succAbove_ne p (q'.succAbove z)

theorem emb2_ne_q2 (z : Fin n) : emb2 p q' z ≠ q2 p q' := by
  intro h
  exact Fin.succAbove_ne q' z (Fin.succAbove_right_injective (p := p) h)

/-- A lifted edge avoids the vertex `p`, hence differs from every edge at `p`. -/
theorem up2_ne_p {x : Sym2 (Fin n)} {w : Fin (n+2)} : up2 p q' x ≠ s(p, w) := by
  intro h
  have hp : p ∈ up2 p q' x := by rw [h]; exact Sym2.mem_mk_left p w
  obtain ⟨z, rfl⟩ := Sym2.mk_surjective x
  obtain ⟨z1, z2⟩ := z
  have hp2 : p ∈ s(emb2 p q' z1, emb2 p q' z2) := hp
  rcases Sym2.mem_iff.mp hp2 with h1 | h1
  · exact emb2_ne_p p q' z1 h1.symm
  · exact emb2_ne_p p q' z2 h1.symm

/-- A lifted edge avoids the vertex `q2 p q'`, hence differs from every edge at it. -/
theorem up2_ne_q2 {x : Sym2 (Fin n)} {w : Fin (n+2)} : up2 p q' x ≠ s(q2 p q', w) := by
  intro h
  have hq : q2 p q' ∈ up2 p q' x := by rw [h]; exact Sym2.mem_mk_left _ w
  obtain ⟨z, rfl⟩ := Sym2.mk_surjective x
  obtain ⟨z1, z2⟩ := z
  have hq2 : q2 p q' ∈ s(emb2 p q' z1, emb2 p q' z2) := hq
  rcases Sym2.mem_iff.mp hq2 with h1 | h1
  · exact emb2_ne_q2 p q' z1 h1.symm
  · exact emb2_ne_q2 p q' z2 h1.symm

theorem up2_mem_board {x : Sym2 (Fin n)} (h : x ∈ boardEdges n) :
    up2 p q' x ∈ boardEdges (n+2) := by
  obtain ⟨a, b, hab, rfl⟩ := mem_boardEdges_iff.mp h
  refine mem_boardEdges_iff.mpr ⟨emb2 p q' a, emb2 p q' b, fun h0 => hab (emb2_inj p q' h0), ?_⟩
  simp only [up2, Sym2.map_mk]

/-- Every edge avoiding both special vertices lifts from the sub-board. -/
theorem sub_of_not2 {e : Sym2 (Fin (n+2))} (he : e ∈ boardEdges (n+2)) (hp : p ∉ e)
    (hq : q2 p q' ∉ e) : ∃ x ∈ boardEdges n, up2 p q' x = e := by
  obtain ⟨x, y, hxy, rfl⟩ := mem_boardEdges_iff.mp he
  have hx : x ≠ p := by intro h0; rw [h0] at hp; exact hp (Sym2.mem_mk_left p y)
  have hy : y ≠ p := by intro h0; rw [h0] at hp; exact hp (Sym2.mem_mk_right x p)
  have hx2 : x ≠ q2 p q' := by intro h0; rw [h0] at hq; exact hq (Sym2.mem_mk_left _ y)
  have hy2 : y ≠ q2 p q' := by intro h0; rw [h0] at hq; exact hq (Sym2.mem_mk_right x _)
  obtain ⟨gx, hgx⟩ : ∃ gx : Fin n, emb2 p q' gx = x := by
    obtain ⟨w, hw⟩ : ∃ w : Fin (n+1), p.succAbove w = x := Fin.exists_succAbove_eq_iff.mpr hx
    have hw' : w ≠ q' := by intro h0; rw [h0] at hw; exact hx2 hw.symm
    obtain ⟨gx, hgx⟩ : ∃ gx : Fin n, q'.succAbove gx = w := Fin.exists_succAbove_eq_iff.mpr hw'
    exact ⟨gx, by show p.succAbove (q'.succAbove gx) = x; rw [hgx, hw]⟩
  obtain ⟨gy, hgy⟩ : ∃ gy : Fin n, emb2 p q' gy = y := by
    obtain ⟨w, hw⟩ : ∃ w : Fin (n+1), p.succAbove w = y := Fin.exists_succAbove_eq_iff.mpr hy
    have hw' : w ≠ q' := by intro h0; rw [h0] at hw; exact hy2 hw.symm
    obtain ⟨gy, hgy⟩ : ∃ gy : Fin n, q'.succAbove gy = w := Fin.exists_succAbove_eq_iff.mpr hw'
    exact ⟨gy, by show p.succAbove (q'.succAbove gy) = y; rw [hgy, hw]⟩
  have hgxy : gx ≠ gy := by
    intro h0
    refine hxy ?_
    rw [← hgx, ← hgy, h0]
  refine ⟨s(gx, gy), mem_boardEdges_iff.mpr ⟨gx, gy, hgxy, rfl⟩, ?_⟩
  simp only [up2, Sym2.map_mk, hgx, hgy]

/-- Every vertex other than the two special ones is in the range of `emb2 p q'`. -/
theorem emb2_range {w : Fin (n+2)} (hp : w ≠ p) (hq : w ≠ q2 p q') :
    ∃ z : Fin n, emb2 p q' z = w := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (n+1), p.succAbove u = w := Fin.exists_succAbove_eq_iff.mpr hp
  have hu' : u ≠ q' := by intro h0; rw [h0] at hu; exact hq hu.symm
  obtain ⟨z, hz⟩ : ∃ z : Fin n, q'.succAbove z = u := Fin.exists_succAbove_eq_iff.mpr hu'
  exact ⟨z, by show p.succAbove (q'.succAbove z) = w; rw [hz, hu]⟩

/-- Claiming the sub-edge `up2 p q' t` updates the mirror. -/
theorem mirror2_union {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+2)))}
    {t : Sym2 (Fin n)} (htb : t ∈ boardEdges n)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B) :
    ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up2 p q' x ∈ B ∪ {up2 p q' t} := by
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
      have hx' : x = t := up2_inj p q' h1
      subst hx'
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

/-- A move meeting a special vertex leaves the mirror intact. -/
theorem mirror2_star {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+2)))}
    {e' : Sym2 (Fin (n+2))} (he' : p ∈ e' ∨ q2 p q' ∈ e')
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A) :
    ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A ∪ {e'} := by
  have hne : ∀ u : Sym2 (Fin n), up2 p q' u ≠ e' := by
    intro u hu
    obtain ⟨z, rfl⟩ := Sym2.mk_surjective u
    obtain ⟨z1, z2⟩ := z
    have hu2 : Sym2.map (emb2 p q') (s(z1, z2)) = e' := hu
    simp only [Sym2.map_mk] at hu2
    rcases he' with h1 | h1
    · have hp : p ∈ s(emb2 p q' z1, emb2 p q' z2) := by rw [hu2]; exact h1
      rcases Sym2.mem_iff.mp hp with h2 | h2
      · exact emb2_ne_p p q' z1 h2.symm
      · exact emb2_ne_p p q' z2 h2.symm
    · have hq : q2 p q' ∈ s(emb2 p q' z1, emb2 p q' z2) := by rw [hu2]; exact h1
      rcases Sym2.mem_iff.mp hq with h2 | h2
      · exact emb2_ne_q2 p q' z1 h2.symm
      · exact emb2_ne_q2 p q' z2 h2.symm
  intro x hx
  constructor
  · intro h
    exact Finset.mem_union.mpr (Or.inl ((ha x hx).mp h))
  · intro h
    rcases Finset.mem_union.mp h with h1 | h1
    · exact (ha x hx).mpr h1
    · rw [Finset.mem_singleton] at h1
      exact absurd h1 (hne x)

/-- When the virtual board is exhausted, every remaining real edge meets a special vertex. -/
theorem star2_forced {a b : Finset (Sym2 (Fin n))} {A B : Finset (Sym2 (Fin (n+2)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B)
    (hvf : boardEdges n \ (b ∪ a) = ∅)
    {e : Sym2 (Fin (n+2))} (he : e ∈ boardEdges (n+2) \ (A ∪ B)) :
    p ∈ e ∨ q2 p q' ∈ e := by
  by_contra hve
  obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
  obtain ⟨u, hu1, hu2⟩ := sub_of_not2 p q' he1 (fun hc => hve (Or.inl hc))
    (fun hc => hve (Or.inr hc))
  subst hu2
  have hua : u ∉ a := fun hc => he2 (Finset.mem_union.mpr (Or.inl ((ha u hu1).mp hc)))
  have hub : u ∉ b := fun hc => he2 (Finset.mem_union.mpr (Or.inr ((hb u hu1).mp hc)))
  have hmem : u ∈ boardEdges n \ (b ∪ a) := Finset.mem_sdiff.mpr ⟨hu1, fun hc => by
    rcases Finset.mem_union.mp hc with h1 | h1
    · exact hub h1
    · exact hua h1⟩
  rw [hvf] at hmem
  exact Finset.notMem_empty _ hmem

/-- The star edge from `p` to the sub-vertex `emb2 p q' z`. -/
def X2 (z : Fin n) : Sym2 (Fin (n+2)) := s(p, emb2 p q' z)

/-- The star edge from `q2 p q'` to the sub-vertex `emb2 p q' z`. -/
def Y2 (z : Fin n) : Sym2 (Fin (n+2)) := s(q2 p q', emb2 p q' z)

theorem X2_inj : Function.Injective (X2 p q') := by
  intro z z' h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb2_inj p q' h2
  · exact absurd h1.symm (emb2_ne_p p q' z')

theorem Y2_inj : Function.Injective (Y2 p q') := by
  intro z z' h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact emb2_inj p q' h2
  · exact absurd h1.symm (emb2_ne_q2 p q' z')

theorem X2_ne_Y2 (z z' : Fin n) : X2 p q' z ≠ Y2 p q' z' := by
  intro h
  have hp : p ∈ X2 p q' z := Sym2.mem_mk_left p (emb2 p q' z)
  rw [h] at hp
  rcases Sym2.mem_iff.mp hp with h1 | h1
  · exact q2_ne_p p q' h1
  · exact emb2_ne_p p q' z' h1.symm

theorem X2_ne_PQ (z : Fin n) : X2 p q' z ≠ s(p, q2 p q') := by
  intro h
  have h1 : emb2 p q' z ∈ s(p, q2 p q') := by rw [← h]; exact Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp h1 with h2 | h2
  · exact emb2_ne_p p q' z h2
  · exact emb2_ne_q2 p q' z h2

theorem Y2_ne_PQ (z : Fin n) : Y2 p q' z ≠ s(p, q2 p q') := by
  intro h
  have h1 : emb2 p q' z ∈ s(p, q2 p q') := by rw [← h]; exact Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp h1 with h2 | h2
  · exact emb2_ne_p p q' z h2
  · exact emb2_ne_q2 p q' z h2

theorem X2_mem_board (z : Fin n) : X2 p q' z ∈ boardEdges (n+2) :=
  mem_boardEdges_iff.mpr ⟨p, emb2 p q' z, (emb2_ne_p p q' z).symm, rfl⟩

theorem Y2_mem_board (z : Fin n) : Y2 p q' z ∈ boardEdges (n+2) :=
  mem_boardEdges_iff.mpr ⟨q2 p q', emb2 p q' z, (emb2_ne_q2 p q' z).symm, rfl⟩

theorem ne_of_mem_board {m : ℕ} {u v : Fin m} (h : s(u, v) ∈ boardEdges m) : u ≠ v := by
  obtain ⟨a, b, hab, h1⟩ := mem_boardEdges_iff.mp h
  rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact fun h0 => hab (by rw [← h2, ← h3]; exact h0)
  · exact fun h0 => hab (by rw [← h2, ← h3]; exact h0.symm)

/-- A real edge through `p` is either the edge `p`–`q2 p q'` or a star edge `X2 p q' z`. -/
theorem star_p_decomp {e : Sym2 (Fin (n+2))} (he : e ∈ boardEdges (n+2)) (hp : p ∈ e) :
    e = s(p, q2 p q') ∨ ∃ z, e = X2 p q' z := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hp
  have hpw : p ≠ w := ne_of_mem_board he
  by_cases h0 : w = q2 p q'
  · exact Or.inl (by rw [h0])
  · obtain ⟨z, hz⟩ := emb2_range p q' hpw.symm h0
    exact Or.inr ⟨z, by show s(p, w) = s(p, emb2 p q' z); rw [hz]⟩

/-- A real edge through `q2 p q'` is either the edge `p`–`q2 p q'` or a star edge `Y2 p q' z`. -/
theorem star_q2_decomp {e : Sym2 (Fin (n+2))} (he : e ∈ boardEdges (n+2))
    (hq : q2 p q' ∈ e) : e = s(p, q2 p q') ∨ ∃ z, e = Y2 p q' z := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hq
  have hqw : w ≠ q2 p q' := (ne_of_mem_board he).symm
  by_cases h0 : w = p
  · rw [h0]
    exact Or.inl (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
  · obtain ⟨z, hz⟩ := emb2_range p q' h0 hqw
    exact Or.inr ⟨z, by show s(q2 p q', w) = s(q2 p q', emb2 p q' z); rw [hz]⟩

/- Bob's pairing strategy maintains two invariants: Alice never owns `X2 z` without Bob owning
`Y2 z`, and Alice never owns `Y2 z` without Bob owning `X2 z`. -/

/-- Adding an arbitrary edge to `B` preserves both pairing invariants. -/
theorem invB_union {A B : Finset (Sym2 (Fin (n+2)))} {e : Sym2 (Fin (n+2))}
    (h1 : ∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (h2 : ∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B) :
    (∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B ∪ {e}) ∧
    (∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B ∪ {e}) :=
  ⟨fun z h => Finset.mem_union.mpr (Or.inl (h1 z h)),
   fun z h => Finset.mem_union.mpr (Or.inl (h2 z h))⟩

/-- Adding an edge to `A` that is neither an `X2` nor a `Y2` edge preserves both invariants. -/
theorem invA_union_ne {A B : Finset (Sym2 (Fin (n+2)))} {e : Sym2 (Fin (n+2))}
    (hX : ∀ z : Fin n, X2 p q' z ≠ e) (hY : ∀ z : Fin n, Y2 p q' z ≠ e)
    (h1 : ∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (h2 : ∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B) :
    (∀ z : Fin n, X2 p q' z ∈ A ∪ {e} → Y2 p q' z ∈ B) ∧
    (∀ z : Fin n, Y2 p q' z ∈ A ∪ {e} → X2 p q' z ∈ B) := by
  refine ⟨fun z h => ?_, fun z h => ?_⟩
  · rcases Finset.mem_union.mp h with h' | h'
    · exact h1 z h'
    · rw [Finset.mem_singleton] at h'
      exact absurd h' (hX z)
  · rcases Finset.mem_union.mp h with h' | h'
    · exact h2 z h'
    · rw [Finset.mem_singleton] at h'
      exact absurd h' (hY z)

/-- Alice takes `X2 z`, Bob answers with `Y2 z`: both invariants hold afterwards. -/
theorem inv_round_X {A B : Finset (Sym2 (Fin (n+2)))} {z : Fin n}
    (h1 : ∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (h2 : ∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B) :
    (∀ z' : Fin n, X2 p q' z' ∈ A ∪ {X2 p q' z} → Y2 p q' z' ∈ B ∪ {Y2 p q' z}) ∧
    (∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {X2 p q' z} → X2 p q' z' ∈ B ∪ {Y2 p q' z}) := by
  refine ⟨fun z' h' => ?_, fun z' h' => ?_⟩
  · rcases Finset.mem_union.mp h' with h'' | h''
    · exact Finset.mem_union.mpr (Or.inl (h1 z' h''))
    · rw [Finset.mem_singleton] at h''
      have hz' : z' = z := X2_inj p q' h''
      subst hz'
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  · rcases Finset.mem_union.mp h' with h'' | h''
    · exact Finset.mem_union.mpr (Or.inl (h2 z' h''))
    · rw [Finset.mem_singleton] at h''
      exact absurd h''.symm (X2_ne_Y2 p q' z z')

/-- Alice takes `Y2 z`, Bob answers with `X2 z`: both invariants hold afterwards. -/
theorem inv_round_Y {A B : Finset (Sym2 (Fin (n+2)))} {z : Fin n}
    (h1 : ∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (h2 : ∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B) :
    (∀ z' : Fin n, X2 p q' z' ∈ A ∪ {Y2 p q' z} → Y2 p q' z' ∈ B ∪ {X2 p q' z}) ∧
    (∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {Y2 p q' z} → X2 p q' z' ∈ B ∪ {X2 p q' z}) := by
  refine ⟨fun z' h' => ?_, fun z' h' => ?_⟩
  · rcases Finset.mem_union.mp h' with h'' | h''
    · exact Finset.mem_union.mpr (Or.inl (h1 z' h''))
    · rw [Finset.mem_singleton] at h''
      exact absurd h'' (X2_ne_Y2 p q' z' z)
  · rcases Finset.mem_union.mp h' with h'' | h''
    · exact Finset.mem_union.mpr (Or.inl (h2 z' h''))
    · rw [Finset.mem_singleton] at h''
      have hz' : z' = z := Y2_inj p q' h''
      subst hz'
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

/-- With disjoint `A` and `B`, the pairing invariant forbids Alice owning both edges of a pair. -/
theorem pairfull_of_inv {A B : Finset (Sym2 (Fin (n+2)))}
    (hPD : Disjoint A B)
    (h1 : ∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (z : Fin n) : ¬(X2 p q' z ∈ A ∧ Y2 p q' z ∈ A) :=
  fun hXhY => (Finset.disjoint_left.mp hPD) hXhY.2 (h1 z hXhY.1)

/-- Claiming `e` for Alice and `m` for Bob keeps the two sides disjoint. -/
theorem disj_step {A B : Finset (Sym2 (Fin (n+2)))} {e m : Sym2 (Fin (n+2))}
    (hPD : Disjoint A B) (heB : e ∉ B) (hmA : m ∉ A) (hme : m ≠ e) :
    Disjoint (A ∪ {e}) (B ∪ {m}) := by
  refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
  · exact Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr hmA⟩
  · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_left.mpr heB, ?_⟩
    rw [Finset.disjoint_singleton_right]
    intro hc
    rw [Finset.mem_singleton] at hc
    exact hme hc

/-- After Alice claims a free edge `e`, she still does not own both edges of any pair. -/
theorem pairfull_step {A B : Finset (Sym2 (Fin (n+2)))} {e : Sym2 (Fin (n+2))}
    (hPD : Disjoint A B)
    (h1 : ∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B)
    (h2 : ∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B)
    (hsPQ : s(p, q2 p q') ∈ A)
    (he : e ∈ boardEdges (n+2) \ (A ∪ B))
    (z : Fin n) : ¬(X2 p q' z ∈ A ∪ {e} ∧ Y2 p q' z ∈ A ∪ {e}) := by
  obtain ⟨heBd, heAB⟩ := Finset.mem_sdiff.mp he
  by_cases hp : p ∈ e
  · rcases star_p_decomp p q' heBd hp with h0 | ⟨z₀, hz₀⟩
    · exact (heAB (by rw [h0]; exact Finset.mem_union.mpr (Or.inl hsPQ))).elim
    · subst hz₀
      rintro ⟨hX', hY'⟩
      by_cases hz : z = z₀
      · subst hz
        rcases Finset.mem_union.mp hY' with hY | hY
        · exact heAB (Finset.mem_union.mpr (Or.inr (h2 z hY)))
        · rw [Finset.mem_singleton] at hY
          exact X2_ne_Y2 p q' z z hY.symm
      · have hX : X2 p q' z ∈ A := by
          rcases Finset.mem_union.mp hX' with hx | hx
          · exact hx
          · rw [Finset.mem_singleton] at hx
            exact absurd (X2_inj p q' hx) hz
        have hY : Y2 p q' z ∈ A := by
          rcases Finset.mem_union.mp hY' with hy | hy
          · exact hy
          · rw [Finset.mem_singleton] at hy
            exact absurd hy.symm (X2_ne_Y2 p q' z₀ z)
        exact pairfull_of_inv p q' hPD h1 z ⟨hX, hY⟩
  · by_cases hq : q2 p q' ∈ e
    · rcases star_q2_decomp p q' heBd hq with h0 | ⟨z₀, hz₀⟩
      · exact (heAB (by rw [h0]; exact Finset.mem_union.mpr (Or.inl hsPQ))).elim
      · subst hz₀
        rintro ⟨hX', hY'⟩
        by_cases hz : z = z₀
        · subst hz
          rcases Finset.mem_union.mp hX' with hX | hX
          · exact heAB (Finset.mem_union.mpr (Or.inr (h1 z hX)))
          · rw [Finset.mem_singleton] at hX
            exact X2_ne_Y2 p q' z z hX
        · have hX : X2 p q' z ∈ A := by
            rcases Finset.mem_union.mp hX' with hx | hx
            · exact hx
            · rw [Finset.mem_singleton] at hx
              exact absurd hx (X2_ne_Y2 p q' z z₀)
          have hY : Y2 p q' z ∈ A := by
            rcases Finset.mem_union.mp hY' with hy | hy
            · exact hy
            · rw [Finset.mem_singleton] at hy
              exact absurd (Y2_inj p q' hy) hz
          exact pairfull_of_inv p q' hPD h1 z ⟨hX, hY⟩
    · obtain ⟨u, hu1, hu2⟩ := sub_of_not2 p q' heBd hp hq
      subst hu2
      rintro ⟨hX', hY'⟩
      have hX : X2 p q' z ∈ A := by
        rcases Finset.mem_union.mp hX' with hx | hx
        · exact hx
        · rw [Finset.mem_singleton] at hx
          exact absurd hx.symm (up2_ne_p p q')
      have hY : Y2 p q' z ∈ A := by
        rcases Finset.mem_union.mp hY' with hy | hy
        · exact hy
        · rw [Finset.mem_singleton] at hy
          exact absurd hy.symm (up2_ne_q2 p q')
      exact pairfull_of_inv p q' hPD h1 z ⟨hX, hY⟩

end Sub2

end Erdos778Proof
