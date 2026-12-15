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

public import Erdos778Proof.BiasedFour
public import Erdos778Proof.GebauerNum

/-!
# Builder state machine for the Gebauer strategy

[MaSp24, Theorem 12] / [Gebauer, Theorem 2]: the builder (Bob's edges 2-4 in the biased
game) grows a clique of `3 * P0 (log2 n)` vertices in nested phases.  This file defines
the builder state `GState`, the Y-side invariant `StateOK`/`Inv`, the X-dependent
position predicate `PoolOK`/`Pool`, and carries `Pool` across Alice's one-edge moves
(`poolT`).

Phase structure (nested recursion, Gebauer §3): each phase picks a clean 4-set `S4`
inside the pool `W`, claims a triangle `T3` on 3 of its vertices, then attaches pool
candidates `u` to `T3` (three edges each) while the eligible supply lasts.  The next
pool is the set of attached vertices whose internal-to-`A` degree grew by at most `299`
during the phase; the budget grows by `302`.  Triangles of successive phases are
adjacent because every later pool nests inside the attached sets of earlier phases.

The degree invariant is only ever needed at phase starts, so `att` mode carries it
w.r.t. the phase-start snapshots `X0 Y0` instead of the current position; Alice's moves
cannot disturb a fixed snapshot.
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778
open scoped Nat

variable {n : ℕ}

/- ## Degrees -/

/-- Number of claimed edges from `w` into `S`, counted by neighbors: the number of
vertices `z ∈ S`, `z ≠ w`, whose edge to `w` is claimed in `E`. -/
def vDeg (S : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) (w : Fin n) : ℕ :=
  ((S.erase w).filter fun z => s(w, z) ∈ E).card

/-- `vDeg` is monotone in the vertex set. -/
theorem vDeg_mono {S S' : Finset (Fin n)} {E : Finset (Sym2 (Fin n))} (h : S ⊆ S')
    (w : Fin n) : vDeg S E w ≤ vDeg S' E w := by
  refine Finset.card_le_card ?_
  intro z hz
  have hz1 := (Finset.mem_filter.mp hz).1
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz1).1, h (Finset.mem_of_mem_erase hz1)⟩,
      (Finset.mem_filter.mp hz).2⟩

/-- At most one neighbor of `u` is joined to `u` by a single edge. -/
theorem degEdge_le_one {A : Finset (Fin n)} {u : Fin n} {e : Sym2 (Fin n)} :
    ((A.erase u).filter fun z => s(u, z) = e).card ≤ 1 := by
  rcases Finset.eq_empty_or_nonempty
      ((A.erase u).filter fun z => s(u, z) = e) with h0 | hne
  · simp [h0]
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨-, hzu⟩ := Finset.mem_filter.mp hz
    have hsub : ((A.erase u).filter fun z => s(u, z) = e) ⊆ {z} := by
      intro z' hz'
      obtain ⟨hz'E, hzu'⟩ := Finset.mem_filter.mp hz'
      obtain ⟨hz'ne, -⟩ := Finset.mem_erase.mp hz'E
      have hEq : s(u, z') = s(u, z) := hzu'.trans hzu.symm
      rcases (Sym2.mk_eq_mk_iff (p := (u, z')) (q := (u, z))).mp hEq with h | h
      · exact Finset.mem_singleton.mpr (congrArg Prod.snd h)
      · exact absurd (congrArg Prod.snd h) hz'ne
    have hcard := Finset.card_le_card hsub
    simpa using hcard

/-- Each claimed edge is counted at most twice in the degree sum over `A`, once per
endpoint. -/
theorem vDeg_sum_le_two {A : Finset (Fin n)} (E : Finset (Sym2 (Fin n))) :
    ∑ u ∈ A, vDeg A E u ≤ 2 * E.card := by
  induction E using Finset.induction with
  | empty =>
    refine Nat.le_of_eq (Finset.sum_eq_zero fun u _ => ?_)
    show ((A.erase u).filter (fun z => s(u, z) ∈ (∅ : Finset (Sym2 (Fin n))))).card = 0
    have hf : ((A.erase u).filter
        (fun z => s(u, z) ∈ (∅ : Finset (Sym2 (Fin n))))) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr
        (fun z hz => Finset.notMem_empty (s(u, z)) (Finset.mem_filter.mp hz).2)
    rw [hf]
    rfl
  | insert e E hne ih =>
    obtain ⟨a, b, rfl⟩ := sym2_eq_pair e
    have hcard : (insert s(a, b) E).card = E.card + 1 :=
      Finset.card_insert_of_notMem hne
    have hsplit : ∀ u ∈ A, vDeg A (insert s(a, b) E) u
        = vDeg A E u + ((A.erase u).filter fun z => s(u, z) = s(a, b)).card := by
      intro u _
      have h1 : ((A.erase u).filter fun z => s(u, z) ∈ insert s(a, b) E)
          = ((A.erase u).filter fun z => s(u, z) ∈ E)
            ∪ ((A.erase u).filter fun z => s(u, z) = s(a, b)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
        tauto
      have hdisj : Disjoint ((A.erase u).filter fun z => s(u, z) ∈ E)
          ((A.erase u).filter fun z => s(u, z) = s(a, b)) := by
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have h1' : s(u, z) ∈ E := (Finset.mem_filter.mp hz1).2
        have h2' : s(u, z) = s(a, b) := (Finset.mem_filter.mp hz2).2
        rw [h2'] at h1'
        exact hne h1'
      show ((A.erase u).filter fun z => s(u, z) ∈ insert s(a, b) E).card
          = ((A.erase u).filter fun z => s(u, z) ∈ E).card
            + ((A.erase u).filter fun z => s(u, z) = s(a, b)).card
      rw [h1, Finset.card_union_of_disjoint hdisj]
    have hzero : ∀ u ∈ A, u ∉ (insert a {b} : Finset (Fin n)) →
        ((A.erase u).filter fun z => s(u, z) = s(a, b)).card = 0 := by
      intro u _ hu
      have hf : ((A.erase u).filter fun z => s(u, z) = s(a, b)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
        have hpair : s(u, z) = s(a, b) := (Finset.mem_filter.mp hz).2
        rcases (Sym2.mk_eq_mk_iff (p := (u, z)) (q := (a, b))).mp hpair with h | h
        · have h' : u = a := congrArg Prod.fst h
          have hmem : u ∈ (insert a {b} : Finset (Fin n)) := by
            rw [h']
            exact Finset.mem_insert_self a ({b} : Finset (Fin n))
          exact hu hmem
        · have h' : u = b := congrArg Prod.fst h
          have hmem : u ∈ (insert a {b} : Finset (Fin n)) := by
            rw [h']
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact hu hmem
      rw [hf]
      exact Finset.card_empty
    have hAB : (A ∩ insert a {b} : Finset (Fin n)).card ≤ 2 := by
      have h1 : ((A ∩ insert a {b} : Finset (Fin n))).card
          ≤ (insert a {b} : Finset (Fin n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 : (insert a {b} : Finset (Fin n)).card ≤ 2 := by
        have h3 := Finset.card_insert_le a ({b} : Finset (Fin n))
        have h4 : ({b} : Finset (Fin n)).card = 1 := Finset.card_singleton b
        omega
      omega
    have hsum : ∑ u ∈ A, vDeg A (insert s(a, b) E) u
        = ∑ u ∈ A, vDeg A E u
          + ∑ u ∈ A, ((A.erase u).filter fun z => s(u, z) = s(a, b)).card := by
      rw [Finset.sum_congr rfl fun u hu => hsplit u hu, Finset.sum_add_distrib]
    have h2 : ∑ u ∈ A, ((A.erase u).filter fun z => s(u, z) = s(a, b)).card
        ≤ (A ∩ insert a {b}).card := by
      rw [← Finset.sum_subset (Finset.inter_subset_left : A ∩ insert a {b} ⊆ A)
        (fun u hu hu' => hzero u hu (fun hc => hu' (Finset.mem_inter.mpr ⟨hu, hc⟩)))]
      refine le_trans (Finset.sum_le_sum fun u _ => degEdge_le_one) ?_
      simp
    calc ∑ u ∈ A, vDeg A (insert s(a, b) E) u
        = ∑ u ∈ A, vDeg A E u
          + ∑ u ∈ A, ((A.erase u).filter fun z => s(u, z) = s(a, b)).card := hsum
      _ ≤ 2 * E.card + 2 := by omega
      _ = 2 * (insert s(a, b) E).card := by rw [hcard]; ring

/-- `vDeg` is monotone in the edge set. -/
theorem vDeg_edge_mono {S : Finset (Fin n)} {E E' : Finset (Sym2 (Fin n))} (h : E ⊆ E')
    (u : Fin n) : vDeg S E u ≤ vDeg S E' u := by
  refine Finset.card_le_card ?_
  intro z hz
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, h (Finset.mem_filter.mp hz).2⟩

/-- `vDeg` is additive over a partition of the edge set into an old part and the rest. -/
theorem vDeg_add {S : Finset (Fin n)} {E0 E : Finset (Sym2 (Fin n))} (h : E0 ⊆ E) (u : Fin n) :
    vDeg S E u = vDeg S E0 u + vDeg S (E \ E0) u := by
  show ((S.erase u).filter fun z => s(u, z) ∈ E).card
      = ((S.erase u).filter fun z => s(u, z) ∈ E0).card
        + ((S.erase u).filter fun z => s(u, z) ∈ E \ E0).card
  have hsplit : ((S.erase u).filter fun z => s(u, z) ∈ E)
      = ((S.erase u).filter fun z => s(u, z) ∈ E0)
        ∪ ((S.erase u).filter fun z => s(u, z) ∈ E \ E0) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hE⟩
      by_cases h0 : s(u, z) ∈ E0
      · exact Or.inl ⟨hz, h0⟩
      · exact Or.inr ⟨hz, hE, h0⟩
    · rintro (⟨hz, h0⟩ | ⟨hz, hE, -⟩)
      · exact ⟨hz, h h0⟩
      · exact ⟨hz, hE⟩
  have hdisj : Disjoint ((S.erase u).filter fun z => s(u, z) ∈ E0)
      ((S.erase u).filter fun z => s(u, z) ∈ E \ E0) :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

/-- Builder sub-state: initial phase pending (`r1`), attaching with the phase's triangle
`T3`, clean set `S4` and attached set `A`, or finished (`done`). -/
inductive SubSt (n : ℕ) where
  | r1 : SubSt n
  | att (T3 S4 A : Finset (Fin n)) : SubSt n
  | done : SubSt n

/-- The builder state carried by the invariant. -/
structure GState (n : ℕ) where
  /-- Number of phases started. -/
  P : ℕ
  /-- Builder pool. -/
  W : Finset (Fin n)
  /-- Degree budget, always `302 * P + 1`. -/
  d : ℕ
  /-- Bob turns played so far. -/
  t : ℕ
  /-- Bob's clique vertices (union of completed phase triangles). -/
  C : Finset (Fin n)
  /-- Sub-state. -/
  sub : SubSt n

/-- The eligible attach candidates: pool vertices outside `S4` with no claimed edge to
the triangle. -/
def elig (X Y : Finset (Sym2 (Fin n))) (sg : GState n) : Finset (Fin n) :=
  match sg.sub with
  | SubSt.att T3 S4 _ => (sg.W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ X ∪ Y
  | _ => ∅

/-- Claiming the edge set `F` (adding it to the claimed board `B`, giving `B'`) can knock
out only candidates in `K`: a candidate clean w.r.t. `B` but killed at the new board lies
in `K`. -/
theorem candKill_card {W S4 T3 : Finset (Fin n)} {B B' F : Finset (Sym2 (Fin n))}
    {K : Finset (Fin n)}
    (_hB : B ∪ F = B')
    (hK : ∀ x ∈ W \ S4, (∀ v ∈ T3, s(x, v) ∉ B) → (∃ v ∈ T3, s(x, v) ∈ B') → x ∈ K) :
    ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ B).card
      ≤ ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ B').card + K.card := by
  have hsub : (W \ S4).filter (fun u => ∀ v ∈ T3, s(u, v) ∉ B) ⊆
      (W \ S4).filter (fun u => ∀ v ∈ T3, s(u, v) ∉ B') ∪ K := by
    intro x hx
    by_cases hx2 : ∀ v ∈ T3, s(x, v) ∉ B'
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hx2⟩)
    · have hex : ∃ v ∈ T3, s(x, v) ∈ B' := by
        by_contra hc
        exact hx2 (fun v hv hmem => hc ⟨v, hv, hmem⟩)
      exact Finset.mem_union_right _
        (hK x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 hex)
  calc ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ B).card
      ≤ ((W \ S4).filter (fun u => ∀ v ∈ T3, s(u, v) ∉ B') ∪ K).card :=
        Finset.card_le_card hsub
    _ ≤ ((W \ S4).filter (fun u => ∀ v ∈ T3, s(u, v) ∉ B')).card + K.card :=
        Finset.card_union_le _ _

/-- At most one attach candidate is joined to the triangle by any single edge: two
distinct candidates killed by the same edge would both be `W \ S4` vertices joined to a
triangle vertex by it, forcing the edge to be `s(u, v)` and `s(v, u)` with `u ∈ W \ S4`
and `v ∈ T3 ⊆ S4`. -/
theorem kill_le_one {W S4 T3 : Finset (Fin n)} (hT3 : T3 ⊆ S4) {e : Sym2 (Fin n)} :
    ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e).card ≤ 1 := by
  rcases Finset.eq_empty_or_nonempty
      ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e) with h0 | hne
  · simp [h0]
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨huSD, hupred⟩ := Finset.mem_filter.mp hu
    obtain ⟨huW, huNS4⟩ := Finset.mem_sdiff.mp huSD
    obtain ⟨v', hv'T3, huv'⟩ := hupred
    have hsub : ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e) ⊆ {u} := by
      intro z hz
      obtain ⟨hzSD, hzpred⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzW, hzNS4⟩ := Finset.mem_sdiff.mp hzSD
      obtain ⟨v, hvT3, hzv⟩ := hzpred
      have hEq : s(z, v) = s(u, v') := hzv.trans huv'.symm
      rcases (Sym2.mk_eq_mk_iff (p := (z, v)) (q := (u, v'))).mp hEq with h | h
      · exact Finset.mem_singleton.mpr (congrArg Prod.fst h)
      · have hzv' : z = v' := congrArg Prod.fst h
        subst hzv'
        exact absurd (hT3 hv'T3) hzNS4
    have hcard := Finset.card_le_card hsub
    simpa using hcard

/-- One edge kills at most one attach candidate. -/
theorem candKill_one {W S4 T3 : Finset (Fin n)} (hT3 : T3 ⊆ S4)
    {B B' : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (hB : B ∪ {e} = B') :
    ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ B).card
      ≤ ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ B').card + 1 := by
  have hK1 := kill_le_one (W := W) hT3 (e := e)
  refine le_trans (candKill_card hB
    (K := (W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e) ?_) (by omega)
  intro x hx hxclr hxkill
  obtain ⟨v, hvT3, hve⟩ := hxkill
  have hve' : s(x, v) ∈ B ∪ {e} := by rw [hB]; exact hve
  rcases Finset.mem_union.mp hve' with hve | hve
  · exact absurd hve (hxclr v hvT3)
  · rw [Finset.mem_singleton] at hve
    exact Finset.mem_filter.mpr ⟨hx, v, hvT3, hve⟩

/-- `Sym2` edges are invariant under swapping the endpoints. -/
theorem sym2_mk_swap {x y : Fin n} : s(x, y) = s(y, x) :=
  Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- The candidates killed by claimed edges into the triangle number at most the total
triangle degree: each killed candidate `x` is joined by a claimed edge to some triangle
vertex `v`, distinct killed candidates give distinct edges, and each such edge is
counted once in `vDeg W E v`. -/
theorem kill_sum {W S4 T3 : Finset (Fin n)} (hT3S4 : T3 ⊆ S4) {E : Finset (Sym2 (Fin n))} :
    ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) ∈ E).card ≤ ∑ v ∈ T3, vDeg W E v := by
  have hsub : ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) ∈ E) ⊆
      T3.biUnion fun v => (W.erase v).filter fun z => s(v, z) ∈ E := by
    intro x hx
    obtain ⟨hxSD, hxex⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxW, hxS4⟩ := Finset.mem_sdiff.mp hxSD
    obtain ⟨v, hvT3, hxv⟩ := hxex
    refine Finset.mem_biUnion.mpr ⟨v, hvT3, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun hxc => hxS4 (by rw [hxc]; exact hT3S4 hvT3), hxW⟩,
        by rw [sym2_mk_swap]; exact hxv⟩⟩
  calc ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) ∈ E).card
      ≤ (T3.biUnion fun v => (W.erase v).filter fun z => s(v, z) ∈ E).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ T3, ((W.erase v).filter fun z => s(v, z) ∈ E).card := Finset.card_biUnion_le
    _ = ∑ v ∈ T3, vDeg W E v := rfl

/- ## The Y-side invariant -/

/-- The Y-side builder invariant: `Y` carries a valid state `sg`.  The first five
conjuncts are standing (budget, clique, pool-above-clique, closed-form pool bound);
the match part constrains the sub-state.  Runnability of every phase `i ≤ P0` follows
from the closed form via `builder_phases`, so it is not carried. -/
def StateOK (n : ℕ) (Y : Finset (Sym2 (Fin n))) (sg : GState n) : Prop :=
  sg.d = 302 * sg.P + 1 ∧
  sg.C.card = 3 * sg.P ∧
  (∀ a ∈ sg.C, ∀ b ∈ sg.C, a ≠ b → s(a, b) ∈ Y) ∧
  (∀ u ∈ sg.W, ∀ c ∈ sg.C, s(u, c) ∈ Y) ∧
  Disjoint sg.C sg.W ∧
  100 ^ sg.P * sg.W.card + (900 * sg.P + 16) * 100 ^ sg.P ≥ 49 ^ sg.P * n ∧
  match sg.sub with
  | SubSt.r1 => sg.P < P0 (Nat.log2 n) ∧ sg.t = 0
  | SubSt.att T3 S4 A =>
      sg.P < P0 (Nat.log2 n) ∧ sg.t ≤ (sg.P + 1) * (n + 2) + A.card + 1 ∧
      T3.card = 3 ∧ T3 ⊆ S4 ∧ S4 ⊆ sg.W ∧ S4.card = 4 ∧ A ⊆ sg.W \ S4 ∧
      (∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∈ Y) ∧
      (∀ u ∈ A, ∀ v ∈ T3, s(u, v) ∈ Y)
  | SubSt.done => P0 (Nat.log2 n) ≤ sg.P

/-- The abstract builder invariant of the blocker contract. -/
def Inv (n : ℕ) (Y : Finset (Sym2 (Fin n))) : Prop := ∃ sg : GState n, StateOK n Y sg

/- ## The X-dependent position predicate -/

/-- The position-side conditions.  In `att` mode the state carries the phase-start
snapshots `X0 Y0`: the degree invariant holds w.r.t. the snapshot, Bob has claimed at
most four edges per attach turn since the snapshot, Alice has moved at most `|A|` times
since the snapshot (`|A| + 1` at Bob-to-move; the `b = true` implications record the
tighter Alice-to-move bound), and the supply bound `|W| ≤ 3d + 4 + 2|A| + |elig|` holds
(tighter by one at Alice-to-move, whose pending kill can cost one more candidate).  The
cardinality guards bound the claimed edges in terms of Bob's turn count, which via the
sub-state turn bound keeps at least four free edges while the machine runs.  The attach
edges and the triangle edges are absent from the snapshot: they are claimed after the
phase start, which dates them for the phase-close degree accounting.  In the initial
`r1` state the degree invariant holds w.r.t. a snapshot of the starting position. -/
def PoolOK (n : ℕ) (b : Bool) (X Y : Finset (Sym2 (Fin n))) (sg : GState n) : Prop :=
  X ∩ Y = ∅ ∧
  (match sg.sub with
    | SubSt.done => True
    | _ => Y.card ≤ 4 * sg.t ∧ X.card ≤ sg.t + 1 ∧ (b = true → X.card ≤ sg.t)) ∧
  match sg.sub with
  | SubSt.att T3 _ A =>
      ∃ X0 Y0 : Finset (Sym2 (Fin n)),
        X0 ⊆ X ∧ Y0 ⊆ Y ∧
        (∀ w ∈ sg.W, vDeg sg.W (X0 ∪ Y0) w ≤ sg.d) ∧
        (∀ u ∈ A, ∀ v ∈ T3, s(u, v) ∉ X0 ∪ Y0) ∧
        (∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∉ X0 ∪ Y0) ∧
        Y.card ≤ Y0.card + 4 * A.card + 4 ∧
        X.card ≤ X0.card + A.card + 1 ∧ (b = true → X.card ≤ X0.card + A.card) ∧
        sg.W.card ≤ 3 * sg.d + 4 + 2 * A.card + (elig X Y sg).card + 1 ∧
        (b = true → sg.W.card ≤ 3 * sg.d + 4 + 2 * A.card + (elig X Y sg).card)
  | SubSt.r1 =>
      ∃ X0 Y0 : Finset (Sym2 (Fin n)),
        X0 ⊆ X ∧ Y0 ⊆ Y ∧ (∀ w ∈ sg.W, vDeg sg.W (X0 ∪ Y0) w ≤ sg.d)
  | _ => True

/-- The abstract builder predicate of the blocker contract: a state satisfying the
Y-side invariant whose position satisfies the X-side conditions. -/
def Pool (n : ℕ) (b : Bool) (X Y : Finset (Sym2 (Fin n))) : Prop :=
  ∃ sg : GState n, StateOK n Y sg ∧ PoolOK n b X Y sg

/-- Counting tail of `pool_free_four`: the shared cardinality guards plus the turn bound
leave four free edges. -/
theorem free_four_of_guards {n : ℕ} (hn : 2 ^ 96 ≤ n) {X Y : Finset (Sym2 (Fin n))}
    {t : ℕ} (hYc : Y.card ≤ 4 * t) (hXc : X.card ≤ t + 1)
    (ht2 : t ≤ (P0 (Nat.log2 n) + 1) * (n + 2) + n + 2) :
    4 ≤ (boardEdges n \ (X ∪ Y)).card := by
  have hXY : (X ∪ Y).card ≤ 5 * t + 1 := by
    have h1 := Finset.card_union_le X Y
    omega
  have hf := board_fill hn ht2
  have hboard : (boardEdges n).card = n * (n - 1) / 2 := by
    rw [card_boardEdges, Nat.choose_two_right]
  have hsd : (boardEdges n \ (X ∪ Y)).card
      = (boardEdges n).card - ((X ∪ Y) ∩ boardEdges n).card := Finset.card_sdiff
  have hint : ((X ∪ Y) ∩ boardEdges n).card ≤ (X ∪ Y).card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

/-- At every non-terminal machine state the claimed board still offers at least four
free edges, so the machine always finds its four-edge turn set. -/
theorem pool_free_four {n : ℕ} (hn : 2 ^ 96 ≤ n) {b : Bool}
    {X Y : Finset (Sym2 (Fin n))} {P : ℕ} {W C : Finset (Fin n)} {d t : ℕ}
    {sub : SubSt n} (hst : StateOK n Y ⟨P, W, d, t, C, sub⟩)
    (hok : PoolOK n b X Y ⟨P, W, d, t, C, sub⟩) (hne : sub ≠ SubSt.done) :
    4 ≤ (boardEdges n \ (X ∪ Y)).card := by
  obtain ⟨-, hcard, -⟩ := hok
  obtain ⟨-, -, -, -, -, -, hmatch⟩ := hst
  cases sub with
  | done => exact absurd rfl hne
  | r1 =>
    obtain ⟨hPlt, ht0⟩ := hmatch
    obtain ⟨hYc, hXc, -⟩ := hcard
    have hYc2 : Y.card ≤ 4 * t := hYc
    have hXc2 : X.card ≤ t + 1 := hXc
    have ht0' : t = 0 := ht0
    have hPlt' : P < P0 (Nat.log2 n) := hPlt
    have ht2 : t ≤ (P0 (Nat.log2 n) + 1) * (n + 2) + n + 2 := by omega
    exact free_four_of_guards hn hYc2 hXc2 ht2
  | att T3 S4 A =>
    obtain ⟨hPlt, ht1, -, -, -, -, hAS4, -, -⟩ := hmatch
    obtain ⟨hYc, hXc, -⟩ := hcard
    have hYc2 : Y.card ≤ 4 * t := hYc
    have hXc2 : X.card ≤ t + 1 := hXc
    have ht1' : t ≤ (P + 1) * (n + 2) + A.card + 1 := ht1
    have hPlt' : P < P0 (Nat.log2 n) := hPlt
    have hstep : (P + 1) * (n + 2) ≤ (P0 (Nat.log2 n) + 1) * (n + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hAW : A ⊆ W := hAS4.trans Finset.sdiff_subset
    have hWle : W.card ≤ n := by
      have h1 := Finset.card_le_univ (W : Finset (Fin n))
      have h2 : Fintype.card (Fin n) = n := Fintype.card_fin n
      omega
    have hAle : A.card ≤ W.card := Finset.card_le_card hAW
    have hP0L : P0 (Nat.log2 n) ≤ Nat.log2 n := P0_le _
    have ht2 : t ≤ (P0 (Nat.log2 n) + 1) * (n + 2) + n + 2 := by omega
    exact free_four_of_guards hn hYc2 hXc2 ht2

/- ## Carrying `Pool` across Alice's move -/

/-- Alice's one-edge move preserves the position predicate.  The sub-state data is
untouched, the snapshot conditions are stable, and the cardinality guards have exactly
the slack needed for one Alice edge. -/
theorem poolT {X Y : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ boardEdges n \ (X ∪ Y)) (h : Pool n true X Y) :
    Pool n false (X ∪ {e}) Y := by
  obtain ⟨sg, hst, hXY, hcard, hcore⟩ := h
  obtain ⟨P, W, d, t, C, sub⟩ := sg
  obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
  have hneX : e ∉ X := fun hc => he2 (Finset.mem_union_left Y hc)
  have hneY : e ∉ Y := fun hc => he2 (Finset.mem_union_right X hc)
  have hcardX : (X ∪ {e}).card = X.card + 1 := by
    rw [Finset.union_singleton]
    exact Finset.card_insert_of_notMem hneX
  unfold StateOK at hst
  refine ⟨⟨P, W, d, t, C, sub⟩, hst, inter_empty ?_, ?_, ?_⟩
  · intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with hz1 | hz1
    · exact mem_inter_empty hXY hz1 hz2
    · rw [Finset.mem_singleton.mp hz1] at hz2
      exact hneY hz2
  · revert hcard
    cases sub with
    | r1 =>
        intro hcard
        refine ⟨hcard.1, ?_, ?_⟩
        · rw [hcardX]
          have hXt := hcard.2.2 rfl
          omega
        · exact fun hb => Bool.noConfusion hb
    | att _ _ _ =>
        intro hcard
        refine ⟨hcard.1, ?_, ?_⟩
        · rw [hcardX]
          have hXt := hcard.2.2 rfl
          omega
        · exact fun hb => Bool.noConfusion hb
    | done => intro _; exact trivial
  · revert hcore
    revert hst
    cases sub with
    | r1 =>
        intro _ hcore
        obtain ⟨X0, Y0, hX0, hY0, hdeg⟩ := hcore
        exact ⟨X0, Y0, fun z hz => Finset.mem_union_left _ (hX0 hz), hY0, hdeg⟩
    | done => intro _ _; exact trivial
    | att T3 S4 A =>
      intro hst hcore
      obtain ⟨X0, Y0, hX0, hY0, hdeg, hfresh, hTfresh, hYc, hXc1, hXc2, hSup1, hSup2⟩ := hcore
      obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hatt⟩ := hst
      obtain ⟨hP0, ht, hT3c, hT3S4, hS4W, hS4c, hAS4, hT3pair, hAT3⟩ := hatt
      have hE1 : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card
          ≤ (elig (X ∪ {e}) Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card + 1 := by
        simp only [elig]
        exact candKill_one hT3S4 (B := X ∪ Y) (B' := (X ∪ {e}) ∪ Y) (e := e)
          (by rw [Finset.union_assoc X Y {e}, Finset.union_assoc X {e} Y,
            Finset.union_comm Y {e}])
      refine ⟨X0, Y0, ?_, hY0, hdeg, hfresh, hTfresh, hYc, ?_, fun hb => Bool.noConfusion hb,
        ?_, fun hb => Bool.noConfusion hb⟩
      · intro z hz
        exact Finset.mem_union_left _ (hX0 hz)
      · rw [hcardX]
        have hXt := hXc2 rfl
        omega
      · have h2 := hSup2 rfl
        have h3 := hE1
        omega

/- ## Greedy clean sets -/

/-- Greedy independent-set selection: if every `w ∈ W` has at most `d` claimed edges
into `W` and `W` has at least `k * (d + 1)` vertices, then `W` contains a `k`-set with
no claimed edge between two of its members (Gebauer, Observation 3.1). -/
theorem exists_clean {n : ℕ} {E : Finset (Sym2 (Fin n))} {d : ℕ} :
    ∀ (k : ℕ) (W : Finset (Fin n)), (∀ w ∈ W, vDeg W E w ≤ d) →
      k * (d + 1) ≤ W.card →
      ∃ S : Finset (Fin n), S ⊆ W ∧ S.card = k ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a, b) ∉ E := by
  intro k
  induction k with
  | zero =>
    intro W _ _
    exact ⟨∅, Finset.empty_subset _, rfl, fun a ha => absurd ha (by simp)⟩
  | succ k ih =>
    intro W hdeg hnu
    have hpos : (1 : ℕ) ≤ (k + 1) * (d + 1) := by
      have h := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k))
        (Nat.succ_le_succ (Nat.zero_le d))
      simpa using h
    have hWne : W ≠ ∅ := by
      intro hc
      rw [hc, Finset.card_empty] at hnu
      omega
    obtain ⟨w, hw⟩ : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWne
    have hNcard : ((W.erase w).filter fun z => s(w, z) ∈ E).card ≤ d := by
      have h1 : ((W.erase w).filter fun z => s(w, z) ∈ E).card = vDeg W E w := rfl
      rw [h1]
      exact hdeg w hw
    have hIsub : insert w ((W.erase w).filter fun z => s(w, z) ∈ E) ⊆ W := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · rw [hz]; exact hw
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1
    have hInot : w ∉ (W.erase w).filter fun z => s(w, z) ∈ E := fun hc =>
      Finset.notMem_erase w W (Finset.mem_filter.mp hc).1
    have hIcard : (insert w ((W.erase w).filter fun z => s(w, z) ∈ E)).card
        = ((W.erase w).filter fun z => s(w, z) ∈ E).card + 1 :=
      Finset.card_insert_of_notMem hInot
    have hW'card : k * (d + 1)
        ≤ (W \ insert w ((W.erase w).filter fun z => s(w, z) ∈ E)).card := by
      have h1 : (W \ insert w ((W.erase w).filter fun z => s(w, z) ∈ E)).card
          + (insert w ((W.erase w).filter fun z => s(w, z) ∈ E)).card = W.card :=
        Finset.card_sdiff_add_card_eq_card hIsub
      have h2 : (k + 1) * (d + 1) = k * (d + 1) + (d + 1) := Nat.succ_mul k (d + 1)
      omega
    have hW'deg : ∀ z ∈ W \ insert w ((W.erase w).filter fun z => s(w, z) ∈ E),
        vDeg (W \ insert w ((W.erase w).filter fun z => s(w, z) ∈ E)) E z ≤ d := by
      intro z hz
      have hzW : z ∈ W := (Finset.mem_sdiff.mp hz).1
      exact le_trans (vDeg_mono Finset.sdiff_subset z) (hdeg z hzW)
    obtain ⟨S', hS'W, hS'c, hS'clean⟩ :=
      ih (W \ insert w ((W.erase w).filter fun z => s(w, z) ∈ E)) hW'deg hW'card
    have hnotin : w ∉ S' := fun hc =>
      (Finset.mem_sdiff.mp (hS'W hc)).2 (Finset.mem_insert_self w _)
    refine ⟨insert w S', ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with hz | hz
      · rw [hz]; exact hw
      · exact (Finset.mem_sdiff.mp (hS'W hz)).1
    · rw [Finset.card_insert_of_notMem hnotin, hS'c]
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha' | ha' <;>
        rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · -- a = w, b ∈ S'
        rw [ha']
        intro hse
        have hbW : b ∈ W := (Finset.mem_sdiff.mp (hS'W hb')).1
        refine (Finset.mem_sdiff.mp (hS'W hb')).2 (Finset.mem_insert_of_mem ?_)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun hc => hab (ha'.trans hc.symm), hbW⟩, hse⟩
      · -- b = w, a ∈ S'
        rw [hb']
        intro hse
        have haW : a ∈ W := (Finset.mem_sdiff.mp (hS'W ha')).1
        refine (Finset.mem_sdiff.mp (hS'W ha')).2 (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun hc => hab (hc.trans hb'.symm), haW⟩, ?_⟩
        rwa [Sym2.eq_swap]
      · exact hS'clean a ha' b hb' hab

/- ## The attach step -/

/-- The three attach edges from candidate `u` to the phase triangle `T3`. -/
def attach3 (u : Fin n) (T3 : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  T3.image fun v => s(u, v)

/-- The attach edges are three distinct edges when `u` is outside the triangle. -/
theorem attach3_card {u : Fin n} {T3 : Finset (Fin n)} (hT3 : T3.card = 3)
    (hu : u ∉ T3) : (attach3 u T3).card = 3 := by
  show (T3.image fun v => s(u, v)).card = 3
  rw [Finset.card_image_of_injOn]
  · exact hT3
  · intro a ha b hb hab
    have hab' : s(u, a) = s(u, b) := hab
    rcases (Sym2.mk_eq_mk_iff (p := (u, a)) (q := (u, b))).mp hab' with hab' | hab'
    · exact congrArg Prod.snd hab'
    · have hau : a = u := congrArg Prod.snd hab'
      rw [hau] at ha
      exact absurd ha hu

/-- The attach edges of `u` kill no candidate other than `u`: an edge `s(x, v)` equal to
an attach edge `s(u, v')` forces `x = u` or `x = v' ∈ T3`, and candidates live outside
`S4` while the triangle sits inside it. -/
theorem attach3_kills_self {W S4 T3 : Finset (Fin n)} (hT3S4 : T3 ⊆ S4) {u : Fin n} :
    ∀ x ∈ W \ S4, x ≠ u → ∀ v ∈ T3, s(x, v) ∉ attach3 u T3 := by
  intro x hx hxu v hv hc
  obtain ⟨v', hv', he⟩ := Finset.mem_image.mp hc
  rcases (Sym2.mk_eq_mk_iff (p := (u, v')) (q := (x, v))).mp he with h | h
  · exact hxu (congrArg Prod.fst h).symm
  · have hxv : x = v' := (congrArg Prod.snd h).symm
    have hxT3 : x ∈ T3 := by rw [hxv]; exact hv'
    exact (Finset.mem_sdiff.mp hx).2 (hT3S4 hxT3)

/-- The attach edges of a phase (all edges from attached candidates to the triangle) number
`3 * |A|`: the map `(u, v) ↦ s(u, v)` is injective on `A ×ˢ T3` since distinct candidates
are outside the triangle. -/
theorem attEdges_card {A T3 : Finset (Fin n)} {W S4 : Finset (Fin n)} (hT3 : T3.card = 3)
    (hT3S4 : T3 ⊆ S4) (hAS4 : A ⊆ W \ S4) :
    ((A ×ˢ T3).image fun p => s(p.1, p.2)).card = 3 * A.card := by
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, hT3, Nat.mul_comm]
  · intro p hp q hq hpq
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    obtain ⟨-, hv'⟩ := Finset.mem_product.mp hq
    rcases (Sym2.mk_eq_mk_iff (p := (p.1, p.2)) (q := (q.1, q.2))).mp hpq with h | h
    · exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · have hp1q2 : p.1 = q.2 := congrArg Prod.fst h
      rw [hp1q2] at hu
      exact absurd (hT3S4 hv') (Finset.mem_sdiff.mp (hAS4 hu)).2

/-- An attach edge joins a candidate to the triangle, never two candidates: attach edges
contribute nothing to the internal-`A` degree of an attached vertex. -/
theorem vDeg_attEdges_zero {W T3 S4 A : Finset (Fin n)} (hT3S4 : T3 ⊆ S4) (hAS4 : A ⊆ W \ S4)
    {u : Fin n} (hu : u ∈ A) : vDeg A ((A ×ˢ T3).image fun p => s(p.1, p.2)) u = 0 := by
  have hf : ((A.erase u).filter
      fun z => s(u, z) ∈ (A ×ˢ T3).image fun p => s(p.1, p.2)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨hzA, hmem⟩ := Finset.mem_filter.mp hz
    have hzA' : z ∈ A := Finset.mem_of_mem_erase hzA
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hmem
    obtain ⟨-, hv⟩ := Finset.mem_product.mp hp
    rcases (Sym2.mk_eq_mk_iff (p := (p.1, p.2)) (q := (u, z))).mp he with h | h
    · have hp2z : p.2 = z := congrArg Prod.snd h
      rw [hp2z] at hv
      exact (Finset.mem_sdiff.mp (hAS4 hzA')).2 (hT3S4 hv)
    · have hp2u : p.2 = u := congrArg Prod.snd h
      rw [hp2u] at hv
      exact (Finset.mem_sdiff.mp (hAS4 hu)).2 (hT3S4 hv)
  show ((A.erase u).filter
      fun z => s(u, z) ∈ (A ×ˢ T3).image fun p => s(p.1, p.2)).card = 0
  rw [hf]
  exact Finset.card_empty

/-- The attached set is disjoint from the triangle: its vertices lie outside `S4`,
which contains the triangle. -/
theorem att_tri_inter_empty {W T3 S4 A : Finset (Fin n)} (hT3S4 : T3 ⊆ S4)
    (hAS4 : A ⊆ W \ S4) : A ∩ T3 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  obtain ⟨ha, ht⟩ := Finset.mem_inter.mp hu
  exact (Finset.mem_sdiff.mp (hAS4 ha)).2 (hT3S4 ht)

/-- The three edges of the phase triangle. -/
def triEdges (T3 : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((T3 ×ˢ T3).filter fun p => p.1 ≠ p.2).image fun p => s(p.1, p.2)

theorem mem_triEdges {T3 : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T3) (hb : b ∈ T3)
    (hab : a ≠ b) : s(a, b) ∈ triEdges T3 :=
  Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
    rfl⟩

/-- The triangle edges of a 3-set number at least three: two edges of a star at one
vertex plus the edge between the other two vertices. -/
theorem triEdges_card_ge {T3 : Finset (Fin n)} (hT3 : T3.card = 3) :
    3 ≤ (triEdges T3).card := by
  have hne : T3.Nonempty := Finset.card_pos.mp (by rw [hT3]; norm_num)
  obtain ⟨c, hc⟩ := hne
  have hc2 : (T3.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc, hT3]
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (show 0 < (T3.erase c).card by rw [hc2]; norm_num)
  obtain ⟨hv₂ne, hv₂T⟩ := Finset.mem_erase.mp hv₂
  have hv₃card : ((T3.erase c).erase v₂).card = 1 := by
    rw [Finset.card_erase_of_mem hv₂, hc2]
  obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp
    (show 0 < ((T3.erase c).erase v₂).card by rw [hv₃card]; norm_num)
  obtain ⟨hv₃v₂ne, hv₃E⟩ := Finset.mem_erase.mp hv₃
  obtain ⟨hv₃ne, hv₃T⟩ := Finset.mem_erase.mp hv₃E
  set S₁ := (T3.erase c).image (fun v => s(v, c)) with hS₁def
  have hS₁sub : S₁ ⊆ triEdges T3 := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact mem_triEdges (Finset.mem_of_mem_erase hv) hc (Finset.ne_of_mem_erase hv)
  have hS₁card : S₁.card = 2 := by
    rw [hS₁def, Finset.card_image_of_injOn]
    · rw [hc2]
    · intro v hv v' hv' hve
      rcases (Sym2.mk_eq_mk_iff (p := (v, c)) (q := (v', c))).mp hve with h | h
      · exact congrArg Prod.fst h
      · exact absurd (congrArg Prod.fst h) (Finset.ne_of_mem_erase hv)
  have he₃ : s(v₂, v₃) ∈ triEdges T3 :=
    mem_triEdges hv₂T hv₃T (fun hcc => hv₃v₂ne hcc.symm)
  have hnot : s(v₂, v₃) ∉ S₁ := by
    intro hmem
    obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hmem
    rcases (Sym2.mk_eq_mk_iff (p := (v, c)) (q := (v₂, v₃))).mp hve with h | h
    · exact hv₃ne (congrArg Prod.snd h).symm
    · exact hv₂ne (congrArg Prod.snd h).symm
  calc 3 = S₁.card + 1 := by rw [hS₁card]
    _ = (insert s(v₂, v₃) S₁).card := by rw [Finset.card_insert_of_notMem hnot]
    _ ≤ (triEdges T3).card := by
        refine Finset.card_le_card ?_
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact he₃
        · exact hS₁sub he

/-- The triangle edges of a 3-set number exactly three: they are the complete graph's
edge set `KE T3`, which has `T3.choose 2 = 3` edges. -/
theorem triEdges_card {T3 : Finset (Fin n)} (hT3 : T3.card = 3) :
    (triEdges T3).card = 3 := by
  have hsub : triEdges T3 ⊆ KE T3 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, b⟩ := Finset.mem_product.mp hpP
    rw [mem_KE_iff]
    exact ⟨p.1, a, p.2, b, hne, rfl⟩
  have h1 : (triEdges T3).card ≤ (T3.card).choose 2 := by
    calc (triEdges T3).card ≤ (KE T3).card := Finset.card_le_card hsub
      _ = (T3.card).choose 2 := KE_card T3
  rw [hT3] at h1
  have h3 : (3 : ℕ).choose 2 = 3 := by norm_num
  have h2 := triEdges_card_ge hT3
  omega

/-- Attach edges and triangle edges are disjoint: an attach edge has an endpoint in `A`,
which is disjoint from the triangle. -/
theorem attEdges_disjoint_triEdges {W T3 S4 A : Finset (Fin n)} (hT3S4 : T3 ⊆ S4)
    (hAS4 : A ⊆ W \ S4) :
    Disjoint ((A ×ˢ T3).image fun p => s(p.1, p.2)) (triEdges T3) := by
  have hATmem : ∀ u ∈ A, u ∉ T3 := by
    intro u hu ht
    have hm : u ∈ (A ∩ T3 : Finset (Fin n)) := Finset.mem_inter.mpr ⟨hu, ht⟩
    rw [att_tri_inter_empty hT3S4 hAS4] at hm
    exact Finset.notMem_empty u hm
  refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp he1
  obtain ⟨hp1, -⟩ := Finset.mem_product.mp hp
  obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp he2
  obtain ⟨hq1, -⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq1a, hq1b⟩ := Finset.mem_product.mp hq1
  rcases (Sym2.mk_eq_mk_iff (p := (p.1, p.2)) (q := (q.1, q.2))).mp (hpe.trans hqe.symm) with
    h | h
  · have h1 : p.1 = q.1 := congrArg Prod.fst h
    rw [h1] at hp1
    exact hATmem q.1 hp1 hq1a
  · have h1 : p.1 = q.2 := congrArg Prod.fst h
    rw [h1] at hp1
    exact hATmem q.2 hp1 hq1b

/-- `vDeg` is monotone in the vertex set. -/
theorem vDeg_vertex_mono {A W : Finset (Fin n)} (hAW : A ⊆ W) {E : Finset (Sym2 (Fin n))}
    (u : Fin n) : vDeg A E u ≤ vDeg W E u := by
  refine Finset.card_le_card ?_
  intro z hz
  refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hz).2⟩
  exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_filter.mp hz).1,
    hAW (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)⟩

/-- `vDeg` is at most the number of edges: the neighbours are injected into `E` by
`z ↦ s(v, z)`. -/
theorem vDeg_le_card {W : Finset (Fin n)} {E : Finset (Sym2 (Fin n))} {v : Fin n} :
    vDeg W E v ≤ E.card := by
  have hinj : ∀ z1 ∈ (W.erase v).filter fun z => s(v, z) ∈ E, ∀
      z2 ∈ (W.erase v).filter fun z => s(v, z) ∈ E, s(v, z1) = s(v, z2) → z1 = z2 := by
    intro z1 hz1 z2 hz2 hEq
    have h2 : z2 ≠ v := Finset.ne_of_mem_erase (Finset.mem_filter.mp hz2).1
    rcases (Sym2.mk_eq_mk_iff (p := (v, z1)) (q := (v, z2))).mp hEq with h | h
    · exact congrArg Prod.snd h
    · exact absurd (congrArg Prod.fst h).symm h2
  have himg : ((W.erase v).filter fun z => s(v, z) ∈ E).image (fun z => s(v, z)) ⊆ E :=
    fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hz).2
  have h1 : ((W.erase v).filter fun z => s(v, z) ∈ E).card
      = (((W.erase v).filter fun z => s(v, z) ∈ E).image (fun z => s(v, z))).card :=
    (Finset.card_image_of_injOn hinj).symm
  rw [show vDeg W E v = ((W.erase v).filter fun z => s(v, z) ∈ E).card from rfl, h1]
  exact Finset.card_le_card himg

/-- If no edge of `E` joins two distinct vertices of `A`, the internal-`A` degrees
vanish. -/
theorem vDeg_zero_of_no_edges {A : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hE : ∀ e ∈ E, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≠ s(a, b)) {u : Fin n} (hu : u ∈ A) :
    vDeg A E u = 0 := by
  have hf : ((A.erase u).filter fun z => s(u, z) ∈ E) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    have hzA : z ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1
    have hzu : z ≠ u := Finset.ne_of_mem_erase (Finset.mem_filter.mp hz).1
    exact hE (s(u, z)) (Finset.mem_filter.mp hz).2 u hu z hzA hzu.symm rfl
  show ((A.erase u).filter fun z => s(u, z) ∈ E).card = 0
  rw [hf]
  exact Finset.card_empty

/-- Attach edges and triangle edges never run between two attached candidates: each has
an endpoint on the triangle, which is disjoint from `A`. -/
theorem vDeg_harmless_zero {W T3 S4 A : Finset (Fin n)} (hT3S4 : T3 ⊆ S4)
    (hAS4 : A ⊆ W \ S4) {u : Fin n} (hu : u ∈ A) :
    vDeg A (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3) u = 0 := by
  have hATmem : ∀ v ∈ A, v ∉ T3 := by
    intro v hv ht
    have hm : v ∈ (A ∩ T3 : Finset (Fin n)) := Finset.mem_inter.mpr ⟨hv, ht⟩
    rw [att_tri_inter_empty hT3S4 hAS4] at hm
    exact Finset.notMem_empty v hm
  refine vDeg_zero_of_no_edges (A := A) ?_ hu
  intro e he a ha b hb hab hcon
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    rcases (Sym2.mk_eq_mk_iff (p := (p.1, p.2)) (q := (a, b))).mp hcon with h | h
    · have h1 : p.2 = b := congrArg Prod.snd h
      exact hATmem p.2 (by rw [h1]; exact hb) hp2
    · have h1 : p.2 = a := congrArg Prod.snd h
      exact hATmem p.2 (by rw [h1]; exact ha) hp2
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hq1, -⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1a, hq1b⟩ := Finset.mem_product.mp hq1
    rcases (Sym2.mk_eq_mk_iff (p := (q.1, q.2)) (q := (a, b))).mp hcon with h | h
    · have h1 : q.1 = a := congrArg Prod.fst h
      exact hATmem q.1 (by rw [h1]; exact ha) hq1a
    · have h1 : q.1 = b := congrArg Prod.fst h
      exact hATmem q.1 (by rw [h1]; exact hb) hq1a

/-- Phase-close growth bound: the internal-`A` degree growth since the snapshot sums to
at most `4|A| + 4`.  Each edge claimed since the snapshot contributes at most two, and
the harmless edges contribute nothing: the `3|A|` attach edges (one endpoint on the
triangle, disjoint from `A`) and the `3` triangle edges.  What remains is two per Bob
turn (one spare edge in each of the `|A| + 1` Bob turns since the snapshot) and two per
Alice move (also `|A| + 1`). -/
theorem growth_sum {X Y X0 Y0 : Finset (Sym2 (Fin n))} {W T3 S4 A : Finset (Fin n)}
    (hXY : X ∩ Y = ∅) (hX0 : X0 ⊆ X) (hY0 : Y0 ⊆ Y)
    (hT3 : T3.card = 3) (hT3S4 : T3 ⊆ S4) (hAS4 : A ⊆ W \ S4)
    (hatt : ∀ u ∈ A, ∀ v ∈ T3, s(u, v) ∈ Y)
    (htri : ∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∈ Y)
    (hfreshA : ∀ u ∈ A, ∀ v ∈ T3, s(u, v) ∉ X0 ∪ Y0)
    (hfreshT : ∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∉ X0 ∪ Y0)
    (hYc : Y.card ≤ Y0.card + 4 * A.card + 4)
    (hXc : X.card ≤ X0.card + A.card + 1) :
    ∑ u ∈ A, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u ≤ 4 * A.card + 4 := by
  have hHsubY : (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3) ⊆ Y \ Y0 := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_sdiff.mpr ⟨hatt p.1 hp1 p.2 hp2, fun h0 =>
        hfreshA p.1 hp1 p.2 hp2 (Finset.mem_union_right _ h0)⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hq1, hqne⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1a, hq1b⟩ := Finset.mem_product.mp hq1
      exact Finset.mem_sdiff.mpr ⟨htri q.1 hq1a q.2 hq1b hqne, fun h0 =>
        hfreshT q.1 hq1a q.2 hq1b hqne (Finset.mem_union_right _ h0)⟩
  have hXsubΔ : X \ X0 ⊆ (X ∪ Y) \ (X0 ∪ Y0) := by
    intro e he
    obtain ⟨heX, heNX0⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ heX, fun h0 => ?_⟩
    rcases Finset.mem_union.mp h0 with h0 | h0
    · exact heNX0 h0
    · exact Finset.notMem_empty e (by rw [← hXY]; exact Finset.mem_inter.mpr ⟨heX, hY0 h0⟩)
  have hsubY : ((X ∪ Y) \ (X0 ∪ Y0)) \ (X \ X0) ⊆ Y \ Y0 := by
    intro e he
    obtain ⟨heΔ, heX⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heXY, he0⟩ := Finset.mem_sdiff.mp heΔ
    rcases Finset.mem_union.mp heXY with heX' | heY
    · exfalso
      have heNX0 : e ∉ X0 := fun h0 => he0 (Finset.mem_union_left _ h0)
      exact heX (Finset.mem_sdiff.mpr ⟨heX', heNX0⟩)
    · exact Finset.mem_sdiff.mpr ⟨heY, fun h0 => he0 (Finset.mem_union_right _ h0)⟩
  have hstep1 : ∑ u ∈ A, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u
      ≤ ∑ u ∈ A, vDeg A (X \ X0) u + ∑ u ∈ A, vDeg A (Y \ Y0) u := by
    rw [Finset.sum_congr rfl (fun u _ => vDeg_add hXsubΔ u), Finset.sum_add_distrib]
    refine Nat.add_le_add (le_refl _) (Finset.sum_le_sum fun u _ => vDeg_edge_mono hsubY u)
  have hXbound : ∑ u ∈ A, vDeg A (X \ X0) u ≤ 2 * A.card + 2 := by
    refine le_trans (vDeg_sum_le_two (X \ X0)) ?_
    have hix : (X0 ∩ X : Finset (Sym2 (Fin n))) = X0 := by
      ext e
      simp only [Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hX0 h⟩⟩
    have hcd : (X \ X0).card = X.card - X0.card := by rw [Finset.card_sdiff, hix]
    omega
  have hHcard : (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3).card
      = 3 * A.card + (triEdges T3).card := by
    have h3 : Disjoint ((A ×ˢ T3).image fun p => s(p.1, p.2)) (triEdges T3) :=
      attEdges_disjoint_triEdges hT3S4 hAS4
    have h1 : ((A ×ˢ T3).image fun p => s(p.1, p.2)).card = 3 * A.card :=
      attEdges_card hT3 hT3S4 hAS4
    rw [Finset.card_union_of_disjoint h3, h1]
  have hYbound : ∑ u ∈ A, vDeg A (Y \ Y0) u ≤ 2 * A.card + 2 := by
    have hzero : ∑ u ∈ A,
        vDeg A (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3) u = 0 :=
      Finset.sum_eq_zero fun u hu => vDeg_harmless_zero hT3S4 hAS4 hu
    rw [Finset.sum_congr rfl (fun u _ => vDeg_add hHsubY u), Finset.sum_add_distrib, hzero,
      Nat.zero_add]
    refine le_trans (vDeg_sum_le_two _) ?_
    have hixT : (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3) ∩ (Y \ Y0)
        = ((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3 := by
      ext e
      simp only [Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hHsubY h⟩⟩
    have hiy : (Y0 ∩ Y : Finset (Sym2 (Fin n))) = Y0 := by
      ext e
      simp only [Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hY0 h⟩⟩
    have hcdH : ((Y \ Y0) \ (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3)).card
        = (Y \ Y0).card
          - (((A ×ˢ T3).image fun p => s(p.1, p.2)) ∪ triEdges T3).card := by
      rw [Finset.card_sdiff, hixT]
    have hYcard : (Y \ Y0).card = Y.card - Y0.card := by rw [Finset.card_sdiff, hiy]
    have h2 := triEdges_card_ge hT3
    omega
  calc ∑ u ∈ A, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u
      ≤ ∑ u ∈ A, vDeg A (X \ X0) u + ∑ u ∈ A, vDeg A (Y \ Y0) u := hstep1
    _ ≤ (2 * A.card + 2) + (2 * A.card + 2) := Nat.add_le_add hXbound hYbound
    _ = 4 * A.card + 4 := by omega

/-- Phase-close survivor count: at most every 75th attached candidate is deleted by the
growth filter.  A flagged candidate has grown by at least `300` since the snapshot (its
snapshot degree is at most `d`), while the total growth is at most `4|A| + 4`; hence
`75 |F| ≤ |A| + 1` for the flagged set `F`, which gives `74|A| ≤ 75|W'| + 1` for the
survivor pool `W' = A.filter (fun u => vDeg A (X ∪ Y) u ≤ d + 299)`. -/
theorem survivor_count {X Y X0 Y0 : Finset (Sym2 (Fin n))} {W T3 S4 A : Finset (Fin n)}
    {d : ℕ}
    (hXY : X ∩ Y = ∅) (hX0 : X0 ⊆ X) (hY0 : Y0 ⊆ Y) (hAW : A ⊆ W)
    (hT3 : T3.card = 3) (hT3S4 : T3 ⊆ S4) (hAS4 : A ⊆ W \ S4)
    (hatt : ∀ u ∈ A, ∀ v ∈ T3, s(u, v) ∈ Y)
    (htri : ∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∈ Y)
    (hdeg : ∀ w ∈ W, vDeg W (X0 ∪ Y0) w ≤ d)
    (hfreshA : ∀ u ∈ A, ∀ v ∈ T3, s(u, v) ∉ X0 ∪ Y0)
    (hfreshT : ∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∉ X0 ∪ Y0)
    (hYc : Y.card ≤ Y0.card + 4 * A.card + 4)
    (hXc : X.card ≤ X0.card + A.card + 1) :
    74 * A.card
      ≤ 75 * (A.filter fun u => vDeg A (X ∪ Y) u ≤ d + 299).card + 1 := by
  have hsub0 : (X0 ∪ Y0 : Finset (Sym2 (Fin n))) ⊆ X ∪ Y := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.mem_union_left _ (hX0 he)
    · exact Finset.mem_union_right _ (hY0 he)
  have hold : ∀ u ∈ A, vDeg A (X0 ∪ Y0) u ≤ d := fun u hu =>
    le_trans (vDeg_vertex_mono hAW u) (hdeg u (hAW hu))
  have hgrow := growth_sum hXY hX0 hY0 hT3 hT3S4 hAS4 hatt htri hfreshA hfreshT hYc hXc
  set W' := A.filter fun u => vDeg A (X ∪ Y) u ≤ d + 299 with hW'
  set F := A.filter fun u => d + 300 ≤ vDeg A (X ∪ Y) u with hF
  have hdisj : Disjoint W' F := Finset.disjoint_left.mpr fun u h1 h2 => by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hFW : W'.card + F.card = A.card := by
    have hu : W' ∪ F = A := by
      ext u
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      · intro h
        by_cases hc : vDeg A (X ∪ Y) u ≤ d + 299
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hc⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, by omega⟩)
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hFA : F ⊆ A := Finset.filter_subset _ _
  have hFlow : ∀ u ∈ F, 300 ≤ vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u := by
    intro u hu
    have huF := (Finset.mem_filter.mp hu).2
    have hold' := hold u (hFA hu)
    have hvd := vDeg_add (S := A) hsub0 u
    omega
  have hlow : F.card * 300 ≤ ∑ u ∈ F, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u := by
    have hsum : ∑ u ∈ F, (300 : ℕ) ≤ ∑ u ∈ F, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u :=
      Finset.sum_le_sum fun u hu => hFlow u hu
    rw [Finset.sum_const, smul_eq_mul] at hsum
    exact hsum
  have hFsub : ∑ u ∈ F, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u
      ≤ ∑ u ∈ A, vDeg A ((X ∪ Y) \ (X0 ∪ Y0)) u :=
    Finset.sum_le_sum_of_subset hFA
  have h3 : 300 * F.card ≤ 4 * A.card + 4 := by omega
  omega

/-- When the eligible supply is exhausted the survivor pool `W'` still holds at least
four vertices, so the close turn can pick its fresh clean 4-set `S4'` inside `W'`.  The
closed form and `pool_runnable` give `|W| ≥ 4 * (d + 1)` (from the raw closed form when
`P = 0`), the supply bound turns that into `|A| ≥ 5`, and `survivor_count` keeps all
but every 75th attached candidate. -/
theorem close_pool_four {n : ℕ} (hn : 2 ^ 96 ≤ n) {X Y : Finset (Sym2 (Fin n))}
    {P : ℕ} {W C : Finset (Fin n)} {d t : ℕ} {T3 S4 A : Finset (Fin n)}
    (hst : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hEl0 : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card = 0) :
    4 ≤ (A.filter fun u => vDeg A (X ∪ Y) u ≤ d + 299).card := by
  obtain ⟨hd, -, -, -, -, hcf, hmatch⟩ := hst
  obtain ⟨hPlt, -, hT3c, hT3S4, -, -, hAS4, hT3pair, hAT3⟩ := hmatch
  obtain ⟨hXY, -, hcore⟩ := hok
  obtain ⟨X0, Y0, hX0s, hY0s, hdeg, hfreshA, hfreshT, hYc0, hXc1, -, hSup1, -⟩ := hcore
  -- plain-form restatements (omega is blind to the projections)
  have hd' : d = 302 * P + 1 := hd
  have hcf' : 100 ^ P * W.card + (900 * P + 16) * 100 ^ P ≥ 49 ^ P * n := hcf
  have hPlt' : P < P0 (Nat.log2 n) := hPlt
  have hSup : W.card ≤ 3 * d + 4 + 2 * A.card + 0 + 1 := by
    rw [hEl0] at hSup1
    exact hSup1
  -- pool size: at least 4 * (d + 1)
  have hWlow : 4 * (d + 1) ≤ W.card := by
    rcases Nat.eq_zero_or_pos P with hPz | hPpos
    · have hP0 : P = 0 := by omega
      have h1 : (900 * P + 16) * 100 ^ P = 16 := by rw [hP0]; norm_num
      have h2 : 100 ^ P * W.card = W.card := by rw [hP0]; norm_num
      have h3 : 49 ^ P * n = n := by rw [hP0]; norm_num
      omega
    · have hrun := pool_runnable (n := n) hn (P := P) (ν := W.card) (by omega) hcf'
      have h4 : (4 : ℕ) * (d + 1) = 1208 * P + 8 := by rw [hd']; ring
      omega
  -- attached set size
  have hAlow : 5 ≤ A.card := by
    have h1 : W.card ≤ 3 * d + 5 + 2 * A.card := by omega
    rcases Nat.eq_zero_or_pos P with hPz | hPpos
    · have h1' : (900 * P + 16) * 100 ^ P = 16 := by rw [hPz]; norm_num
      have h2' : 100 ^ P * W.card = W.card := by rw [hPz]; norm_num
      have h3' : 49 ^ P * n = n := by rw [hPz]; norm_num
      omega
    · have hrun := pool_runnable (n := n) hn (P := P) (ν := W.card) (by omega) hcf'
      have h4 : (4 : ℕ) * (d + 1) = 1208 * P + 8 := by rw [hd']; ring
      have h5 : (2 : ℕ) * 5 + 3 * d + 5 ≤ W.card := by omega
      omega
  -- survivors
  have hdeg' : ∀ w ∈ W, vDeg W (X0 ∪ Y0) w ≤ d := hdeg
  have hs := survivor_count hXY hX0s hY0s (hAS4.trans Finset.sdiff_subset) hT3c hT3S4
    hAS4 hAT3 hT3pair hdeg' hfreshA hfreshT hYc0 hXc1
  omega

/-- A four-element superset of a three-element subset with one further given element. -/
theorem four_sub_of {α : Type*} [DecidableEq α] {E F : Finset α} {g : α}
    (hF : F ⊆ E) (hF3 : F.card = 3) (hg : g ∈ E) (hgF : g ∉ F) :
    ∃ S : Finset α, S ⊆ E ∧ S.card = 4 ∧ g ∈ S ∧ F ⊆ S := by
  refine ⟨insert g F, fun x hx => ?_, ?_, Finset.mem_insert_self _ _,
    fun x hx => Finset.mem_insert_of_mem hx⟩
  · rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; exact hg
    · exact hF hx
  · rw [Finset.card_insert_of_notMem hgF, hF3]

/-- A spare edge that kills no eligible candidate: at an attach turn the board still has
an edge outside the claimed position, outside the attach edges of `u`, and not equal to
any triangle edge of another candidate.  The count is `board_fill` against
`|X ∪ Y| ≤ 5t + 1`, three attach edges, and at most `3 * |elig|` killing edges. -/
theorem spare_exists {n : ℕ} (hn : 2 ^ 96 ≤ n) {X Y : Finset (Sym2 (Fin n))}
    {P : ℕ} {W C : Finset (Fin n)} {d t : ℕ} {T3 S4 A : Finset (Fin n)} {u : Fin n}
    (hst : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hu : u ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩) :
    ∃ e ∈ boardEdges n \ (X ∪ Y), e ∉ attach3 u T3 ∧
      ∀ x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩, x ≠ u → ∀ v ∈ T3, s(x, v) ≠ e := by
  obtain ⟨hXY, hcard, -⟩ := hok
  obtain ⟨hYc, hXc, -⟩ := hcard
  obtain ⟨-, -, -, -, -, -, hmatch⟩ := hst
  obtain ⟨hPlt, ht1, hT3c, hT3S4, -, -, hAS4, -, -⟩ := hmatch
  -- plain-form restatements
  have hYc' : Y.card ≤ 4 * t := hYc
  have hXc' : X.card ≤ t + 1 := hXc
  have hPlt' : P < P0 (Nat.log2 n) := hPlt
  have ht1' : t ≤ (P + 1) * (n + 2) + A.card + 1 := ht1
  have hstep : (P + 1) * (n + 2) ≤ (P0 (Nat.log2 n) + 1) * (n + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hAW : A ⊆ W := hAS4.trans Finset.sdiff_subset
  have hWle : W.card ≤ n := by
    have h1 := Finset.card_le_univ (W : Finset (Fin n))
    have h2 : Fintype.card (Fin n) = n := Fintype.card_fin n
    omega
  have hAle : A.card ≤ W.card := Finset.card_le_card hAW
  have ht2 : t ≤ (P0 (Nat.log2 n) + 1) * (n + 2) + n + 2 := by omega
  have hf := board_fill hn ht2
  have hboard : (boardEdges n).card = n * (n - 1) / 2 := by
    rw [card_boardEdges, Nat.choose_two_right]
  -- the eligible set unfolds to a filter on `W \ S4`
  have hEldef : elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩
      = (W \ S4).filter fun z => ∀ v ∈ T3, s(z, v) ∉ X ∪ Y := rfl
  have hElsub : elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩ ⊆ W := by
    rw [hEldef]
    intro z hz
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hElcard : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card ≤ n :=
    le_trans (Finset.card_le_card hElsub) hWle
  have hu' : u ∈ (W \ S4).filter fun z => ∀ v ∈ T3, s(z, v) ∉ X ∪ Y := by
    rw [← hEldef]; exact hu
  obtain ⟨huWS4, -⟩ := Finset.mem_filter.mp hu'
  have huT3 : u ∉ T3 := fun hmem => (Finset.mem_sdiff.mp huWS4).2 (hT3S4 hmem)
  -- the killing edges of the other candidates
  set K := (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).erase u |>.biUnion
    fun x => T3.image fun v => s(x, v) with hKdef
  have hKcard : K.card ≤ 3 * (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card := by
    have h1 := Finset.card_biUnion_le (s := (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).erase u)
      (t := fun x => T3.image fun v => s(x, v))
    rw [← hKdef] at h1
    have h2 : ∑ x ∈ (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).erase u,
        (T3.image fun v => s(x, v)).card
        ≤ ∑ _x ∈ (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).erase u, 3 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 : (T3.image fun v => s(x, v)).card ≤ T3.card := Finset.card_image_le
      omega
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h4 : ((elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).erase u).card
        ≤ (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    omega
  -- the forbidden edges are too few to cover the board
  have hforb : (X ∪ Y ∪ attach3 u T3 ∪ K).card
      ≤ (X ∪ Y).card + 3 + 3 * (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card := by
    have h1 : (X ∪ Y ∪ attach3 u T3 ∪ K).card
        ≤ (X ∪ Y ∪ attach3 u T3).card + K.card :=
      Finset.card_union_le (X ∪ Y ∪ attach3 u T3) K
    have h2 : (X ∪ Y ∪ attach3 u T3).card
        ≤ (X ∪ Y).card + (attach3 u T3).card :=
      Finset.card_union_le (X ∪ Y) (attach3 u T3)
    have h3 : (attach3 u T3).card = 3 := attach3_card hT3c huT3
    omega
  have hXYub : (X ∪ Y).card ≤ 5 * t + 1 := by
    have h := Finset.card_union_le X Y
    omega
  have hcomp : 1 ≤ (boardEdges n \ (X ∪ Y ∪ attach3 u T3 ∪ K)).card := by
    have hsd : (boardEdges n \ (X ∪ Y ∪ attach3 u T3 ∪ K)).card
        = (boardEdges n).card
          - ((X ∪ Y ∪ attach3 u T3 ∪ K) ∩ boardEdges n).card :=
      Finset.card_sdiff
    have hint : ((X ∪ Y ∪ attach3 u T3 ∪ K) ∩ boardEdges n).card
        ≤ (X ∪ Y ∪ attach3 u T3 ∪ K).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hchain : (X ∪ Y).card + 3 + 3 * (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card + 1
        ≤ n * (n - 1) / 2 := by omega
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcomp
  obtain ⟨heB, heNF⟩ := Finset.mem_sdiff.mp he
  have heXUY : e ∉ X ∪ Y := by
    intro hmem
    exact heNF (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
  have henot3 : e ∉ attach3 u T3 := by
    intro hmem
    exact heNF (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  have hesafe : ∀ x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩, x ≠ u →
      ∀ v ∈ T3, s(x, v) ≠ e := by
    intro x hx hxu v hv heq
    refine heNF (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hxu, hx⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨v, hv, heq⟩
  exact ⟨e, Finset.mem_sdiff.mpr ⟨heB, heXUY⟩, henot3, hesafe⟩

/-- The phase-close core: the sub-state-independent content of the close turn.  The old
triangle `T3` merges into the clique (`C ∪ T3`), the pool becomes the survivor set `W'`
(`A.filter` on internal-`A` degree growth at most `299`), the budget grows to
`d + 302 = 302 * (P + 1) + 1`, and the closed-form pool bound carries over to `P + 1`
via `pool_runnable` and `pool_step_closed`.  `closeT` and `closeD` finish the `att` and
`done` branches by supplying the successor sub-state. -/
theorem closeCore {X Y : Finset (Sym2 (Fin n))} {P : ℕ} {W : Finset (Fin n)} {d t : ℕ}
    {C T3 S4 A W' : Finset (Fin n)}
    (hn : 2 ^ 96 ≤ n)
    (hst : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hEl0 : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card = 0)
    (hW' : W' = A.filter fun u => vDeg A (X ∪ Y) u ≤ d + 299) :
    d + 302 = 302 * (P + 1) + 1 ∧
    (C ∪ T3).card = 3 * (P + 1) ∧
    (∀ a ∈ C ∪ T3, ∀ b ∈ C ∪ T3, a ≠ b → s(a, b) ∈ Y) ∧
    (∀ u ∈ W', ∀ c ∈ C ∪ T3, s(u, c) ∈ Y) ∧
    Disjoint (C ∪ T3) W' ∧
    100 ^ (P + 1) * W'.card + (900 * (P + 1) + 16) * 100 ^ (P + 1) ≥ 49 ^ (P + 1) * n := by
  obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hatt⟩ := hst
  obtain ⟨hP0, ht, hT3c, hT3S4, hS4W, hS4c, hAS4, hT3pair, hAT3⟩ := hatt
  obtain ⟨hXY, hcard, hcore⟩ := hok
  obtain ⟨hYc, hXc, -⟩ := hcard
  obtain ⟨X0, Y0, hX0s, hY0s, hdeg, hfresh, hTfresh, hYc0, hXc1, -, hSup1, -⟩ := hcore
  -- defeq restatements: omega does not reduce `GState` projections
  have hd2 : d = 302 * P + 1 := hd
  have hP02 : P < P0 (Nat.log2 n) := hP0
  have hnum2 : 100 ^ P * W.card + (900 * P + 16) * 100 ^ P ≥ 49 ^ P * n := hnum
  have hC2 : C.card = 3 * P := hC
  have hSup2 : W.card ≤ 3 * d + 4 + 2 * A.card
      + (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card + 1 := hSup1
  have hT3W : T3 ⊆ W := hT3S4.trans hS4W
  have hAW : A ⊆ W := fun u hu => (Finset.mem_sdiff.mp (hAS4 hu)).1
  have hW'A : W' ⊆ A := by rw [hW']; exact Finset.filter_subset _ _
  have hW'W : W' ⊆ W := fun u hu => (Finset.mem_sdiff.mp (hAS4 (hW'A hu))).1
  have hsurv' : 74 * A.card ≤ 75 * W'.card + 1 := by
    rw [hW']
    exact survivor_count hXY hX0s hY0s hAW hT3c hT3S4 hAS4 hAT3 hT3pair hdeg hfresh
      hTfresh hYc0 hXc1
  have hP0' : P ≤ P0 (Nat.log2 n) := by omega
  have hrun : 1208 * P + 8 ≤ W.card := pool_runnable hn hP0' hnum2
  have hstep : 49 * W.card ≤ 100 * W'.card + (443 * P + 8) * 100 := by omega
  have hcf' := pool_step_closed hnum2 hstep
  refine ⟨by omega, ?_, ?_, ?_, ?_, hcf'⟩
  · have hdCT3 : Disjoint C T3 := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Finset.disjoint_left.mp hDisj hx1 (hT3W hx2)
    rw [Finset.card_union_of_disjoint hdCT3]
    omega
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hCpair a ha b hb hab
      · rw [sym2_mk_swap]
        exact hCW b (hT3W hb) a ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hCW a (hT3W ha) b hb
      · exact hT3pair a ha b hb hab
  · intro u hu c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hCW u (hW'W hu) c hc
    · exact hAT3 u (hW'A hu) c hc
  · refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_union.mp hx1 with hx1 | hx1
    · exact Finset.disjoint_left.mp hDisj hx1 (hW'W hx2)
    · exact (Finset.mem_sdiff.mp (hAS4 (hW'A hx2))).2 (hT3S4 hx1)

set_option maxRecDepth 4000 in
/-- Phase close, attach branch: when the attach set has exhausted the eligible
candidates, Bob closes the phase and immediately opens the next one.  He claims the
three edges of a fresh triangle `T3'` inside a clean 4-set `S4'` of the survivor pool
`W'`, plus one spare edge, all outside the claimed board; the old triangle `T3` joins
the clique, the pool becomes `W'`, and the snapshot is the position before the close
turn's edges. -/
theorem closeT {X Y : Finset (Sym2 (Fin n))} {P : ℕ} {W : Finset (Fin n)} {d t : ℕ}
    {C T3 S4 A : Finset (Fin n)} {W' T3' S4' : Finset (Fin n)} {S : Finset (Sym2 (Fin n))}
    (hn : 2 ^ 96 ≤ n)
    (hst : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hEl0 : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card = 0)
    (hPlt : P + 1 < P0 (Nat.log2 n))
    (hW' : W' = A.filter fun u => vDeg A (X ∪ Y) u ≤ d + 299)
    (hSfree : S ⊆ boardEdges n \ (X ∪ Y))
    (hScard : S.card = 4)
    (htri' : ∀ a ∈ T3', ∀ b ∈ T3', a ≠ b → s(a, b) ∈ S)
    (hT3'c : T3'.card = 3) (hT3'S4' : T3' ⊆ S4') (hS4'c : S4'.card = 4)
    (hS4'W' : S4' ⊆ W') :
    Pool n true X (Y ∪ S) := by
  obtain ⟨hXY, hcard, -⟩ := id hok
  obtain ⟨hYc, hXc, -⟩ := hcard
  obtain ⟨-, -, -, -, -, -, hatt⟩ := id hst
  obtain ⟨-, ht, -, -, -, -, -, -, -⟩ := hatt
  -- defeq restatements: omega does not reduce `GState` projections
  have hYc2 : Y.card ≤ 4 * t := hYc
  have hXc2 : X.card ≤ t + 1 := hXc
  have ht2 : t ≤ (P + 1) * (n + 2) + A.card + 1 := ht
  have hE0 : ((∅ : Finset (Fin n))).card = 0 := rfl
  have hW'A : W' ⊆ A := by rw [hW']; exact Finset.filter_subset _ _
  have hW'surv : ∀ v ∈ W', vDeg A (X ∪ Y) v ≤ d + 299 := by
    intro v hv
    rw [hW'] at hv
    exact (Finset.mem_filter.mp hv).2
  have hdegW' : ∀ v ∈ W', vDeg W' (X ∪ Y) v ≤ d + 299 := fun v hv =>
    le_trans (vDeg_vertex_mono hW'A v) (hW'surv v hv)
  have htriS : triEdges T3' ⊆ S := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
    exact htri' p.1 ha p.2 hb hne
  have htriFresh : ∀ a ∈ T3', ∀ b ∈ T3', a ≠ b → s(a, b) ∉ X ∪ Y := fun a ha b hb hab =>
    fun hc => (Finset.mem_sdiff.mp (hSfree (htri' a ha b hb hab))).2 hc
  have hSD1 : (S \ triEdges T3').card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_eq_card htriS
    have h3 := triEdges_card_ge hT3'c
    rw [hScard] at h
    omega
  have hnotri : ∀ x ∈ W' \ S4', ∀ v ∈ T3', s(x, v) ∉ triEdges T3' := by
    intro x hx v _ hc
    obtain ⟨hxW, hxS4⟩ := Finset.mem_sdiff.mp hx
    have hxT3 : x ∉ T3' := fun hmem => hxS4 (hT3'S4' hmem)
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hc
    obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
    rcases (Sym2.mk_eq_mk_iff (p := (p.1, p.2)) (q := (x, v))).mp he with h | h
    · have hx1 : p.1 = x := congrArg Prod.fst h
      rw [hx1] at ha
      exact hxT3 ha
    · have hx2 : p.2 = x := congrArg Prod.snd h
      rw [hx2] at hb
      exact hxT3 hb
  have hAn : A.card ≤ n := by
    have h1 : A.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ A)
    have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  have hchain : W'.card ≤ 3 * d + 902
      + ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)).card := by
    have hws := Finset.card_sdiff_add_card_eq_card hS4'W'
    have hxy := kill_sum (W := W') (S4 := S4') (T3 := T3') (E := X ∪ Y) hT3'S4'
    have hxy2 : ∑ v ∈ T3', vDeg W' (X ∪ Y) v ≤ 3 * (d + 299) := by
      have h3 : ∑ v ∈ T3', vDeg W' (X ∪ Y) v ≤ ∑ _v ∈ T3', (d + 299) :=
        Finset.sum_le_sum fun v hv => hdegW' v (hS4'W' (hT3'S4' hv))
      rw [Finset.sum_const, smul_eq_mul, hT3'c] at h3
      exact h3
    have hxyb : ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ X ∪ Y).card
        ≤ 3 * (d + 299) := le_trans hxy hxy2
    have hsp : ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3').card
        ≤ 1 := by
      have hsub : ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3') ⊆
          (S \ triEdges T3').biUnion
            fun e => (W' \ S4').filter fun x => ∃ v ∈ T3', s(x, v) = e := by
        intro x hx
        obtain ⟨hxSD, hxex⟩ := Finset.mem_filter.mp hx
        obtain ⟨v, hvT3, hvSD⟩ := hxex
        exact Finset.mem_biUnion.mpr ⟨s(x, v), hvSD, Finset.mem_filter.mpr ⟨hxSD, ⟨v, hvT3, rfl⟩⟩⟩
      calc ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3').card
          ≤ ((S \ triEdges T3').biUnion
              fun e => (W' \ S4').filter fun x => ∃ v ∈ T3', s(x, v) = e).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ e ∈ S \ triEdges T3',
              ((W' \ S4').filter fun x => ∃ v ∈ T3', s(x, v) = e).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S \ triEdges T3', 1 := Finset.sum_le_sum fun e _ => kill_le_one hT3'S4'
        _ = (S \ triEdges T3').card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
        _ ≤ 1 := hSD1
    have hpart : (W' \ S4').card
        ≤ ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)).card
          + ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ X ∪ Y).card
          + ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3').card := by
      have hsub : (W' \ S4' : Finset (Fin n)) ⊆
          ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)) ∪
              (((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ X ∪ Y) ∪
                ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3')) := by
        intro x hx
        by_cases hx' : ∃ v ∈ T3', s(x, v) ∈ X ∪ (Y ∪ S)
        · obtain ⟨v, hvT3, hvm⟩ := hx'
          rcases Finset.mem_union.mp hvm with hvm | hvm
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hx, ⟨v, hvT3, Finset.mem_union_left _ hvm⟩⟩))
          · rcases Finset.mem_union.mp hvm with hvm | hvm
            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hx, ⟨v, hvT3, Finset.mem_union_right _ hvm⟩⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hx, ⟨v, hvT3,
                  Finset.mem_sdiff.mpr ⟨hvm, hnotri x hx v hvT3⟩⟩⟩))
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx, fun v hv hc => hx' ⟨v, hv, hc⟩⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S))
        (((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ X ∪ Y) ∪
          ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3'))
      have h3 := Finset.card_union_le
        ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ X ∪ Y)
        ((W' \ S4').filter fun u => ∃ v ∈ T3', s(u, v) ∈ S \ triEdges T3')
      omega
    omega
  have hSup1 : W'.card ≤ 3 * (d + 302) + 4 + 2 * (∅ : Finset (Fin n)).card
      + ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)).card + 1 := by
    have h := hchain
    omega
  have hSup2 : W'.card ≤ 3 * (d + 302) + 4 + 2 * (∅ : Finset (Fin n)).card
      + ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)).card := by
    have h := hchain
    omega
  obtain ⟨hd', hC', hpair', hcomp', hdisj', hcf'⟩ := closeCore hn hst hok hEl0 hW'
  have ht' : t + 1 ≤ (P + 2) * (n + 2) + (∅ : Finset (Fin n)).card + 1 := by
    have hring : (P + 2) * (n + 2) = (P + 1) * (n + 2) + (n + 2) := by ring
    rw [hring]
    omega
  have hdisjXY : X ∩ (Y ∪ S) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heX, heYS⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp heYS with heY | heS
    · have h1 : e ∈ X ∩ Y := Finset.mem_inter.mpr ⟨heX, heY⟩
      rw [hXY] at h1
      exact Finset.notMem_empty e h1
    · exact (Finset.mem_sdiff.mp (hSfree heS)).2 (Finset.mem_union_left Y heX)
  have hYc' : (Y ∪ S).card ≤ 4 * (t + 1) := by
    have hY1 := Finset.card_union_le Y S
    omega
  have hXc' : X.card ≤ t + 1 + 1 := by omega
  have hcore' : ∃ X0 Y0 : Finset (Sym2 (Fin n)), X0 ⊆ X ∧ Y0 ⊆ Y ∪ S ∧
      (∀ w ∈ W', vDeg W' (X0 ∪ Y0) w ≤ d + 302) ∧
      (∀ u ∈ (∅ : Finset (Fin n)), ∀ v ∈ T3', s(u, v) ∉ X0 ∪ Y0) ∧
      (∀ a ∈ T3', ∀ b ∈ T3', a ≠ b → s(a, b) ∉ X0 ∪ Y0) ∧
      (Y ∪ S).card ≤ Y0.card + 4 * (∅ : Finset (Fin n)).card + 4 ∧
      X.card ≤ X0.card + (∅ : Finset (Fin n)).card + 1 ∧
      (true = true → X.card ≤ X0.card + (∅ : Finset (Fin n)).card) ∧
      W'.card ≤ 3 * (d + 302) + 4 + 2 * (∅ : Finset (Fin n)).card
        + ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)).card + 1 ∧
      (true = true → W'.card ≤ 3 * (d + 302) + 4 + 2 * (∅ : Finset (Fin n)).card
        + ((W' \ S4').filter fun u => ∀ v ∈ T3', s(u, v) ∉ X ∪ (Y ∪ S)).card) :=
    ⟨X, Y, fun _ hz => hz, Finset.subset_union_left,
      fun w hw => le_trans (hdegW' w hw) (by show d + 299 ≤ d + 302; omega),
      fun u hu => absurd hu (Finset.notMem_empty u), htriFresh,
      by have hY1 := Finset.card_union_le Y S; omega, by omega, fun _ => by omega, hSup1,
      fun _ => hSup2⟩
  refine ⟨⟨P + 1, W', d + 302, t + 1, C ∪ T3, SubSt.att T3' S4' ∅⟩,
    ⟨hd', hC', fun a ha b hb hab => Finset.mem_union_left _ (hpair' a ha b hb hab),
      fun u hu c hc => Finset.mem_union_left _ (hcomp' u hu c hc), hdisj', hcf', hPlt, ht',
      hT3'c, hT3'S4', hS4'W', hS4'c, Finset.empty_subset _,
      fun a ha b hb hab => Finset.mem_union_right _ (htri' a ha b hb hab),
      fun u hu => absurd hu (Finset.notMem_empty u)⟩, hdisjXY,
    ⟨hYc', hXc', fun _ => hXc2⟩, hcore'⟩

/-- Phase close, final branch: when the close turn reaches phase `P0` the machine stops
in the `done` state; the standing invariant carries over verbatim. -/
theorem closeD {X Y : Finset (Sym2 (Fin n))} {P : ℕ} {W : Finset (Fin n)} {d t : ℕ}
    {C T3 S4 A : Finset (Fin n)} {W' : Finset (Fin n)} {S : Finset (Sym2 (Fin n))}
    (hn : 2 ^ 96 ≤ n)
    (hst : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hEl0 : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card = 0)
    (hPeq : P + 1 = P0 (Nat.log2 n))
    (hW' : W' = A.filter fun u => vDeg A (X ∪ Y) u ≤ d + 299)
    (hSfree : S ⊆ boardEdges n \ (X ∪ Y)) :
    Pool n true X (Y ∪ S) := by
  obtain ⟨hXY, -, -⟩ := id hok
  obtain ⟨hd', hC', hpair', hcomp', hdisj', hcf'⟩ := closeCore hn hst hok hEl0 hW'
  refine ⟨⟨P + 1, W', d + 302, t + 1, C ∪ T3, SubSt.done⟩,
    ⟨hd', hC', fun a ha b hb hab => Finset.mem_union_left _ (hpair' a ha b hb hab),
      fun u hu c hc => Finset.mem_union_left _ (hcomp' u hu c hc), hdisj', hcf',
      by show P0 (Nat.log2 n) ≤ P + 1; omega⟩, ?_, trivial, trivial⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨heX, heYS⟩ := Finset.mem_inter.mp he
  rcases Finset.mem_union.mp heYS with heY | heS
  · have h1 : e ∈ X ∩ Y := Finset.mem_inter.mpr ⟨heX, heY⟩
    rw [hXY] at h1
    exact Finset.notMem_empty e h1
  · exact (Finset.mem_sdiff.mp (hSfree heS)).2 (Finset.mem_union_left Y heX)

set_option maxRecDepth 4000 in
/-- Phase open, first turn: from any `r1` state (the turn counter is zero, so at most
one edge is claimed) Bob claims the three edges of a triangle `T3` inside a clean 4-set
`S4` of the pool plus one spare edge, all outside the claimed board.  The machine enters
the attach branch of phase `P` with the snapshot at the current position: at most one
claimed edge bounds every pool degree by the budget, and the candidates killed by the
claimed edges number at most two. -/
theorem r1att {X Y : Finset (Sym2 (Fin n))} {S : Finset (Sym2 (Fin n))}
    {P : ℕ} {W C : Finset (Fin n)} {d : ℕ} {T3 S4 : Finset (Fin n)}
    (hst : StateOK n Y ⟨P, W, d, 0, C, SubSt.r1⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, 0, C, SubSt.r1⟩)
    (hSfree : S ⊆ boardEdges n \ (X ∪ Y))
    (hScard : S.card = 4)
    (hT3c : T3.card = 3) (hT3S4 : T3 ⊆ S4) (hS4c : S4.card = 4) (hS4W : S4 ⊆ W)
    (htri : ∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → s(a, b) ∈ S)
    (hclean : ∀ a ∈ S4, ∀ b ∈ S4, a ≠ b → s(a, b) ∉ X ∪ Y) :
    Pool n true X (Y ∪ S) := by
  obtain ⟨hXY, hcard, -⟩ := hok
  obtain ⟨hYc0, hXc0, -⟩ := hcard
  have hYc0' : Y.card ≤ 4 * 0 := hYc0
  have hXc0' : X.card ≤ 0 + 1 := hXc0
  have hY0 : Y.card = 0 := by omega
  obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hr1⟩ := hst
  obtain ⟨hP0, -⟩ := hr1
  have hd' : d = 302 * P + 1 := hd
  have hXYle : (X ∪ Y).card ≤ X.card + Y.card := Finset.card_union_le X Y
  have hdegcur : ∀ w ∈ W, vDeg W (X ∪ Y) w ≤ d := by
    intro w _
    have h1 := vDeg_le_card (W := W) (E := X ∪ Y) (v := w)
    omega
  have htriS : triEdges T3 ⊆ S := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
    exact htri p.1 ha p.2 hb hne
  have hSD1 : (S \ triEdges T3).card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_eq_card htriS
    have h3 := triEdges_card_ge hT3c
    rw [hScard] at h
    omega
  have hnotri : ∀ x ∈ W \ S4, ∀ v ∈ T3, s(x, v) ∉ triEdges T3 := by
    intro x hx v _ hc
    obtain ⟨hxW, hxS4⟩ := Finset.mem_sdiff.mp hx
    have hxT3 : x ∉ T3 := fun hmem => hxS4 (hT3S4 hmem)
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hc
    obtain ⟨hpP, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpP
    rcases (Sym2.mk_eq_mk_iff (p := (p.1, p.2)) (q := (x, v))).mp he with h | h
    · have hx1 : p.1 = x := congrArg Prod.fst h
      rw [hx1] at ha
      exact hxT3 ha
    · have hx2 : p.2 = x := congrArg Prod.snd h
      rw [hx2] at hb
      exact hxT3 hb
  have hkXY : ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ X ∪ Y).card ≤ 1 := by
    rcases Nat.eq_zero_or_pos (X ∪ Y).card with hEc | hEc
    · have hE' : X ∪ Y = ∅ := Finset.card_eq_zero.mp hEc
      have h2 : ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ X ∪ Y) = ∅ := by
        rw [hE']
        refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
        obtain ⟨-, v, -, hvE⟩ := Finset.mem_filter.mp hu
        exact Finset.notMem_empty _ hvE
      rw [h2]
      simp
    · have h1 : (X ∪ Y).card = 1 := by omega
      obtain ⟨e, hEsing⟩ := Finset.card_eq_one.mp h1
      rw [hEsing]
      simpa using kill_le_one (W := W) (S4 := S4) (T3 := T3) hT3S4 (e := e)
  have hkSP : ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3).card ≤ 1 := by
    have hsub : ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3) ⊆
        (S \ triEdges T3).biUnion
          fun e => (W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e := by
      intro x hx
      obtain ⟨hxSD, hxex⟩ := Finset.mem_filter.mp hx
      obtain ⟨v, hvT3, hvSD⟩ := hxex
      exact Finset.mem_biUnion.mpr ⟨s(x, v), hvSD, Finset.mem_filter.mpr ⟨hxSD, ⟨v, hvT3, rfl⟩⟩⟩
    calc ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3).card
        ≤ ((S \ triEdges T3).biUnion
            fun e => (W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ S \ triEdges T3,
            ((W \ S4).filter fun x => ∃ v ∈ T3, s(x, v) = e).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ S \ triEdges T3, 1 := Finset.sum_le_sum fun e _ => kill_le_one hT3S4
      _ = (S \ triEdges T3).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
      _ ≤ 1 := hSD1
  have hpart : (W \ S4).card
      ≤ ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ X ∪ (Y ∪ S)).card
        + ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ X ∪ Y).card
        + ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3).card := by
    have hsub : (W \ S4 : Finset (Fin n)) ⊆
        ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ X ∪ (Y ∪ S)) ∪
            (((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ X ∪ Y) ∪
              ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3)) := by
      intro x hx
      by_cases hx' : ∃ v ∈ T3, s(x, v) ∈ X ∪ (Y ∪ S)
      · obtain ⟨v, hvT3, hvm⟩ := hx'
        rcases Finset.mem_union.mp hvm with hvm | hvm
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx, ⟨v, hvT3, Finset.mem_union_left _ hvm⟩⟩))
        · rcases Finset.mem_union.mp hvm with hvm | hvm
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hx, ⟨v, hvT3, Finset.mem_union_right _ hvm⟩⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hx, ⟨v, hvT3,
                Finset.mem_sdiff.mpr ⟨hvm, hnotri x hx v hvT3⟩⟩⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hx, fun v hv hc => hx' ⟨v, hv, hc⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ X ∪ (Y ∪ S))
      (((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ X ∪ Y) ∪
        ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3))
    have h3 := Finset.card_union_le
      ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ X ∪ Y)
      ((W \ S4).filter fun u => ∃ v ∈ T3, s(u, v) ∈ S \ triEdges T3)
    omega
  have hws := Finset.card_sdiff_add_card_eq_card hS4W
  have hY1 : (Y ∪ S).card ≤ Y.card + S.card := Finset.card_union_le Y S
  have hsupA : W.card ≤ 3 * d + 4 + 2 * 0
      + ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ X ∪ (Y ∪ S)).card + 1 := by
    omega
  have hsupB : W.card ≤ 3 * d + 4 + 2 * 0
      + ((W \ S4).filter fun u => ∀ v ∈ T3, s(u, v) ∉ X ∪ (Y ∪ S)).card := by
    omega
  have hcard1 : (Y ∪ S).card ≤ 4 * 1 := by omega
  have hcard2 : X.card ≤ 1 + 1 := by omega
  have hdisjXY : X ∩ (Y ∪ S) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heX, heYS⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp heYS with heY | heS
    · have h1 : e ∈ X ∩ Y := Finset.mem_inter.mpr ⟨heX, heY⟩
      rw [hXY] at h1
      exact Finset.notMem_empty e h1
    · exact (Finset.mem_sdiff.mp (hSfree heS)).2 (Finset.mem_union_left Y heX)
  have hYc0'' : (Y ∪ S).card ≤ Y.card + 4 * ((∅ : Finset (Fin n)).card) + 4 := by
    have hE0 : ((∅ : Finset (Fin n))).card = 0 := rfl
    omega
  have hXc1'' : X.card ≤ X.card + ((∅ : Finset (Fin n)).card) + 1 := by
    have hE0 : ((∅ : Finset (Fin n))).card = 0 := rfl
    omega
  have hXc2'' : true = true → X.card ≤ X.card + ((∅ : Finset (Fin n)).card) := by
    intro _
    have hE0 : ((∅ : Finset (Fin n))).card = 0 := rfl
    omega
  refine ⟨⟨P, W, d, 1, C, SubSt.att T3 S4 ∅⟩,
    ⟨hd, hC, fun a ha b hb hab => Finset.mem_union_left _ (hCpair a ha b hb hab),
      fun u hu c hc => Finset.mem_union_left _ (hCW u hu c hc), hDisj, hnum,
      ⟨hP0, by
        have hring : (P + 1) * (n + 2) = P * (n + 2) + (n + 2) := by ring
        show (1 : ℕ) ≤ (P + 1) * (n + 2) + (∅ : Finset (Fin n)).card + 1
        omega,
        hT3c, hT3S4, hS4W, hS4c, Finset.empty_subset _,
        fun a ha b hb hab => Finset.mem_union_right _ (htri a ha b hb hab),
        fun u hu => absurd hu (Finset.notMem_empty u)⟩⟩,
    hdisjXY, ⟨hcard1, hcard2, fun _ => hXc0'⟩,
    ⟨X, Y, fun _ hz => hz, Finset.subset_union_left, hdegcur,
      fun u hu => absurd hu (Finset.notMem_empty u),
      fun a ha b hb hab => hclean a (hT3S4 ha) b (hT3S4 hb) hab,
      hYc0'', hXc1'', hXc2'', hsupA, fun _ => hsupB⟩⟩

/-- One attach turn: claiming the three edges from a pool candidate `u` outside the
triangle to the triangle vertices, plus one further free edge, advances the state
machine from Bob-to-move to Alice-to-move.  The freeness of the attach edges is not
assumed separately: it follows from `hSfree` and `hAtt`.  `hSafe` says the fourth edge
kills no candidate other than `u`, which keeps the supply invariant intact. -/
theorem attachT {X Y : Finset (Sym2 (Fin n))} {S : Finset (Sym2 (Fin n))}
    {P : ℕ} {W : Finset (Fin n)} {d t : ℕ} {C : Finset (Fin n)}
    {T3 S4 A : Finset (Fin n)} {u : Fin n}
    (hst : StateOK n Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (hok : PoolOK n false X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩)
    (huW : u ∈ W \ S4)
    (hSfree : S ⊆ boardEdges n \ (X ∪ Y))
    (hScard : S.card = 4)
    (hAtt : attach3 u T3 ⊆ S)
    (hSafe : ∀ x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩, x ≠ u →
      ∀ v ∈ T3, s(x, v) ∉ S) :
    Pool n true X (Y ∪ S) := by
  obtain ⟨hXY, hcard, hcore⟩ := hok
  obtain ⟨hYc, hXc, -⟩ := hcard
  obtain ⟨X0, Y0, hX0s, hY0s, hdeg, hfresh, hTfresh, hYc0, hXc1, -, hSup1, -⟩ := hcore
  obtain ⟨hd, hC, hCpair, hCW, hDisj, hnum, hatt⟩ := hst
  obtain ⟨hP0, ht, hT3c, hT3S4, hS4W, hS4c, hAS4, hT3pair, hAT3⟩ := hatt
  have ht' : t ≤ (P + 1) * (n + 2) + A.card + 1 := ht
  have hYc' : Y.card ≤ 4 * t := hYc
  have hXc' : X.card ≤ t + 1 := hXc
  have hT3ne : T3.Nonempty := Finset.card_pos.mp (by omega)
  have huA : u ∉ A := by
    obtain ⟨v, hv⟩ := hT3ne
    intro hmem
    exact (Finset.mem_sdiff.mp (hSfree (hAtt (Finset.mem_image.mpr ⟨v, hv, rfl⟩)))).2
      (Finset.mem_union_right X (hAT3 u hmem v hv))
  have hAu : (A ∪ {u}).card = A.card + 1 := by
    rw [Finset.union_singleton]
    exact Finset.card_insert_of_notMem huA
  have hY1 : (Y ∪ S).card ≤ Y.card + S.card := Finset.card_union_le Y S
  have hSc4 : S.card = 4 := hScard
  have hSup1' : W.card ≤ 3 * d + 4 + 2 * A.card
      + (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card + 1 := hSup1
  have hEl : (elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩).card
      ≤ (elig X (Y ∪ S) ⟨P, W, d, t + 1, C, SubSt.att T3 S4 (A ∪ {u})⟩).card + 1 := by
    simp only [elig]
    have h1c : ({u} : Finset (Fin n)).card = 1 := Finset.card_singleton u
    refine le_trans (candKill_card (B := X ∪ Y) (B' := X ∪ (Y ∪ S)) (F := S)
      (K := {u}) (Finset.union_assoc X Y S) ?_) (by omega)
    intro x hx hxclr hxkill
    obtain ⟨v, hvT3, hvS⟩ := hxkill
    have hxel : x ∈ elig X Y ⟨P, W, d, t, C, SubSt.att T3 S4 A⟩ :=
      Finset.mem_filter.mpr ⟨hx, hxclr⟩
    rcases Finset.mem_union.mp hvS with hvS | hvS
    · exact absurd (Finset.mem_union_left _ hvS) (hxclr v hvT3)
    · rcases Finset.mem_union.mp hvS with hvS | hvS
      · exact absurd (Finset.mem_union_right _ hvS) (hxclr v hvT3)
      · by_contra hxu
        exact hSafe x hxel (fun hc => hxu (Finset.mem_singleton.mpr hc)) v hvT3 hvS
  refine ⟨⟨P, W, d, t + 1, C, SubSt.att T3 S4 (A ∪ {u})⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨hd, hC, fun a ha b hb hab => Finset.mem_union_left _ (hCpair a ha b hb hab),
      fun z hz c hc => Finset.mem_union_left _ (hCW z hz c hc), hDisj, hnum,
      ⟨hP0, by show t + 1 ≤ (P + 1) * (n + 2) + (A ∪ {u}).card + 1; omega,
        hT3c, hT3S4, hS4W, hS4c, ?_, ?_, ?_⟩⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha' | ha'
      · exact hAS4 ha'
      · rw [show a = u from Finset.mem_singleton.mp ha']
        exact huW
    · intro a ha b hb hab
      exact Finset.mem_union_left _ (hT3pair a ha b hb hab)
    · intro a ha v hv
      rcases Finset.mem_union.mp ha with ha' | ha'
      · exact Finset.mem_union_left _ (hAT3 a ha' v hv)
      · rw [show a = u from Finset.mem_singleton.mp ha']
        exact Finset.mem_union_right _ (hAtt (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heX, heYS⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp heYS with heY | heS
    · have h1 : e ∈ X ∩ Y := Finset.mem_inter.mpr ⟨heX, heY⟩
      rw [hXY] at h1
      exact Finset.notMem_empty e h1
    · exact (Finset.mem_sdiff.mp (hSfree heS)).2 (Finset.mem_union_left Y heX)
  · refine ⟨?_, ?_, fun _ => hXc'⟩
    · show (Y ∪ S).card ≤ 4 * (t + 1)
      omega
    · show X.card ≤ t + 1 + 1
      omega
  · refine ⟨X0, Y0, hX0s, hY0s.trans (Finset.subset_union_left : Y ⊆ Y ∪ S), hdeg, ?_,
      hTfresh, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_⟩
    · intro a ha v hv
      rcases Finset.mem_union.mp ha with ha' | ha'
      · exact hfresh a ha' v hv
      · rw [show a = u from Finset.mem_singleton.mp ha']
        intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact (Finset.mem_sdiff.mp
            (hSfree (hAtt (Finset.mem_image.mpr ⟨v, hv, rfl⟩)))).2
            (Finset.mem_union_left Y (hX0s hc))
        · exact (Finset.mem_sdiff.mp
            (hSfree (hAtt (Finset.mem_image.mpr ⟨v, hv, rfl⟩)))).2
            (Finset.mem_union_right X (hY0s hc))
    · show (Y ∪ S).card ≤ Y0.card + 4 * (A ∪ {u}).card + 4
      omega
    · show X.card ≤ X0.card + (A ∪ {u}).card + 1
      omega
    · show X.card ≤ X0.card + (A ∪ {u}).card
      omega
    · show W.card ≤ 3 * d + 4 + 2 * (A ∪ {u}).card
        + (elig X (Y ∪ S) ⟨P, W, d, t + 1, C, SubSt.att T3 S4 (A ∪ {u})⟩).card + 1
      omega
    · show W.card ≤ 3 * d + 4 + 2 * (A ∪ {u}).card
        + (elig X (Y ∪ S) ⟨P, W, d, t + 1, C, SubSt.att T3 S4 (A ∪ {u})⟩).card
      omega
