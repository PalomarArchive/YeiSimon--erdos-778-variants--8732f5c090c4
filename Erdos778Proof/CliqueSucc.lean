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
# A complete proof of `erdos_778.variants.clique_succ`

If Alice wins the unbiased clique game on `K_n` for some `n ≥ 2`, then Bob wins it on
`K_{n+1}` and on `K_{n+2}` [MaSp24, Propositions 5 and 6].  Bob steals Alice's winning
strategy: he plays it as the first player on the vertices other than one (resp. two)
special vertices containing Alice's first move, pairing the edges at the two special
vertices in the `K_{n+2}` case.
-/

@[expose] public section

namespace Erdos778Proof

open Erdos778

/- Clique-number basics -/

/-- `graphOf` is monotone in its edge set. -/
theorem omega_mono {n : ℕ} {s t : Finset (Sym2 (Fin n))} (h : s ⊆ t) :
    (graphOf s).cliqueNum ≤ (graphOf t).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf s).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  rw [← hCcard]
  exact (SimpleGraph.IsClique.mono (SimpleGraph.fromEdgeSet_mono h) hCs).card_le_cliqueNum

/-- Alice's winning condition: her clique number is strictly larger than Bob's. -/
def winA (n : ℕ) (red blue : Finset (Sym2 (Fin n))) : Prop :=
  (graphOf blue).cliqueNum < (graphOf red).cliqueNum

theorem winA_mono₁ {n : ℕ} {r r' b : Finset (Sym2 (Fin n))} (h : winA n r b) (hsub : r ⊆ r') :
    winA n r' b :=
  lt_of_lt_of_le h (omega_mono hsub)

theorem winA_mono₂ {n : ℕ} {r b b' : Finset (Sym2 (Fin n))} (h : winA n r b) (hsub : b' ⊆ b) :
    winA n r b' :=
  lt_of_le_of_lt (omega_mono hsub) h

/- ## Extracting real clique numbers from the virtual board -/

section Sub1Extract

variable {n : ℕ} (v : Fin (n+1))

/-- The virtual first-player position `b` lifts into the real position `B`:
the real clique number is at least the virtual one. -/
theorem omega_b_bound {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+1)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) :
    (graphOf b).cliqueNum ≤ (graphOf B).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf b).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  have hcard : (C.image (emb1 v)).card = C.card :=
    Finset.card_image_of_injective C (emb1_inj v)
  have hclique : (graphOf B).IsClique (C.image (emb1 v)) := by
    rw [SimpleGraph.isClique_iff]
    intro u hu u' hu' huu
    simp only [Finset.mem_coe, Finset.mem_image] at hu hu'
    obtain ⟨z, hz, rfl⟩ := hu
    obtain ⟨z', hz', rfl⟩ := hu'
    have hzz : z ≠ z' := fun h0 => huu (by rw [h0])
    have hadj : (graphOf b).Adj z z' := hCs hz hz' hzz
    have hand : s(z, z') ∈ (↑b : Set (Sym2 (Fin n))) ∧ z ≠ z' := hadj
    have hmem : s(z, z') ∈ b := Finset.mem_coe.mp hand.1
    have hB : up1 v (s(z, z')) ∈ B :=
      (hb (s(z, z')) (mem_boardEdges_iff.mpr ⟨z, z', hzz, rfl⟩)).mp hmem
    simp only [up1, Sym2.map_mk] at hB
    have hfin' : s(emb1 v z, emb1 v z') ∈ (↑B : Set (Sym2 (Fin (n+1)))) ∧
        emb1 v z ≠ emb1 v z' := ⟨Finset.mem_coe.mpr hB, huu⟩
    have hfin : (graphOf B).Adj (emb1 v z) (emb1 v z') := hfin'
    exact hfin
  rw [← hCcard, ← hcard]
  exact hclique.card_le_cliqueNum

/-- The virtual second-player position mirrors the real position `A`: the real
clique number is at most the virtual one plus one. -/
theorem omega_A_bound (hn : 0 < n) {a : Finset (Sym2 (Fin n))}
    {A : Finset (Sym2 (Fin (n+1)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A) :
    (graphOf A).cliqueNum ≤ (graphOf a).cliqueNum + 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hC⟩ := (graphOf A).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  obtain ⟨g, hg'⟩ : ∃ g : Fin (n+1) → Fin n, ∀ w : Fin (n+1), w ≠ v → emb1 v (g w) = w := by
    refine ⟨Function.invFun (emb1 v), fun w hw => ?_⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin n, emb1 v z = w := Fin.exists_succAbove_eq_iff.mpr hw
    have h1 : Function.invFun (emb1 v) (emb1 v z) = z :=
      Function.leftInverse_invFun (emb1_inj v) z
    rw [hz] at h1
    rw [h1, hz]
  have hinj : ((C.erase v).image g).card = (C.erase v).card := by
    refine Finset.card_image_of_injOn ?_
    intro w hw w' hw' hww
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).1
    have hwv' : w' ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp hw')).1
    rw [← hg' w hwv, ← hg' w' hwv', congrArg (emb1 v) hww]
  have hcl : (graphOf a).IsClique ((C.erase v).image g) := by
    rw [SimpleGraph.isClique_iff]
    intro u hu u' hu' huu
    simp only [Finset.mem_coe, Finset.mem_image] at hu hu'
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨w', hw', rfl⟩ := hu'
    have hww : w ≠ w' := fun h0 => huu (by rw [h0])
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwv' : w' ≠ v := (Finset.mem_erase.mp hw').1
    have hC1 : w ∈ C := (Finset.mem_erase.mp hw).2
    have hC2 : w' ∈ C := (Finset.mem_erase.mp hw').2
    have hgne : g w ≠ g w' := by
      intro h0
      apply hww
      rw [← hg' w hwv, ← hg' w' hwv', congrArg (emb1 v) h0]
    have hadj : (graphOf A).Adj w w' := hCs hC1 hC2 hww
    have hand : s(w, w') ∈ (↑A : Set (Sym2 (Fin (n+1)))) ∧ w ≠ w' := hadj
    have hA' : up1 v (s(g w, g w')) ∈ A := by
      have hup : up1 v (s(g w, g w')) = s(w, w') := by
        simp only [up1, Sym2.map_mk, hg' w hwv, hg' w' hwv']
      rw [hup]
      exact Finset.mem_coe.mp hand.1
    have hfin : (graphOf a).Adj (g w) (g w') :=
      ⟨Finset.mem_coe.mpr ((ha (s(g w, g w'))
        (mem_boardEdges_iff.mpr ⟨g w, g w', hgne, rfl⟩)).mpr hA'), hgne⟩
    exact hfin
  have hcard : C.card ≤ ((C.erase v).image g).card + 1 := by
    by_cases hvC : v ∈ C
    · rw [hinj, Finset.card_erase_of_mem hvC]
      omega
    · rw [hinj, Finset.erase_eq_of_notMem hvC]
      omega
  rw [← hCcard]
  have hle := hcl.card_le_cliqueNum
  omega

end Sub1Extract
section Master1

variable {n : ℕ} (v : Fin (n+1))

/-- At an exhausted real board the virtual win contradicts Alice's real win. -/
theorem extract1 {A B : Finset (Sym2 (Fin (n+1)))} {b a : Finset (Sym2 (Fin n))}
    {F : ℕ} {τ : Bool}
    (hn0 : 0 < n)
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B)
    (hfreeR : boardEdges (n+1) \ (A ∪ B) = ∅)
    (hvirt : FirstWins n 1 1 (winA n) F τ b a)
    (hAB : winA (n+1) A B) : False := by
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
  have hvirt2 : winA n b a := (firstwins_free_empty hvfree).mp hvirt
  have h1 : (graphOf A).cliqueNum ≤ (graphOf a).cliqueNum + 1 := omega_A_bound v hn0 ha
  have h2 : (graphOf a).cliqueNum < (graphOf b).cliqueNum := hvirt2
  have h3 : (graphOf b).cliqueNum ≤ (graphOf B).cliqueNum := omega_b_bound v hb
  have hAB' : (graphOf B).cliqueNum < (graphOf A).cliqueNum := hAB
  omega
/-- The `K_{n+1}` master induction.  At a real node with turn `τ` the virtual game has turn
`!τ`: real Bob drives the virtual first player on sub-edges, real Alice drives the virtual
second player on sub-edges and passes on star edges.  The virtual fuel equals the number
of virtual free edges. -/
theorem mt1_aux (hn0 : 0 < n) :
    ∀ r : ℕ, ∀ τ : Bool,
      ∀ {A B : Finset (Sym2 (Fin (n+1)))} {a b : Finset (Sym2 (Fin n))} {F : ℕ},
        (boardEdges (n+1) \ (A ∪ B)).card = r →
        (∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A) →
        (∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B) →
        (boardEdges n \ (b ∪ a)).card = F →
        FirstWins n 1 1 (winA n) F (!τ) b a →
        FirstWins (n+1) 1 1 (winA (n+1)) r τ A B → False := by
  intro r
  induction r with
  | zero =>
    intro τ A B a b F hfree ha hb _ hvirt hreal
    have hf : boardEdges (n+1) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
    exact extract1 v hn0 ha hb hf hvirt ((firstwins_free_empty hf).mp hreal)
  | succ k ih =>
    intro τ A B a b F hfree ha hb hF hvirt hreal
    rw [firstwins_succ] at hreal
    have hne : boardEdges (n+1) \ (A ∪ B) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    rw [if_neg hne] at hreal
    cases τ with
    | false =>
      rw [if_neg Bool.false_ne_true] at hreal
      rcases Finset.eq_empty_or_nonempty (boardEdges n \ (b ∪ a)) with hv0 | hvne
      · have hF0 : F = 0 := by rw [← hF, hv0, Finset.card_empty]
        rw [hF0] at hvirt
        obtain ⟨eB, heB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hvB : v ∈ eB := star_forced v ha hb hv0 heB
        have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up1 v x ∈ B ∪ {eB} := ha_star v hb hvB
        have hfree' : (boardEdges (n+1) \ (A ∪ (B ∪ {eB}))).card = k := by
          rw [free_right_card heB]; omega
        have hF' : (boardEdges n \ (b ∪ a)).card = 0 := Finset.card_eq_zero.mpr hv0
        have hvirt' : FirstWins n 1 1 (winA n) 0 false b a := hvirt
        exact ih true hfree' ha hb' hF' hvirt'
          (hreal {eB} (Finset.singleton_subset_iff.mpr heB)
            (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
      · have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr hvne
        obtain ⟨t, ht1, hvirt1⟩ :=
          red_ply hFpos (Finset.nonempty_iff_ne_empty.mp hvne) hvirt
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
        have hfree' : (boardEdges (n+1) \ (A ∪ (B ∪ {up1 v t}))).card = k := by
          rw [free_right_card heB]; omega
        have hF' : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1 := by
          rw [free_left_card ht1]; omega
        exact ih true hfree' ha hb' hF' hvirt1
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
      · -- Alice plays a star edge: the virtual game passes the turn.
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ↔ up1 v x ∈ A ∪ {e} := ha_star v ha hve
        have hvirt' : FirstWins n 1 1 (winA n) F true b a := flip (winA n) winA_mono₁ winA_mono₂ hF hvirt
        have hfree' : (boardEdges (n+1) \ (A ∪ {e} ∪ B)).card = k := by
          rw [free_left_card he]; omega
        exact ih false hfree' ha' hb hF hvirt' hS3
      · -- Alice plays a sub-edge: the virtual second player claims its preimage.
        obtain ⟨u, hu1, hu2⟩ := sub_of_not_v v he1 hve
        subst hu2
        have huF : u ∈ boardEdges n \ (b ∪ a) := by
          refine Finset.mem_sdiff.mpr ⟨hu1, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · exact he2 (Finset.mem_union.mpr (Or.inr ((hb u hu1).mp h1)))
          · exact he2 (Finset.mem_union.mpr (Or.inl ((ha u hu1).mp h1)))
        have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr ⟨u, huF⟩
        have hvirt' : FirstWins n 1 1 (winA n) (F - 1) true b (a ∪ {u}) :=
          blue_ply hFpos (Finset.nonempty_iff_ne_empty.mp ⟨u, huF⟩) huF hvirt
        have ha' : ∀ x ∈ boardEdges n, x ∈ a ∪ {u} ↔ up1 v x ∈ A ∪ {up1 v u} :=
          hb_union v hu1 ha
        have hfree' : (boardEdges (n+1) \ (A ∪ {up1 v u} ∪ B)).card = k := by
          rw [free_left_card he]; omega
        have hF' : (boardEdges n \ (b ∪ (a ∪ {u}))).card = F - 1 := by
          rw [free_right_card huF]; omega
        exact ih false hfree' ha' hb hF' hvirt' hS3

end Master1

/-- `AliceWinsClique n` is the unbiased first-player win with Alice's clique condition. -/
theorem alicewins_unfold {n : ℕ} :
    AliceWinsClique n ↔ FirstWins n 1 1 (winA n) (boardEdges n).card true ∅ ∅ :=
  Iff.rfl

/-- If Alice wins on `K_n` with `n ≥ 1`, she does not win on `K_{n+1}`: after her first move
we pick a vertex `v` on it, and Bob plays Alice's winning strategy as the first player on the
`K_n` sub-board avoiding `v` (`mt1_aux`). -/
theorem not_alice_succ {n : ℕ} (hn0 : 0 < n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n+1) := by
  intro hNW
  rw [alicewins_unfold] at h hNW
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
    exact mt1_aux x hn0 j false hfree0 ha0' hb0' hF0 h hS3


/- ## Extracting real clique numbers from the virtual board -/

section Sub2Extract

variable {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1))

/-- The virtual first-player position `b` lifts into the real position `B`:
the real clique number is at least the virtual one. -/
theorem omega_b2_bound {b : Finset (Sym2 (Fin n))} {B : Finset (Sym2 (Fin (n+2)))}
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B) :
    (graphOf b).cliqueNum ≤ (graphOf B).cliqueNum := by
  obtain ⟨C, hC⟩ := (graphOf b).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  have hcard : (C.image (emb2 p q')).card = C.card :=
    Finset.card_image_of_injective C (emb2_inj p q')
  have hclique : (graphOf B).IsClique (C.image (emb2 p q')) := by
    rw [SimpleGraph.isClique_iff]
    intro u hu u' hu' huu
    simp only [Finset.mem_coe, Finset.mem_image] at hu hu'
    obtain ⟨z, hz, rfl⟩ := hu
    obtain ⟨z', hz', rfl⟩ := hu'
    have hzz : z ≠ z' := fun h0 => huu (by rw [h0])
    have hadj : (graphOf b).Adj z z' := hCs hz hz' hzz
    have hand : s(z, z') ∈ (↑b : Set (Sym2 (Fin n))) ∧ z ≠ z' := hadj
    have hmem : s(z, z') ∈ b := Finset.mem_coe.mp hand.1
    have hB : up2 p q' (s(z, z')) ∈ B :=
      (hb (s(z, z')) (mem_boardEdges_iff.mpr ⟨z, z', hzz, rfl⟩)).mp hmem
    simp only [up2, Sym2.map_mk] at hB
    have hfin' : s(emb2 p q' z, emb2 p q' z') ∈ (↑B : Set (Sym2 (Fin (n+2)))) ∧
        emb2 p q' z ≠ emb2 p q' z' := ⟨Finset.mem_coe.mpr hB, huu⟩
    exact hfin'
  rw [← hCcard, ← hcard]
  exact hclique.card_le_cliqueNum

/-- Under the pairing hypothesis, the real clique number is at most the virtual one plus one. -/
theorem omega_A2_bound (hn : 0 < n)
    {a : Finset (Sym2 (Fin n))} {A : Finset (Sym2 (Fin (n+2)))}
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A)
    (hP : ∀ z : Fin n, ¬(X2 p q' z ∈ A ∧ Y2 p q' z ∈ A)) :
    (graphOf A).cliqueNum ≤ (graphOf a).cliqueNum + 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hC⟩ := (graphOf A).exists_isNClique_cliqueNum
  rw [SimpleGraph.isNClique_iff] at hC
  obtain ⟨hCs, hCcard⟩ := hC
  obtain ⟨g, hg'⟩ : ∃ g : Fin (n+2) → Fin n, ∀ w : Fin (n+2), w ≠ p → w ≠ q2 p q' →
      emb2 p q' (g w) = w := by
    refine ⟨Function.invFun (emb2 p q'), fun w hw1 hw2 => ?_⟩
    obtain ⟨z, hz⟩ := emb2_range p q' hw1 hw2
    have h1 : Function.invFun (emb2 p q') (emb2 p q' z) = z :=
      Function.leftInverse_invFun (emb2_inj p q') z
    rw [hz] at h1
    rw [h1, hz]
  have hDm : ∀ w ∈ (C.erase p).erase (q2 p q'), w ∈ C ∧ w ≠ p ∧ w ≠ q2 p q' := by
    intro w hw
    obtain ⟨hwq, hE⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwp, hwC⟩ := Finset.mem_erase.mp hE
    exact ⟨hwC, hwp, hwq⟩
  have hinj : (((C.erase p).erase (q2 p q')).image g).card =
      ((C.erase p).erase (q2 p q')).card := by
    refine Finset.card_image_of_injOn ?_
    intro w hw w' hw' hww
    obtain ⟨-, hwp, hwq⟩ := hDm w (Finset.mem_coe.mp hw)
    obtain ⟨-, hwp', hwq'⟩ := hDm w' (Finset.mem_coe.mp hw')
    rw [← hg' w hwp hwq, ← hg' w' hwp' hwq', congrArg (emb2 p q') hww]
  have hcl : (graphOf a).IsClique (((C.erase p).erase (q2 p q')).image g) := by
    rw [SimpleGraph.isClique_iff]
    intro u hu u' hu' huu
    simp only [Finset.mem_coe, Finset.mem_image] at hu hu'
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨w', hw', rfl⟩ := hu'
    have hww : w ≠ w' := fun h0 => huu (by rw [h0])
    obtain ⟨hwC, hwp, hwq⟩ := hDm w hw
    obtain ⟨hwC', hwp', hwq'⟩ := hDm w' hw'
    have hgne : g w ≠ g w' := by
      intro h0
      apply hww
      rw [← hg' w hwp hwq, ← hg' w' hwp' hwq', congrArg (emb2 p q') h0]
    have hadj : (graphOf A).Adj w w' := hCs hwC hwC' hww
    have hand : s(w, w') ∈ (↑A : Set (Sym2 (Fin (n+2)))) ∧ w ≠ w' := hadj
    have hup : up2 p q' (s(g w, g w')) = s(w, w') := by
      simp only [up2, Sym2.map_mk, hg' w hwp hwq, hg' w' hwp' hwq']
    have hmem : up2 p q' (s(g w, g w')) ∈ A := by rw [hup]; exact Finset.mem_coe.mp hand.1
    exact ⟨Finset.mem_coe.mpr
      ((ha (s(g w, g w')) (mem_boardEdges_iff.mpr ⟨g w, g w', hgne, rfl⟩)).mpr hmem), hgne⟩
  by_cases hpC : p ∈ C ∧ q2 p q' ∈ C
  · have hsub : C ⊆ insert p {q2 p q'} := by
      intro w hw
      by_contra hwc
      have hwp : w ≠ p := fun h0 => hwc (Finset.mem_insert.mpr (Or.inl h0))
      have hwq : w ≠ q2 p q' := fun h0 => hwc (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr h0)))
      have hga : emb2 p q' (g w) = w := hg' w hwp hwq
      have h1 : X2 p q' (g w) ∈ A := by
        have hadj : (graphOf A).Adj p w := hCs hpC.1 hw hwp.symm
        have hand : s(p, w) ∈ (↑A : Set (Sym2 (Fin (n+2)))) ∧ p ≠ w := hadj
        have hxe : X2 p q' (g w) = s(p, w) := by show s(p, _) = s(p, _); rw [hga]
        rw [hxe]
        exact Finset.mem_coe.mp hand.1
      have h2 : Y2 p q' (g w) ∈ A := by
        have hadj : (graphOf A).Adj (q2 p q') w := hCs hpC.2 hw hwq.symm
        have hand : s(q2 p q', w) ∈ (↑A : Set (Sym2 (Fin (n+2)))) ∧ q2 p q' ≠ w := hadj
        have hye : Y2 p q' (g w) = s(q2 p q', w) := by show s(_, _) = s(_, _); rw [hga]
        rw [hye]
        exact Finset.mem_coe.mp hand.1
      exact hP (g w) ⟨h1, h2⟩
    have hc1 : (graphOf a).IsClique ({(⟨0, hn⟩ : Fin n)} : Finset (Fin n)) := by
      rw [SimpleGraph.isClique_iff]
      intro u hu u' hu' hne2
      simp only [Finset.mem_coe, Finset.mem_singleton] at hu hu'
      exact absurd (by rw [hu, hu']) hne2
    rw [← hCcard]
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le p ({q2 p q'} : Finset (Fin (n+2)))
    have h3 : ({q2 p q'} : Finset (Fin (n+2))).card = 1 := Finset.card_singleton _
    have h4 := hc1.card_le_cliqueNum
    have h5 : ({(⟨0, hn⟩ : Fin n)} : Finset (Fin n)).card = 1 := Finset.card_singleton _
    omega
  · rw [← hCcard]
    have hle := hcl.card_le_cliqueNum
    rw [hinj] at hle
    by_cases hp : p ∈ C
    · have hsub : C ⊆ insert p ((C.erase p).erase (q2 p q')) := by
        intro w hw
        by_cases hwp : w = p
        · exact Finset.mem_insert.mpr (Or.inl hwp)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_, ?_⟩))
          · intro h0
            exact hpC ⟨hp, h0 ▸ hw⟩
          · exact Finset.mem_erase.mpr ⟨hwp, hw⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le p ((C.erase p).erase (q2 p q'))
      omega
    · have hsub : C ⊆ insert (q2 p q') ((C.erase p).erase (q2 p q')) := by
        intro w hw
        by_cases hwq : w = q2 p q'
        · exact Finset.mem_insert.mpr (Or.inl hwq)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hwq, ?_⟩))
          refine Finset.mem_erase.mpr ⟨?_, hw⟩
          intro h0
          exact hp (h0 ▸ hw)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le (q2 p q') ((C.erase p).erase (q2 p q'))
      omega

/-- At an exhausted real board the virtual win contradicts Alice's real win. -/
theorem extract2 {A B : Finset (Sym2 (Fin (n+2)))} {b a : Finset (Sym2 (Fin n))}
    {F : ℕ} {τ : Bool}
    (hn0 : 0 < n)
    (ha : ∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A)
    (hb : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B)
    (hfreeR : boardEdges (n+2) \ (A ∪ B) = ∅)
    (hvirt : FirstWins n 1 1 (winA n) F τ b a)
    (hP : ∀ z : Fin n, ¬(X2 p q' z ∈ A ∧ Y2 p q' z ∈ A))
    (hAB : winA (n+2) A B) : False := by
  have hsub : boardEdges (n+2) ⊆ A ∪ B := by
    intro e he
    by_contra hce
    have hm : e ∈ boardEdges (n+2) \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨he, hce⟩
    rw [hfreeR] at hm
    exact Finset.notMem_empty e hm
  have hvfree : boardEdges n \ (b ∪ a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    have hc : up2 p q' x ∈ A ∪ B := hsub (up2_mem_board p q' hx1)
    rcases Finset.mem_union.mp hc with h1 | h1
    · exact hx2 (Finset.mem_union.mpr (Or.inr ((ha x hx1).mpr h1)))
    · exact hx2 (Finset.mem_union.mpr (Or.inl ((hb x hx1).mpr h1)))
  have hvirt2 : winA n b a := (firstwins_free_empty hvfree).mp hvirt
  have h1 : (graphOf A).cliqueNum ≤ (graphOf a).cliqueNum + 1 := omega_A2_bound p q' hn0 ha hP
  have h2 : (graphOf a).cliqueNum < (graphOf b).cliqueNum := hvirt2
  have h3 : (graphOf b).cliqueNum ≤ (graphOf B).cliqueNum := omega_b2_bound p q' hb
  have hAB' : (graphOf B).cliqueNum < (graphOf A).cliqueNum := hAB
  omega

end Sub2Extract

/- ## The `K_{n+2}` master argument -/

section Master2

variable {n : ℕ} (p : Fin (n+2)) (q' : Fin (n+1))

/-- Master induction for the `K_{n+2}` bound.  The real board mirrors the virtual `K_n`
game: sub-edges correspond to virtual moves, and the star edges through `p` and `q2 p q'`
are paired.  At `τ = true` Alice is to move and so is her virtual avatar; at `τ = false`
Bob is to move and his virtual avatar is to move, so Bob can answer with its winning
move. -/
theorem mt2_aux (hn0 : 0 < n) :
    ∀ r : ℕ, ∀ τ : Bool,
      ∀ {A B : Finset (Sym2 (Fin (n+2)))} {a b : Finset (Sym2 (Fin n))} {F : ℕ},
        (boardEdges (n+2) \ (A ∪ B)).card = r →
        (∀ x ∈ boardEdges n, x ∈ a ↔ up2 p q' x ∈ A) →
        (∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B) →
        (boardEdges n \ (b ∪ a)).card = F →
        s(p, q2 p q') ∈ A →
        Disjoint A B →
        (∀ z : Fin n, X2 p q' z ∈ A → Y2 p q' z ∈ B) →
        (∀ z : Fin n, Y2 p q' z ∈ A → X2 p q' z ∈ B) →
        FirstWins n 1 1 (winA n) F (!τ) b a →
        FirstWins (n+2) 1 1 (winA (n+2)) r τ A B → False := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
  intro τ A B a b F hfree ha hb hF hPQ hPD HI1 HI2 hvirt hreal
  cases τ with
  | false =>
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- the real board is exhausted: compare clique numbers
      subst hr0
      have hf : boardEdges (n+2) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
      exact extract2 p q' hn0 ha hb hf hvirt (fun z => pairfull_of_inv p q' hPD HI1 z)
        ((firstwins_free_empty hf).mp hreal)
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+2) \ (A ∪ B) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      rw [if_neg hne, if_neg Bool.false_ne_true] at hreal
      rcases Finset.eq_empty_or_nonempty (boardEdges n \ (b ∪ a)) with hv0 | hvne
      · -- the virtual board is done: every real free edge is a star edge; Bob takes one
        have hF0 : F = 0 := by rw [← hF, hv0, Finset.card_empty]
        rw [hF0] at hvirt
        obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hst : p ∈ m ∨ q2 p q' ∈ m := star2_forced p q' ha hb hv0 hm
        have hb' : ∀ x ∈ boardEdges n, x ∈ b ↔ up2 p q' x ∈ B ∪ {m} :=
          mirror2_star p q' hst hb
        have heA : m ∉ A := fun hc => (Finset.mem_sdiff.mp hm).2
          (Finset.mem_union.mpr (Or.inl hc))
        have hPD' : Disjoint A (B ∪ {m}) :=
          Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr heA⟩
        have hfree' : (boardEdges (n+2) \ (A ∪ (B ∪ {m}))).card = k := by
          rw [free_right_card hm]; omega
        have hF' : (boardEdges n \ (b ∪ a)).card = 0 := Finset.card_eq_zero.mpr hv0
        have hvirt' : FirstWins n 1 1 (winA n) 0 false b a := hvirt
        exact ih k (by omega) true hfree' ha hb' hF' hPQ hPD'
          (fun z' h' => Finset.mem_union_left _ (HI1 z' h'))
          (fun z' h' => Finset.mem_union_left _ (HI2 z' h'))
          hvirt' (hreal {m} (Finset.singleton_subset_iff.mpr hm)
            (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
      · -- the virtual game is alive: Bob answers with its avatar's winning move
        have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr hvne
        obtain ⟨t, ht1, hvirt1⟩ := red_ply hFpos (Finset.nonempty_iff_ne_empty.mp hvne) hvirt
        have htb : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht1).1
        have heB : up2 p q' t ∈ boardEdges (n+2) \ (A ∪ B) := by
          refine Finset.mem_sdiff.mpr ⟨up2_mem_board p q' htb, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · exact (Finset.mem_sdiff.mp ht1).2
              (Finset.mem_union.mpr (Or.inr ((ha t htb).mpr h1)))
          · exact (Finset.mem_sdiff.mp ht1).2
              (Finset.mem_union.mpr (Or.inl ((hb t htb).mpr h1)))
        have hb' : ∀ x ∈ boardEdges n, x ∈ b ∪ {t} ↔ up2 p q' x ∈ B ∪ {up2 p q' t} :=
          mirror2_union p q' htb hb
        have hfree' : (boardEdges (n+2) \ (A ∪ (B ∪ {up2 p q' t}))).card = k := by
          rw [free_right_card heB]; omega
        have hF' : (boardEdges n \ (b ∪ {t} ∪ a)).card = F - 1 := by
          rw [free_left_card ht1]; omega
        have heA' : up2 p q' t ∉ A := fun hc => (Finset.mem_sdiff.mp heB).2
          (Finset.mem_union.mpr (Or.inl hc))
        have hPD' : Disjoint A (B ∪ {up2 p q' t}) :=
          Finset.disjoint_union_right.mpr ⟨hPD, Finset.disjoint_singleton_right.mpr heA'⟩
        exact ih k (by omega) true hfree' ha hb' hF' hPQ hPD'
          (fun z' h' => Finset.mem_union_left _ (HI1 z' h'))
          (fun z' h' => Finset.mem_union_left _ (HI2 z' h'))
          hvirt1 (hreal {up2 p q' t} (Finset.singleton_subset_iff.mpr heB)
            (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)]))
  | true =>
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- the real board is exhausted: compare clique numbers
      subst hr0
      have hf : boardEdges (n+2) \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hfree
      exact extract2 p q' hn0 ha hb hf hvirt (fun z => pairfull_of_inv p q' hPD HI1 z)
        ((firstwins_free_empty hf).mp hreal)
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [firstwins_succ] at hreal
      have hne : boardEdges (n+2) \ (A ∪ B) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
      rw [if_neg hne, if_pos rfl] at hreal
      obtain ⟨S, hS1, hS2, hS3⟩ := hreal
      have hcard1 : S.card = 1 := move_card (by omega) hS2
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
      have he : e ∈ boardEdges (n+2) \ (A ∪ B) := hS1 (Finset.mem_singleton.mpr rfl)
      obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
      have hr1 : (boardEdges (n+2) \ ((A ∪ {e}) ∪ B)).card = k := by
        rw [free_left_card he]; omega
      by_cases hstar : p ∈ e ∨ q2 p q' ∈ e
      · -- Alice claims a star edge: her avatar passes, or the mate answers
        rcases hstar with hst | hst
        · rcases star_p_decomp p q' he1 hst with h0 | ⟨z, hz⟩
          · exact he2 (Finset.mem_union.mpr (Or.inl (by rw [h0]; exact hPQ)))
          · subst hz
            rcases Nat.eq_zero_or_pos k with hk0 | hkpos
            · -- the real board is exhausted after this move
              subst hk0
              have hfree' : boardEdges (n+2) \ ((A ∪ {X2 p q' z}) ∪ B) = ∅ :=
                Finset.card_eq_zero.mp hr1
              exact extract2 p q' hn0
                (mirror2_star p q' (Or.inl (Sym2.mem_mk_left p (emb2 p q' z))) ha) hb
                hfree' hvirt (pairfull_step p q' hPD HI1 HI2 hPQ he)
                ((firstwins_free_empty hfree').mp hS3)
            · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              by_cases hYB : Y2 p q' z ∈ B
              · -- the mate is already Bob's: one ply to the child
                have hPQ' : s(p, q2 p q') ∈ A ∪ {X2 p q' z} := Finset.mem_union_left _ hPQ
                have hPD' : Disjoint (A ∪ {X2 p q' z}) B :=
                  Finset.disjoint_union_left.mpr ⟨hPD, Finset.disjoint_singleton_left.mpr
                    (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))⟩
                have HI1' : ∀ z' : Fin n, X2 p q' z' ∈ A ∪ {X2 p q' z} → Y2 p q' z' ∈ B := by
                  intro z' h'
                  simp only [Finset.mem_union, Finset.mem_singleton] at h'
                  rcases h' with h'' | h''
                  · exact HI1 z' h''
                  · rw [X2_inj p q' h'']; exact hYB
                have HI2' : ∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {X2 p q' z} → X2 p q' z' ∈ B := by
                  intro z' h'
                  simp only [Finset.mem_union, Finset.mem_singleton] at h'
                  rcases h' with h'' | h''
                  · exact HI2 z' h''
                  · exact absurd h''.symm (X2_ne_Y2 p q' z z')
                have hvirt' : FirstWins n 1 1 (winA n) F true b a := flip (winA n) winA_mono₁ winA_mono₂ hF hvirt
                exact ih (j + 1) (by omega) false hr1
                  (mirror2_star p q' (Or.inl (Sym2.mem_mk_left p (emb2 p q' z))) ha) hb
                  hF hPQ' hPD' HI1' HI2' hvirt' hS3
              · -- the mate is free: Bob takes it; the virtual state is unchanged
                have hPQ' : s(p, q2 p q') ∈ A ∪ {X2 p q' z} := Finset.mem_union_left _ hPQ
                have hYnot : ¬(Y2 p q' z ∈ (A ∪ {X2 p q' z}) ∪ B) := by
                  intro hc
                  rcases Finset.mem_union.mp hc with h1 | h1
                  · rcases Finset.mem_union.mp h1 with h2 | h2
                    · exact he2 (Finset.mem_union.mpr (Or.inr (HI2 z h2)))
                    · have h3 : Y2 p q' z = X2 p q' z := Finset.mem_singleton.mp h2
                      exact X2_ne_Y2 p q' z z h3.symm
                  · exact hYB h1
                have hYfree : Y2 p q' z ∈ boardEdges (n+2) \ ((A ∪ {X2 p q' z}) ∪ B) :=
                  Finset.mem_sdiff.mpr ⟨Y2_mem_board p q' z, hYnot⟩
                rw [firstwins_succ] at hS3
                have hne' : boardEdges (n+2) \ ((A ∪ {X2 p q' z}) ∪ B) ≠ ∅ :=
                  Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
                rw [if_neg hne', if_neg Bool.false_ne_true] at hS3
                have hr2 : (boardEdges (n+2) \ ((A ∪ {X2 p q' z}) ∪ (B ∪ {Y2 p q' z}))).card
                    = j := by
                  rw [free_right_card hYfree]; omega
                have hS4 := hS3 {Y2 p q' z} (Finset.singleton_subset_iff.mpr hYfree)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)])
                have hPD'' : Disjoint (A ∪ {X2 p q' z}) (B ∪ {Y2 p q' z}) :=
                  disj_step hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))
                    (fun hc => he2 (Finset.mem_union.mpr (Or.inr (HI2 z hc))))
                    (Ne.symm (X2_ne_Y2 p q' z z))
                have HI1'' : ∀ z' : Fin n, X2 p q' z' ∈ A ∪ {X2 p q' z} →
                    Y2 p q' z' ∈ B ∪ {Y2 p q' z} := (inv_round_X p q' HI1 HI2).1
                have HI2'' : ∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {X2 p q' z} →
                    X2 p q' z' ∈ B ∪ {Y2 p q' z} := (inv_round_X p q' HI1 HI2).2
                exact ih j (by omega) true hr2
                  (mirror2_star p q' (Or.inl (Sym2.mem_mk_left p (emb2 p q' z))) ha)
                  (mirror2_star p q' (Or.inr (Sym2.mem_mk_left (q2 p q') (emb2 p q' z))) hb)
                  hF hPQ' hPD'' HI1'' HI2'' hvirt hS4
        · rcases star_q2_decomp p q' he1 hst with h0 | ⟨z, hz⟩
          · exact he2 (Finset.mem_union.mpr (Or.inl (by rw [h0]; exact hPQ)))
          · subst hz
            rcases Nat.eq_zero_or_pos k with hk0 | hkpos
            · -- the real board is exhausted after this move
              subst hk0
              have hfree' : boardEdges (n+2) \ ((A ∪ {Y2 p q' z}) ∪ B) = ∅ :=
                Finset.card_eq_zero.mp hr1
              exact extract2 p q' hn0
                (mirror2_star p q' (Or.inr (Sym2.mem_mk_left (q2 p q') (emb2 p q' z))) ha) hb
                hfree' hvirt (pairfull_step p q' hPD HI1 HI2 hPQ he)
                ((firstwins_free_empty hfree').mp hS3)
            · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              by_cases hXB : X2 p q' z ∈ B
              · -- the mate is already Bob's: one ply to the child
                have hPQ' : s(p, q2 p q') ∈ A ∪ {Y2 p q' z} := Finset.mem_union_left _ hPQ
                have hPD' : Disjoint (A ∪ {Y2 p q' z}) B :=
                  Finset.disjoint_union_left.mpr ⟨hPD, Finset.disjoint_singleton_left.mpr
                    (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))⟩
                have HI1' : ∀ z' : Fin n, X2 p q' z' ∈ A ∪ {Y2 p q' z} → Y2 p q' z' ∈ B := by
                  intro z' h'
                  rcases Finset.mem_union.mp h' with h'' | h''
                  · exact HI1 z' h''
                  · have h3 : X2 p q' z' = Y2 p q' z := Finset.mem_singleton.mp h''
                    exact absurd h3 (X2_ne_Y2 p q' z' z)
                have HI2' : ∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {Y2 p q' z} → X2 p q' z' ∈ B := by
                  intro z' h'
                  rcases Finset.mem_union.mp h' with h'' | h''
                  · exact HI2 z' h''
                  · have h3 : Y2 p q' z' = Y2 p q' z := Finset.mem_singleton.mp h''
                    rw [Y2_inj p q' h3]; exact hXB
                have hvirt' : FirstWins n 1 1 (winA n) F true b a := flip (winA n) winA_mono₁ winA_mono₂ hF hvirt
                exact ih (j + 1) (by omega) false hr1
                  (mirror2_star p q' (Or.inr (Sym2.mem_mk_left (q2 p q') (emb2 p q' z))) ha)
                  hb hF hPQ' hPD' HI1' HI2' hvirt' hS3
              · -- the mate is free: Bob takes it; the virtual state is unchanged
                have hPQ' : s(p, q2 p q') ∈ A ∪ {Y2 p q' z} := Finset.mem_union_left _ hPQ
                have hXnot : ¬(X2 p q' z ∈ (A ∪ {Y2 p q' z}) ∪ B) := by
                  intro hc
                  rcases Finset.mem_union.mp hc with h1 | h1
                  · rcases Finset.mem_union.mp h1 with h2 | h2
                    · exact he2 (Finset.mem_union.mpr (Or.inr (HI1 z h2)))
                    · have h3 : X2 p q' z = Y2 p q' z := Finset.mem_singleton.mp h2
                      exact X2_ne_Y2 p q' z z h3
                  · exact hXB h1
                have hXfree : X2 p q' z ∈ boardEdges (n+2) \ ((A ∪ {Y2 p q' z}) ∪ B) :=
                  Finset.mem_sdiff.mpr ⟨X2_mem_board p q' z, hXnot⟩
                rw [firstwins_succ] at hS3
                have hne' : boardEdges (n+2) \ ((A ∪ {Y2 p q' z}) ∪ B) ≠ ∅ :=
                  Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
                rw [if_neg hne', if_neg Bool.false_ne_true] at hS3
                have hr2 : (boardEdges (n+2) \ ((A ∪ {Y2 p q' z}) ∪ (B ∪ {X2 p q' z}))).card
                    = j := by
                  rw [free_right_card hXfree]; omega
                have hS4 := hS3 {X2 p q' z} (Finset.singleton_subset_iff.mpr hXfree)
                  (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)])
                have hPD'' : Disjoint (A ∪ {Y2 p q' z}) (B ∪ {X2 p q' z}) :=
                  disj_step hPD (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))
                    (fun hc => he2 (Finset.mem_union.mpr (Or.inr (HI1 z hc))))
                    (X2_ne_Y2 p q' z z)
                have HI1'' : ∀ z' : Fin n, X2 p q' z' ∈ A ∪ {Y2 p q' z} →
                    Y2 p q' z' ∈ B ∪ {X2 p q' z} := (inv_round_Y p q' HI1 HI2).1
                have HI2'' : ∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {Y2 p q' z} →
                    X2 p q' z' ∈ B ∪ {X2 p q' z} := (inv_round_Y p q' HI1 HI2).2
                exact ih j (by omega) true hr2
                  (mirror2_star p q' (Or.inr (Sym2.mem_mk_left (q2 p q') (emb2 p q' z))) ha)
                  (mirror2_star p q' (Or.inl (Sym2.mem_mk_left p (emb2 p q' z))) hb)
                  hF hPQ' hPD'' HI1'' HI2'' hvirt hS4
      · -- a sub-edge: Alice's avatar claims its virtual preimage
        have hpne : p ∉ e := fun hc => hstar (Or.inl hc)
        have hqne : q2 p q' ∉ e := fun hc => hstar (Or.inr hc)
        obtain ⟨w, hw1, hw2⟩ := sub_of_not2 p q' he1 hpne hqne
        subst hw2
        have hwF : w ∈ boardEdges n \ (b ∪ a) := by
          refine Finset.mem_sdiff.mpr ⟨hw1, fun hc => ?_⟩
          rcases Finset.mem_union.mp hc with h1 | h1
          · exact he2 (Finset.mem_union.mpr (Or.inr ((hb w hw1).mp h1)))
          · exact he2 (Finset.mem_union.mpr (Or.inl ((ha w hw1).mp h1)))
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · -- the real board is exhausted after this move
          subst hk0
          have hfree' : boardEdges (n+2) \ ((A ∪ {up2 p q' w}) ∪ B) = ∅ :=
            Finset.card_eq_zero.mp hr1
          have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr ⟨w, hwF⟩
          have hvirt' : FirstWins n 1 1 (winA n) (F - 1) true b (a ∪ {w}) :=
            blue_ply hFpos (Finset.nonempty_iff_ne_empty.mp ⟨w, hwF⟩) hwF hvirt
          exact extract2 p q' hn0 (mirror2_union p q' hw1 ha) hb hfree' hvirt'
            (pairfull_step p q' hPD HI1 HI2 hPQ he)
            ((firstwins_free_empty hfree').mp hS3)
        · -- the game continues: one ply to the child
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          have hFpos : 0 < F := by rw [← hF]; exact Finset.card_pos.mpr ⟨w, hwF⟩
          have hvirt' : FirstWins n 1 1 (winA n) (F - 1) true b (a ∪ {w}) :=
            blue_ply hFpos (Finset.nonempty_iff_ne_empty.mp ⟨w, hwF⟩) hwF hvirt
          have ha' : ∀ x ∈ boardEdges n, x ∈ a ∪ {w} ↔ up2 p q' x ∈ A ∪ {up2 p q' w} :=
            mirror2_union p q' hw1 ha
          have hfree' : (boardEdges (n+2) \ (A ∪ {up2 p q' w} ∪ B)).card = j + 1 := by
            rw [free_left_card he]; omega
          have hF' : (boardEdges n \ (b ∪ (a ∪ {w}))).card = F - 1 := by
            rw [free_right_card hwF]; omega
          have hPQ' : s(p, q2 p q') ∈ A ∪ {up2 p q' w} := Finset.mem_union_left _ hPQ
          have hPD' : Disjoint (A ∪ {up2 p q' w}) B :=
            Finset.disjoint_union_left.mpr ⟨hPD, Finset.disjoint_singleton_left.mpr
              (fun hc => he2 (Finset.mem_union.mpr (Or.inr hc)))⟩
          have HI1' : ∀ z' : Fin n, X2 p q' z' ∈ A ∪ {up2 p q' w} → Y2 p q' z' ∈ B := by
            intro z' h'
            rcases Finset.mem_union.mp h' with h'' | h''
            · exact HI1 z' h''
            · have h3 : X2 p q' z' = up2 p q' w := Finset.mem_singleton.mp h''
              exact absurd h3.symm (up2_ne_p p q')
          have HI2' : ∀ z' : Fin n, Y2 p q' z' ∈ A ∪ {up2 p q' w} → X2 p q' z' ∈ B := by
            intro z' h'
            rcases Finset.mem_union.mp h' with h'' | h''
            · exact HI2 z' h''
            · have h3 : Y2 p q' z' = up2 p q' w := Finset.mem_singleton.mp h''
              exact absurd h3.symm (up2_ne_q2 p q')
          exact ih (j + 1) (by omega) false hfree' ha' hb hF' hPQ' hPD' HI1' HI2' hvirt' hS3

/-- If Alice wins on `K_n` with `n ≥ 2`, she does not win on `K_{n+2}`: after her first move
`s(x, y)` we take `x` as the first special vertex, `y` as the second, and Bob answers Alice's
winning strategy on the `K_n` sub-board avoiding both (`mt2_aux`). -/
theorem not_alice_succ2 {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n+2) := by
  intro hNW
  rw [alicewins_unfold] at h hNW
  have hbpos : 0 < (boardEdges (n+2)).card :=
    Finset.card_pos.mpr (boardEdges_nonempty (by omega))
  obtain ⟨j, hj⟩ : ∃ j, (boardEdges (n+2)).card = j + 1 :=
    ⟨(boardEdges (n+2)).card - 1, by omega⟩
  rw [hj, firstwins_succ, Finset.union_empty, Finset.sdiff_empty,
    if_neg (Finset.nonempty_iff_ne_empty.mp (boardEdges_nonempty (by omega))),
    if_pos rfl] at hNW
  obtain ⟨S, hS1, hS2, hS3⟩ := hNW
  have hcard1 : S.card = 1 := move_card (by omega) hS2
  obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hcard1
  have ha₀b : a₀ ∈ boardEdges (n+2) := hS1 (Finset.mem_singleton.mpr rfl)
  obtain ⟨x, y, hxy, ha₀⟩ := mem_boardEdges_iff.mp ha₀b
  subst ha₀
  rw [Finset.empty_union] at hS3
  obtain ⟨q', hq'⟩ : ∃ q' : Fin (n+1), x.succAbove q' = y :=
    Fin.exists_succAbove_eq_iff.mpr (Ne.symm hxy)
  have hq2y : q2 x q' = y := hq'
  have ha0' : ∀ z ∈ boardEdges n,
      (z ∈ (∅ : Finset (Sym2 (Fin n))) ↔
        up2 x q' z ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+2))))) := by
    intro z _
    refine ⟨fun hc => absurd hc (Finset.notMem_empty z), fun hc => ?_⟩
    exact absurd (Finset.mem_singleton.mp hc) (up2_ne_p x q')
  have hfree0 : (boardEdges (n+2) \ ({s(x, y)} ∪ ∅)).card = j := by
    rw [Finset.union_empty,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀b),
      Finset.card_singleton]
    omega
  -- Bob's first move in the real game mirrors the virtual first player's opening `t`.
  have hbpos : 0 < (boardEdges n).card := Finset.card_pos.mpr (boardEdges_nonempty (by omega))
  have hne0 : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    rw [Finset.union_empty, Finset.sdiff_empty]
    exact Finset.nonempty_iff_ne_empty.mp (boardEdges_nonempty (by omega))
  obtain ⟨t, ht1, ht2⟩ := red_ply hbpos hne0 h
  have ht1b : t ∈ boardEdges n := (Finset.mem_sdiff.mp ht1).1
  rw [Finset.empty_union] at ht2
  have hb0' : ∀ z ∈ boardEdges n,
      z ∈ ({t} : Finset (Sym2 (Fin n))) ↔
        up2 x q' z ∈ ({up2 x q' t} : Finset (Sym2 (Fin (n+2)))) := by
    intro z _
    constructor
    · intro hz
      rw [Finset.mem_singleton] at hz
      exact Finset.mem_singleton.mpr (by rw [hz])
    · intro hz
      exact Finset.mem_singleton.mpr (up2_inj x q' (Finset.mem_singleton.mp hz))
  have hF : (boardEdges n \ ({t} ∪ ∅)).card = (boardEdges n).card - 1 := by
    rw [Finset.union_empty, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ht1b),
      Finset.card_singleton]
  -- Bob's answer to Alice's opening: the mirrored virtual move.
  have hupfree : up2 x q' t ∈ boardEdges (n+2) \ ({s(x, y)} ∪ ∅) :=
    Finset.mem_sdiff.mpr ⟨up2_mem_board x q' ht1b, by
      intro hc
      rcases Finset.mem_union.mp hc with h1 | h1
      · exact absurd (Finset.mem_singleton.mp h1) (up2_ne_p x q')
      · exact absurd h1 (Finset.notMem_empty _)⟩
  have hne1 : boardEdges (n+2) \ ({s(x, y)} ∪ ∅) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨up2 x q' t, hupfree⟩
  have hfree0pos : 0 < (boardEdges (n+2) \ ({s(x, y)} ∪ ∅)).card :=
    Finset.card_pos.mpr ⟨up2 x q' t, hupfree⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [firstwins_succ] at hS3
  rw [if_neg hne1, if_neg Bool.false_ne_true] at hS3
  have hS3T := hS3 {up2 x q' t} (Finset.singleton_subset_iff.mpr hupfree)
    (by rw [Finset.card_singleton, Nat.min_eq_left (by omega)])
  rw [Finset.empty_union] at hS3T
  have hPQ : s(x, q2 x q') ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+2)))) := by
    rw [hq2y]; exact Finset.mem_singleton.mpr rfl
  have hPD : Disjoint ({s(x, y)} : Finset (Sym2 (Fin (n+2))))
      ({up2 x q' t} : Finset (Sym2 (Fin (n+2)))) := by
    rw [Finset.disjoint_singleton_right]
    intro hc
    exact up2_ne_p x q' (Finset.mem_singleton.mp hc)
  have HI1 : ∀ z : Fin n, X2 x q' z ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+2)))) →
      Y2 x q' z ∈ ({up2 x q' t} : Finset (Sym2 (Fin (n+2)))) := by
    intro z hc
    rw [Finset.mem_singleton, ← hq2y] at hc
    exact absurd hc (X2_ne_PQ x q' z)
  have HI2 : ∀ z : Fin n, Y2 x q' z ∈ ({s(x, y)} : Finset (Sym2 (Fin (n+2)))) →
      X2 x q' z ∈ ({up2 x q' t} : Finset (Sym2 (Fin (n+2)))) := by
    intro z hc
    rw [Finset.mem_singleton, ← hq2y] at hc
    exact absurd hc (Y2_ne_PQ x q' z)
  have hr : (boardEdges (n+2) \ ({s(x, y)} ∪ {up2 x q' t})).card = i := by
    have h1 : (boardEdges (n+2) \ (({s(x, y)} ∪ {up2 x q' t}) ∪ ∅)).card
        = (boardEdges (n+2) \ ({s(x, y)} ∪ ∅)).card - 1 := free_left_card hupfree
    have h2 : (boardEdges (n+2) \ (({s(x, y)} ∪ {up2 x q' t}) ∪ ∅)).card
        = (boardEdges (n+2) \ ({s(x, y)} ∪ {up2 x q' t})).card := by
      rw [Finset.union_empty]
    rw [← h2, h1]
    omega
  exact mt2_aux x q' (by omega) i true hr ha0' hb0' hF hPQ hPD HI1 HI2 ht2 hS3T

end Master2

end Erdos778Proof

/-- Bob steals Alice's winning strategy: if Alice wins the unbiased clique game on `K_n` for
some `n ≥ 2`, then Bob wins it on `K_{n+1}` and on `K_{n+2}` [MaSp24, Propositions 5 and 6]. -/
theorem clique_succ_proof {n : ℕ} (hn : 2 ≤ n) (h : Erdos778.AliceWinsClique n) :
    ¬ Erdos778.AliceWinsClique (n + 1) ∧ ¬ Erdos778.AliceWinsClique (n + 2) :=
  ⟨Erdos778Proof.not_alice_succ (by omega) h, Erdos778Proof.not_alice_succ2 hn h⟩
