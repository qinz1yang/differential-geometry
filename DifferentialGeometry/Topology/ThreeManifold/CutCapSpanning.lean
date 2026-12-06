module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import DifferentialGeometry.Topology.ThreeManifold.CutCapGraphSumFrontier
public import DifferentialGeometry.Topology.Algebra.Module.RankInvariant
public import DifferentialGeometry.Topology.ThreeManifold.CutCapFrontierCanonicalReduction
public import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumAbelianization

@[expose] public section

section CutCapIncidenceSpanningTree

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SimpleGraph

theorem exists_spanningTree_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hconn : G.Connected) :
    ∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧ T.card + 1 = Fintype.card V := by
  classical
  obtain ⟨τ, hle, hτ⟩ := hconn.exists_isTree_le
  have hsub : τ.edgeSet ⊆ G.edgeSet := (SimpleGraph.edgeSet_subset_edgeSet).mpr hle
  have hfin : Fintype τ.edgeSet := ((Set.toFinite G.edgeSet).subset hsub).fintype
  have hcard := @SimpleGraph.IsTree.card_edgeFinset V τ _ hfin hτ
  refine ⟨τ.edgeFinset, ?_, ?_⟩
  · simpa using hsub
  · simpa using hcard

theorem card_sub_spanningTree_edgeFinset_add_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (T : Finset (Sym2 V)) (hsub : T ⊆ G.edgeFinset)
    (hcard : T.card + 1 = Fintype.card V) :
    G.edgeFinset.card - T.card + Fintype.card V = G.edgeFinset.card + 1 := by
  have hle : T.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  omega

theorem exists_spanningTree_edgeSubtype {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hconn : G.Connected) :
    ∃ T : Finset G.edgeSet, T.card + 1 = Fintype.card V ∧
      T.card ≤ Fintype.card G.edgeSet := by
  classical
  obtain ⟨τ, hle, hτ⟩ := hconn.exists_isTree_le
  have hsub : τ.edgeSet ⊆ G.edgeSet := (SimpleGraph.edgeSet_subset_edgeSet).mpr hle
  have hfin : Fintype τ.edgeSet := ((Set.toFinite G.edgeSet).subset hsub).fintype
  have hcard := @SimpleGraph.IsTree.card_edgeFinset V τ _ hfin hτ
  have hcard' : Fintype.card τ.edgeSet + 1 = Fintype.card V := by
    rwa [← SimpleGraph.edgeFinset_card]
  have hle_card : Fintype.card τ.edgeSet ≤ Fintype.card G.edgeSet := by
    rw [← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card]
    exact Finset.card_le_card (by simpa using hsub)
  refine ⟨Finset.univ.map ⟨fun e : τ.edgeSet => (⟨e.1, hsub e.2⟩ : G.edgeSet), ?_⟩,
    ?_, ?_⟩
  · intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · rw [Finset.card_map, Finset.card_univ]
    exact hcard'
  · rw [Finset.card_map, Finset.card_univ]
    exact hle_card

end SimpleGraph

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_mem_cutIndices_of_mem_edgeSet (C : ConnectedComponents M.Carrier)
    {e : Sym2 ↥(E.associatedFactors C)} (he : e ∈ (E.cutIncidenceGraph C).edgeSet) :
    ∃ a : E.cutIndices C, E.cutEnds C a = e := by
  induction e using Sym2.ind with
  | _ A B =>
    rw [SimpleGraph.mem_edgeSet, cutIncidenceGraph, SimpleGraph.fromRel_adj] at he
    rcases he with ⟨-, ⟨a, ha⟩ | ⟨a, ha⟩⟩
    · exact ⟨a, ha⟩
    · exact ⟨a, ha.trans Sym2.eq_swap⟩

noncomputable def treeIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet) : Finset E.tubes.Index := by
  classical
  exact T.image fun e => (Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)).1

theorem treeIndices_subset_cutIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet) :
    E.treeIndices C T ⊆ E.cutIndices C := by
  classical
  intro a ha
  obtain ⟨e, -, he⟩ := Finset.mem_image.mp ha
  rw [← he]
  exact (Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)).2

theorem card_treeIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet) : (E.treeIndices C T).card = T.card := by
  classical
  rw [treeIndices, Finset.card_image_iff]
  intro e _ e' _ heq
  refine Subtype.ext ?_
  have h1 := Classical.choose_spec (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)
  have h2 := Classical.choose_spec (E.exists_mem_cutIndices_of_mem_edgeSet C e'.2)
  have hsub : (Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)) =
      Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e'.2) := Subtype.ext heq
  have hcongr := congrArg (E.cutEnds C) hsub
  rw [h1, h2] at hcongr
  exact hcongr

theorem incidenceCycleRank_eq_card_sub_of_card_add_one (C : ConnectedComponents M.Carrier)
    {T : Finset E.tubes.Index} (hsub : T ⊆ E.cutIndices C)
    (hcard : T.card + 1 = (E.associatedFactors C).ncard) :
    (E.cutIndices C).card - T.card = E.incidenceCycleRank C := by
  have h1 := Finset.card_le_card hsub
  have h2 := E.incidenceCycleRank_add_ncard_associatedFactors C
  omega

theorem incidenceCycleRank_eq_card_sub_treeIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet)
    (hcard : T.card + 1 = (E.associatedFactors C).ncard) :
    (E.cutIndices C).card - (E.treeIndices C T).card = E.incidenceCycleRank C :=
  E.incidenceCycleRank_eq_card_sub_of_card_add_one C
    (E.treeIndices_subset_cutIndices C T) (by rw [E.card_treeIndices C T]; exact hcard)

theorem exists_spanningTreeIndices (C : ConnectedComponents M.Carrier) :
    ∃ S : Finset E.tubes.Index, S ⊆ E.cutIndices C ∧
      S.card + 1 = (E.associatedFactors C).ncard ∧
      (E.cutIndices C).card - S.card = E.incidenceCycleRank C := by
  classical
  obtain hfinV : Fintype ↥(E.associatedFactors C) := (E.associatedFactors_finite C).fintype
  obtain hfinE : Fintype (E.cutIncidenceGraph C).edgeSet := (Set.toFinite _).fintype
  obtain ⟨T, hTcard⟩ := SimpleGraph.exists_spanningTree_edgeSubtype (E.cutIncidenceGraph C)
    (E.cutIncidenceGraph_connected C)
  refine ⟨E.treeIndices C T, E.treeIndices_subset_cutIndices C T, ?_, ?_⟩
  · rw [E.card_treeIndices C T]
    rw [← Set.fintypeCard_eq_ncard]
    exact hTcard.1
  · exact E.incidenceCycleRank_eq_card_sub_treeIndices C T
      (by rw [← Set.fintypeCard_eq_ncard]; exact hTcard.1)

def sphericalTreeGluing (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier) (T : Finset E.tubes.Index), T ⊆ E.cutIndices C →
    T.card + 1 = (E.associatedFactors C).ncard →
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++
          List.replicate ((E.cutIndices C).card - T.card) S)).toClosedOrientedManifold)

theorem sphericalTreeGluing_of_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.sphericalGraphSumRealization S) :
    E.sphericalTreeGluing S := by
  intro C T hsub hcard
  rw [E.incidenceCycleRank_eq_card_sub_of_card_add_one C hsub hcard]
  exact h C

theorem orientedDiffeomorph_finiteConnectedSum_canonicalEnumeration_of_cutIndices_eq_empty
    (hr : E.NoTubeRealization) (C : ConnectedComponents M.Carrier)
    (hC : E.cutIndices C = ∅) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) := by
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
  obtain ⟨K, hKlen, -, hdiff⟩ :=
    E.componentConnectedSumDecomposition_of_cutIndices_eq_empty hr C hC (E.canonicalEnumeration C)
      (E.completeEnumeration_canonicalEnumeration C)
  have hlenL : (E.canonicalEnumeration C).length = 1 := by
    rw [E.length_canonicalEnumeration C, hN, Set.ncard_singleton]
  have hK0 : K.length = 0 := by
    rw [Finset.card_eq_zero.mpr hC, hlenL] at hKlen
    omega
  obtain rfl : K = [] := List.eq_nil_of_length_eq_zero hK0
  simpa using hdiff

theorem sphericalGraphSumRealization_of_sphericalTreeGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.sphericalTreeGluing S) :
    E.sphericalGraphSumRealization S := by
  intro C
  by_cases hC : E.cutIndices C = ∅
  · have h2 := E.incidenceCycleRank_add_ncard_associatedFactors C
    obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
    rw [hN, Set.ncard_singleton, Finset.card_eq_zero.mpr hC] at h2
    have hcyc : E.incidenceCycleRank C = 0 := by omega
    have hsub : (∅ : Finset E.tubes.Index) ⊆ E.cutIndices C := by rw [hC]
    have hcard : (∅ : Finset E.tubes.Index).card + 1 = (E.associatedFactors C).ncard := by
      rw [hN, Set.ncard_singleton]
      simp
    have hmem := h C ∅ hsub hcard
    simpa [hcyc, Finset.card_eq_zero.mpr hC] using hmem
  · obtain ⟨T, hTsub, hTcard, -⟩ := E.exists_spanningTreeIndices C
    have hmem := h C T hTsub hTcard
    rwa [E.incidenceCycleRank_eq_card_sub_of_card_add_one C hTsub hTcard] at hmem

theorem sphericalTreeGluing_iff_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.sphericalTreeGluing S ↔ E.sphericalGraphSumRealization S :=
  ⟨E.sphericalGraphSumRealization_of_sphericalTreeGluing S,
    E.sphericalTreeGluing_of_sphericalGraphSumRealization S⟩

theorem graphSumRealization_of_sphericalTreeGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.sphericalTreeGluing S) : E.graphSumRealization :=
  E.graphSumRealization_of_componentConnectedSumDecomposition
    (E.componentConnectedSumDecomposition_of_sphericalGraphSumRealization S hS
      (E.sphericalGraphSumRealization_of_sphericalTreeGluing S h))

theorem sphericalTreeGluing_of_noTubeRealization_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3) (hr : E.NoTubeRealization)
    (hC : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.sphericalTreeGluing S := by
  intro C T hsub hcard
  have hT : T = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    have hmem := hsub ha
    rw [hC C] at hmem
    exact Finset.notMem_empty a hmem
  subst hT
  have h2 := E.incidenceCycleRank_add_ncard_associatedFactors C
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C (hC C)
  rw [hN, Set.ncard_singleton, Finset.card_eq_zero.mpr (hC C)] at h2
  have hcyc : E.incidenceCycleRank C = 0 := by omega
  simpa [hcyc, Finset.card_eq_zero.mpr (hC C)] using
    E.orientedDiffeomorph_finiteConnectedSum_canonicalEnumeration_of_cutIndices_eq_empty
      hr C (hC C)

theorem sphericalTreeGluing_of_isEmpty_index [IsEmpty E.tubes.Index]
    (hr : E.NoTubeRealization) (S : ConnectedClosedOrientedManifold.{u} 3)
    (hS : isSphereTwoTimesCircleFactor S) : E.sphericalTreeGluing S :=
  E.sphericalTreeGluing_of_sphericalGraphSumRealization S
    (E.sphericalGraphSumRealization_of_isEmpty_index hr S hS)

theorem incidenceCycleRank_ne_card_of_one_lt_ncard_associatedFactors
    (C : ConnectedComponents M.Carrier) (h : 1 < (E.associatedFactors C).ncard) :
    E.incidenceCycleRank C ≠ (E.cutIndices C).card := by
  have h1 := E.incidenceCycleRank_add_ncard_associatedFactors C
  have h2 := E.ncard_associatedFactors_le_card_cutIndices_add_one C
  omega

theorem incidenceCycleRank_eq_zero_or_eq_one_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (hcard : (E.cutIndices C).card = 1) :
    E.incidenceCycleRank C = 0 ∨ E.incidenceCycleRank C = 1 := by
  have h1 := E.incidenceCycleRank_add_ncard_associatedFactors C
  have h2 := E.ncard_associatedFactors_le_card_cutIndices_add_one C
  have h3 : 1 ≤ (E.associatedFactors C).ncard :=
    Set.ncard_pos (E.associatedFactors_finite C) |>.mpr (E.associatedFactors_nonempty C)
  omega

theorem exists_isTree_le_cutIncidenceGraph (C : ConnectedComponents M.Carrier) :
    ∃ τ : SimpleGraph ↥(E.associatedFactors C), τ ≤ E.cutIncidenceGraph C ∧ τ.IsTree :=
  (E.cutIncidenceGraph_connected C).exists_isTree_le

theorem length_canonicalEnumeration_eq_one_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    (E.canonicalEnumeration C).length = 1 := by
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
  rw [E.length_canonicalEnumeration C, hN, Set.ncard_singleton]

end SphericalCutCapTransition

end DifferentialGeometry.Topology

end

end CutCapIncidenceSpanningTree

section CutCapSummandCountTopological

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

private noncomputable def castMulEquiv
    {Φ : ConnectedClosedOrientedManifold.{u} 3 → Type u} [∀ M, Group (Φ M)]
    {A B : ConnectedClosedOrientedManifold.{u} 3} (h : A = B) : Φ A ≃* Φ B :=
  h ▸ MulEquiv.refl (Φ A)

private noncomputable def piFinSuccMulEquiv {n : ℕ} (β : Fin (n + 1) → Type u)
    [∀ i, Group (β i)] :
    β 0 × (∀ i : Fin n, β i.succ) ≃* (∀ i : Fin (n + 1), β i) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_mul' p q := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

private noncomputable def constPiReindexMulEquiv {m n : ℕ} (h : m = n) (Ψ : Type u) [Group Ψ] :
    (Fin m → Ψ) ≃* (Fin n → Ψ) :=
  h ▸ MulEquiv.refl (Fin m → Ψ)

private noncomputable def piAppendMulEquiv (Φ : ConnectedClosedOrientedManifold.{u} 3 → Type u)
    [∀ M, Group (Φ M)] :
    ∀ (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
      (∀ i : Fin (L ++ K).length, Φ ((L ++ K).get i)) ≃*
        (∀ i : Fin L.length, Φ (L.get i)) × (∀ i : Fin K.length, Φ (K.get i))
  | [], K =>
      { toFun := fun a => (1, a)
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext (funext fun i => Fin.elim0 i) rfl
        map_mul' := fun _ _ => Prod.ext (funext fun i => (one_mul _).symm) rfl }
  | a :: t, K => by
      refine (piFinSuccMulEquiv (fun i : Fin ((t ++ K).length + 1) =>
        Φ ((a :: (t ++ K)).get i))).symm.trans ?_
      refine (MulEquiv.prodCongr (MulEquiv.refl (Φ a)) (piAppendMulEquiv Φ t K)).trans ?_
      refine (MulEquiv.prodAssoc).symm.trans ?_
      exact MulEquiv.prodCongr
        (piFinSuccMulEquiv (fun i : Fin (t.length + 1) => Φ ((a :: t).get i)))
        (MulEquiv.refl _)

theorem abelianization_fundamentalGroup_of_isSphereTwoTimesCircleFactor
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S) :
    Nonempty (Group.Abelianization (FundamentalGroup S.Carrier (chosenPoint S)) ≃*
      Multiplicative ℤ) := by
  obtain ⟨f, -⟩ := hS
  have hh : S.Carrier ≃ₜ sphereTwoTimesCircleLift.Carrier :=
    f.toHomeomorph.trans (Homeomorph.ulift (X := SphereTwoTimesCircle)).symm
  have hx : hh (hh.symm (chosenPoint sphereTwoTimesCircleLift)) =
      chosenPoint sphereTwoTimesCircleLift :=
    hh.apply_symm_apply _
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (chosenPoint S)
      (hh.symm (chosenPoint sphereTwoTimesCircleLift))).abelianizationCongr.trans
    ((fundamentalGroupMulEquivOfHomotopyEquiv hh.toHomotopyEquiv
        (hh.symm (chosenPoint sphereTwoTimesCircleLift))
        (chosenPoint sphereTwoTimesCircleLift) hx).abelianizationCongr.trans
      (abelianization_fundamentalGroup_sphereTwoTimesCircleLift).some)⟩

private noncomputable def replicatePiMulEquiv
    (S : ConnectedClosedOrientedManifold.{u} 3) (b : ℕ) :
    (∀ j : Fin (List.replicate b S).length,
        Group.Abelianization (FundamentalGroup ((List.replicate b S).get j).Carrier
          (chosenPoint ((List.replicate b S).get j)))) ≃*
      (Fin b → Group.Abelianization (FundamentalGroup S.Carrier (chosenPoint S))) :=
  (MulEquiv.piCongrRight fun j =>
      castMulEquiv
        (Φ := fun M : ConnectedClosedOrientedManifold.{u} 3 =>
          Group.Abelianization (FundamentalGroup M.Carrier (chosenPoint M))) (by
        rw [List.get_eq_getElem]
        exact List.getElem_replicate j.isLt)).trans
    (constPiReindexMulEquiv (List.length_replicate (a := S) (n := b))
      (Group.Abelianization (FundamentalGroup S.Carrier (chosenPoint S))))

theorem abelianization_fundamentalGroup_finiteConnectedSum_append_replicate
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S) (b : ℕ) :
    Nonempty (Group.Abelianization (FundamentalGroup
        (finiteConnectedSum (L ++ List.replicate b S)).Carrier
        (chosenPoint (finiteConnectedSum (L ++ List.replicate b S)))) ≃*
      Group.Abelianization (FundamentalGroup (finiteConnectedSum L).Carrier
        (chosenPoint (finiteConnectedSum L))) × (Fin b → Multiplicative ℤ)) := by
  have hfree := (abelianization_fundamentalGroup_finiteConnectedSum_freeProduct
      (L ++ List.replicate b S)
      (fun i => chosenPoint ((L ++ List.replicate b S).get i))
      (chosenPoint (finiteConnectedSum (L ++ List.replicate b S)))).some
  have hsplit := piAppendMulEquiv (fun M : ConnectedClosedOrientedManifold.{u} 3 =>
      Group.Abelianization (FundamentalGroup M.Carrier (chosenPoint M))) L (List.replicate b S)
  have hleft := (abelianization_fundamentalGroup_finiteConnectedSum_freeProduct L
      (fun i => chosenPoint (L.get i)) (chosenPoint (finiteConnectedSum L))).some.symm
  have hrep := replicatePiMulEquiv S b
  have hSiso := MulEquiv.piCongrRight fun _ : Fin b =>
    (abelianization_fundamentalGroup_of_isSphereTwoTimesCircleFactor hS).some
  exact ⟨hfree.trans (hsplit.trans ((MulEquiv.prodCongr hleft hrep).trans
    (MulEquiv.prodCongr
      (MulEquiv.refl (Group.Abelianization (FundamentalGroup (finiteConnectedSum L).Carrier
        (chosenPoint (finiteConnectedSum L))))) hSiso)))⟩

theorem moduleFinite_abelianizationFundamentalGroup_standardThreeSphereLift
    (p : standardThreeSphereLift.{u}.Carrier) :
    Module.Finite ℤ (Additive (Group.Abelianization
      (FundamentalGroup standardThreeSphereLift.{u}.Carrier p))) := by
  have hsc : SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier :=
    (Homeomorph.ulift (X := SphereThree)).toHomotopyEquiv.simplyConnectedSpace
  have hsub : Subsingleton (Group.Abelianization
      (FundamentalGroup standardThreeSphereLift.{u}.Carrier p)) :=
    (show Function.Surjective (Group.Abelianization.of :
        FundamentalGroup standardThreeSphereLift.{u}.Carrier p → _) from
      Quot.mk_surjective).subsingleton
  exact @Module.Finite.of_finite ℤ
    (Additive (Group.Abelianization (FundamentalGroup standardThreeSphereLift.{u}.Carrier p)))
    _ _ _ (@Finite.of_subsingleton _ hsub)

theorem moduleFinite_abelianizationFundamentalGroup_sphereTwoTimesCircleLift
    (p : sphereTwoTimesCircleLift.Carrier) :
    Module.Finite ℤ (Additive (Group.Abelianization
      (FundamentalGroup sphereTwoTimesCircleLift.Carrier p))) := by
  have h₁ : Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier p) ≃*
      Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier
        (chosenPoint sphereTwoTimesCircleLift)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected p
      (chosenPoint sphereTwoTimesCircleLift)).abelianizationCongr
  have h₂ : Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier
      (chosenPoint sphereTwoTimesCircleLift)) ≃* Multiplicative ℤ :=
    (abelianization_fundamentalGroup_sphereTwoTimesCircleLift).some
  exact Module.Finite.equiv (AddEquiv.toIntLinearEquiv
    (MulEquiv.toAdditive (h₁.trans h₂))).symm

theorem moduleFinite_abelianizationFundamentalGroup_connectedSum_sphereTwoTimesCircleLift
    (p : (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift).Carrier) :
    Module.Finite ℤ (Additive (Group.Abelianization (FundamentalGroup
      (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift).Carrier p))) := by
  have h₁ : Group.Abelianization (FundamentalGroup
        (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift).Carrier p) ≃*
      Group.Abelianization (FundamentalGroup
        (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift).Carrier
        (chosenPoint (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift))) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected p
      (chosenPoint (connectedSum sphereTwoTimesCircleLift
        sphereTwoTimesCircleLift))).abelianizationCongr
  have h₂ : Group.Abelianization (FundamentalGroup
        (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift).Carrier
        (chosenPoint (connectedSum sphereTwoTimesCircleLift sphereTwoTimesCircleLift))) ≃*
      Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier
          (chosenPoint sphereTwoTimesCircleLift)) ×
        Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier
          (chosenPoint sphereTwoTimesCircleLift)) :=
    (abelianization_fundamentalGroup_connectedSum sphereTwoTimesCircleLift
      sphereTwoTimesCircleLift).some
  have h₃ : Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier
          (chosenPoint sphereTwoTimesCircleLift)) ×
        Group.Abelianization (FundamentalGroup sphereTwoTimesCircleLift.Carrier
          (chosenPoint sphereTwoTimesCircleLift)) ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (abelianization_fundamentalGroup_sphereTwoTimesCircleLift).some.prodCongr
      (abelianization_fundamentalGroup_sphereTwoTimesCircleLift).some
  exact Module.Finite.equiv (AddEquiv.toIntLinearEquiv
    (MulEquiv.toAdditive (h₁.trans (h₂.trans h₃)))).symm

theorem moduleFinite_abelianizationFundamentalGroup_sphericalSpaceFormQuotient
    (G : SphericalSpaceFormGroup) (p : G.manifold.Carrier) :
    Module.Finite ℤ (Additive (Group.Abelianization (FundamentalGroup G.manifold.Carrier p))) := by
  have h : Group.Abelianization (FundamentalGroup G.manifold.Carrier p) ≃*
      Group.Abelianization G.group := (G.fundamentalGroupManifoldEquiv p).abelianizationCongr
  have hfs : Finite (Group.Abelianization G.group) :=
    Finite.of_surjective (fun x : G.group => Group.Abelianization.of x) Quot.mk_surjective
  have hf : Finite (Group.Abelianization (FundamentalGroup G.manifold.Carrier p)) :=
    h.toEquiv.finite_iff.mpr hfs
  exact @Module.Finite.of_finite ℤ
    (Additive (Group.Abelianization (FundamentalGroup G.manifold.Carrier p))) _ _ _ hf

def FinitelyGeneratedAbelianizationFundamentalGroupClosedThreeManifold : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3) (p : M.Carrier),
    Module.Finite ℤ (Additive (Group.Abelianization (FundamentalGroup M.Carrier p)))

theorem exists_mulEquiv_abelianization_fundamentalGroup_of_orientedDiffeomorph
    {A B : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph A.toClosedOrientedManifold
      B.toClosedOrientedManifold)) :
    Nonempty (Group.Abelianization (FundamentalGroup A.Carrier (chosenPoint A)) ≃*
      Group.Abelianization (FundamentalGroup B.Carrier (chosenPoint B))) := by
  obtain ⟨ρ⟩ := h
  have hh : A.Carrier ≃ₜ B.Carrier := ρ.1.toHomeomorph
  have hx : hh (hh.symm (chosenPoint B)) = chosenPoint B := hh.apply_symm_apply _
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (chosenPoint A)
      (hh.symm (chosenPoint B))).abelianizationCongr.trans
    (fundamentalGroupMulEquivOfHomotopyEquiv hh.toHomotopyEquiv (hh.symm (chosenPoint B))
      (chosenPoint B) hx).abelianizationCongr⟩

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem sphericalSummandExponentUnique_of_finitelyGeneratedAbelianizationFundamentalGroup
    (hfin : FinitelyGeneratedAbelianizationFundamentalGroupClosedThreeManifold.{u})
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S) :
    E.sphericalSummandExponentUnique S := by
  intro C b b' hb hb'
  have hdiff : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (E.canonicalEnumeration C ++ List.replicate b S)).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate b' S)).toClosedOrientedManifold) :=
    ⟨hb.some.symm.trans hb'.some⟩
  have hH := (exists_mulEquiv_abelianization_fundamentalGroup_of_orientedDiffeomorph hdiff).some
  have hsplitb := (abelianization_fundamentalGroup_finiteConnectedSum_append_replicate
    (E.canonicalEnumeration C) S hS b).some
  have hsplitb' := (abelianization_fundamentalGroup_finiteConnectedSum_append_replicate
    (E.canonicalEnumeration C) S hS b').some
  have hfing : Module.Finite ℤ (Additive (Group.Abelianization (FundamentalGroup
      (finiteConnectedSum (E.canonicalEnumeration C)).Carrier
      (chosenPoint (finiteConnectedSum (E.canonicalEnumeration C)))))) :=
    hfin (finiteConnectedSum (E.canonicalEnumeration C))
      (chosenPoint (finiteConnectedSum (E.canonicalEnumeration C)))
  exact @DifferentialGeometry.Algebra.Module.nat_eq_of_mulEquiv_prod_fin_multiplicativeInt
    (Group.Abelianization (FundamentalGroup (finiteConnectedSum (E.canonicalEnumeration C)).Carrier
      (chosenPoint (finiteConnectedSum (E.canonicalEnumeration C))))) _ hfing _ _
    (hsplitb.symm.trans (hH.trans hsplitb'))

theorem cutCapSummandCountDetermined_of_sphericalGraphSumRealization_of_finitelyGenerated
    (hfin : FinitelyGeneratedAbelianizationFundamentalGroupClosedThreeManifold.{u})
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (hex : E.sphericalGraphSumRealization S) : E.cutCapSummandCountDetermined :=
  E.cutCapSummandCountDetermined_of_sphericalGraphSumRealization_of_sphericalSummandExponentUnique
    hS hex (E.sphericalSummandExponentUnique_of_finitelyGeneratedAbelianizationFundamentalGroup
      hfin hS)

end SphericalCutCapTransition

end DifferentialGeometry.Topology

end

end CutCapSummandCountTopological
