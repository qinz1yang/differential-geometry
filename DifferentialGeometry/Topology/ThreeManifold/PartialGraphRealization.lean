module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import DifferentialGeometry.Topology.ThreeManifold.CutCapGraphSumFrontier
public import DifferentialGeometry.Topology.ThreeManifold.CutCapSpanning
public import DifferentialGeometry.Topology.ThreeManifold.CutCapLocalReconstructionReduction
public import DifferentialGeometry.Topology.ThreeManifold.CutCapSphericalSummandCompletionReduction
public import DifferentialGeometry.Topology.ThreeManifold.CutCapCappedPresentationRealization
public import DifferentialGeometry.Topology.ThreeManifold.CutCapCutSphericalGraphSumRealization

@[expose] public section

section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutComponentSingleTubeGluing : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), (E.cutIndices C).card = 1 →
    ∃ K : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.canonicalEnumeration C ++ K)).toClosedOrientedManifold)

theorem cutComponentSingleTubeGluing_of_cutComponentGluing (h : E.cutComponentGluing) :
    E.cutComponentSingleTubeGluing := by
  intro C hcard
  refine (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mp h) C ?_
  rintro h0
  rw [h0] at hcard
  simp at hcard

theorem cutComponentGluing_of_cutComponentSingleTubeGluing_of_card_cutIndices_eq_one
    (hcard : ∀ C : ConnectedComponents M.Carrier,
      E.cutIndices C ≠ ∅ → (E.cutIndices C).card = 1)
    (h : E.cutComponentSingleTubeGluing) : E.cutComponentGluing := by
  intro C hC L hL
  obtain ⟨K, hKfac, hdiff⟩ := h C (hcard C hC)
  have hp := (E.completeEnumeration_perm hL
    (E.completeEnumeration_canonicalEnumeration C)).append_right K
  obtain ⟨σ⟩ := finiteConnectedSum_perm hp
  exact ⟨K, hKfac, hdiff.map fun ρ => ρ.trans σ.symm⟩

theorem cutComponentGluing_of_cutComponentSingleTubeGluing_of_subsingleton_index
    [Subsingleton E.tubes.Index] (h : E.cutComponentSingleTubeGluing) :
    E.cutComponentGluing :=
  E.cutComponentGluing_of_cutComponentSingleTubeGluing_of_card_cutIndices_eq_one
    (fun _ hC => le_antisymm
      (Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC))) h

theorem cutComponentGluing_iff_cutComponentSingleTubeGluing_of_subsingleton_index
    [Subsingleton E.tubes.Index] :
    E.cutComponentGluing ↔ E.cutComponentSingleTubeGluing :=
  ⟨E.cutComponentSingleTubeGluing_of_cutComponentGluing,
    E.cutComponentGluing_of_cutComponentSingleTubeGluing_of_subsingleton_index⟩

theorem cutEndFactor_ne_of_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) (h2 : (E.associatedFactors C).ncard = 2) :
    E.cutEndFactor C a false sphereBasePoint ≠
      E.cutEndFactor C a true sphereBasePoint := by
  intro hEq
  classical
  have hfinV : Fintype ↥(E.associatedFactors C) := (E.associatedFactors_finite C).fintype
  have hfinE : (E.cutIncidenceGraph C).edgeSet.Finite := Set.toFinite _
  have hpos : 0 < (E.cutIncidenceGraph C).edgeSet.ncard := by
    have h := (E.cutIncidenceGraph_connected C).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h2] at h
    omega
  obtain ⟨e, he⟩ := (Set.ncard_pos hfinE).mp hpos
  obtain ⟨a', ha'⟩ := E.exists_mem_cutIndices_of_mem_edgeSet C he
  have haa : a' = a := Subtype.ext
    (Finset.card_le_one.mp (le_of_eq hcard) a' a'.2 a a.2)
  rw [← ha'] at he
  rw [haa] at he
  have hadj : (E.cutIncidenceGraph C).Adj
      (E.cutEndFactor C a false sphereBasePoint)
      (E.cutEndFactor C a true sphereBasePoint) :=
    (SimpleGraph.mem_edgeSet _).mp he
  exact SimpleGraph.irrefl (E.cutIncidenceGraph C) (hEq ▸ hadj)

theorem cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.cutEndFactor C a false sphereBasePoint =
        E.cutEndFactor C a true sphereBasePoint ↔
      (E.associatedFactors C).ncard = 1 := by
  constructor
  · intro hEq
    rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
    · exact h1
    · exact absurd hEq
        (E.cutEndFactor_ne_of_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
          C a hcard h2)
  · intro h1
    obtain ⟨N, hN⟩ := Set.ncard_eq_one.mp h1
    have hf : (E.cutEndFactor C a false sphereBasePoint :
        ConnectedClosedOrientedManifold.{u} 3) = N :=
      Set.mem_singleton_iff.mp (Set.mem_of_subset_of_mem hN.le
        (E.cutEndFactor C a false sphereBasePoint).2)
    have ht : (E.cutEndFactor C a true sphereBasePoint :
        ConnectedClosedOrientedManifold.{u} 3) = N :=
      Set.mem_singleton_iff.mp (Set.mem_of_subset_of_mem hN.le
        (E.cutEndFactor C a true sphereBasePoint).2)
    exact Subtype.ext (hf.trans ht.symm)

theorem cutEndFactor_ne_iff_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.cutEndFactor C a false sphereBasePoint ≠
        E.cutEndFactor C a true sphereBasePoint ↔
      (E.associatedFactors C).ncard = 2 := by
  constructor
  · intro hne
    rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
    · exact absurd
        ((E.cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one
          C a hcard).mpr h1) hne
    · exact h2
  · intro h2 hEq
    have h1 := (E.cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one
      C a hcard).mp hEq
    omega

theorem incidenceCycleRank_eq_one_iff_cutEndFactor_eq_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.incidenceCycleRank C = 1 ↔
      E.cutEndFactor C a false sphereBasePoint =
        E.cutEndFactor C a true sphereBasePoint := by
  rw [E.cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one C a hcard]
  have h := E.incidenceCycleRank_add_ncard_associatedFactors C
  constructor <;> intro h1 <;> omega

theorem incidenceCycleRank_eq_zero_iff_cutEndFactor_ne_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.incidenceCycleRank C = 0 ↔
      E.cutEndFactor C a false sphereBasePoint ≠
        E.cutEndFactor C a true sphereBasePoint := by
  rw [E.cutEndFactor_ne_iff_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one C a hcard]
  have h := E.incidenceCycleRank_add_ncard_associatedFactors C
  constructor <;> intro h1 <;> omega

theorem cutSphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.cutSphericalGraphSumRealization S := by
  intro C hC
  obtain ⟨b, hb⟩ := (E.cutComponentCanonicalGluing_iff_sphericalSummandCompletion S hS).mp
    (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mp hglue) C hC
  have huniq := (E.cutCapSummandCanonicalCount_iff_sphericalSummandExponentDetermined S hS).mp
    (E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mp hcount)
  rw [huniq C b hb] at hb
  exact hb

theorem cutSphericalGraphSumRealization_singleTube_dichotomy
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.cutSphericalGraphSumRealization S)
    (C : ConnectedComponents M.Carrier) (hcard : (E.cutIndices C).card = 1) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++ [S])).toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) := by
  have hC : E.cutIndices C ≠ ∅ := by
    rintro h0
    rw [h0] at hcard
    simp at hcard
  have hb := h C hC
  rcases E.incidenceCycleRank_eq_zero_or_eq_one_of_card_cutIndices_eq_one C hcard with h0 | h1
  · right
    rw [h0] at hb
    simpa using hb
  · left
    rw [h1] at hb
    simpa using hb

theorem exists_cutIndices_card_eq_one_of_subsingleton_index
    [Subsingleton E.tubes.Index] (h : Nonempty E.tubes.Index) :
    ∃ C : ConnectedComponents M.Carrier, (E.cutIndices C).card = 1 := by
  obtain ⟨C, hC⟩ := E.exists_cutIndices_ne_empty_of_nonempty_index h
  exact ⟨C, le_antisymm
    (Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b)
    (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC))⟩

theorem cutComponentSingleTubeGluing_of_forall_cutIndices_eq_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutComponentSingleTubeGluing := by
  intro C hcard
  rw [h C] at hcard
  simp at hcard

theorem cutComponentGluing_and_cutComponentSingleTubeGluing_of_isEmpty_index
    [IsEmpty E.tubes.Index] :
    E.cutComponentGluing ∧ E.cutComponentSingleTubeGluing :=
  ⟨E.cutComponentGluing_of_forall_cutIndices_eq_empty
      fun C => E.cutIndices_eq_empty_of_isEmpty_index C,
    E.cutComponentSingleTubeGluing_of_forall_cutIndices_eq_empty
      fun C => E.cutIndices_eq_empty_of_isEmpty_index C⟩

end SphericalCutCapTransition

end DifferentialGeometry.Topology

end

end
section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace ClosedOrientedManifold

def componentSeparated (X : ClosedOrientedManifold.{u} 3) : Prop :=
  Function.Injective X.component

theorem componentSeparated_of_preconnected (X : ClosedOrientedManifold.{u} 3)
    [PreconnectedSpace X.Carrier] : componentSeparated X :=
  fun _ _ _ => Subsingleton.elim _ _

theorem componentSeparated_of_subtype_cast_val_eq (X : ClosedOrientedManifold.{u} 3)
    (h : ∀ (s t : Set X.Carrier) (H : (↥s : Type u) = ↥t) (x : ↥s),
      ((cast H x : ↥t) : X.Carrier) = x) :
    componentSeparated X := by
  intro c c' hcc
  have hC : (↥(componentSet X c) : Type u) = ↥(componentSet X c') :=
    congrArg (fun Y : ConnectedClosedOrientedManifold.{u} 3 => Y.Carrier) hcc
  have hset : componentSet X c = componentSet X c' := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have hmem : ((cast hC ⟨x, hx⟩ : ↥(componentSet X c')) : X.Carrier) ∈
          componentSet X c' := (cast hC ⟨x, hx⟩).2
      rwa [h _ _ hC ⟨x, hx⟩] at hmem
    · have hmem : ((cast hC.symm ⟨x, hx⟩ : ↥(componentSet X c)) : X.Carrier) ∈
          componentSet X c := (cast hC.symm ⟨x, hx⟩).2
      rwa [h _ _ hC.symm ⟨x, hx⟩] at hmem
  obtain ⟨x, hx⟩ := componentSet_nonempty X c
  have hx' : x ∈ componentSet X c' := hset ▸ hx
  exact ((mem_componentSet X c x).mp hx).symm.trans ((mem_componentSet X c' x).mp hx')

end ClosedOrientedManifold

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

noncomputable def cappedCutPieceSummands (C : ConnectedComponents M.Carrier) :
    List (ConnectedClosedOrientedManifold.{u} 3) :=
  (E.cappedCutPieceEnumeration C).map fun D => E.capped.component D.1

theorem mem_cappedCutPieceSummands_iff (C : ConnectedComponents M.Carrier)
    (N : ConnectedClosedOrientedManifold.{u} 3) :
    N ∈ E.cappedCutPieceSummands C ↔
      ∃ D : E.cappedCutComponents C, E.capped.component D.1 = N := by
  rw [cappedCutPieceSummands, List.mem_map]
  exact ⟨fun ⟨D, _, hD⟩ => ⟨D, hD⟩,
    fun ⟨D, hD⟩ => ⟨D, E.mem_cappedCutPieceEnumeration C D, hD⟩⟩

theorem exists_orientedDiffeomorph_cappedCutPiece_cappedFactor
    (C : ConnectedComponents M.Carrier) (D : E.cappedCutComponents C) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component D.1).toClosedOrientedManifold
      (E.cappedFactor C D).toClosedOrientedManifold) := by
  have hD := (Classical.choose_spec D.2).2
  have h := E.cappedPresentationRealization (Classical.choose D.2)
  rwa [hD] at h

theorem exists_orientedDiffeomorph_cappedCutPiece_of_presentation_eq_inl
    (C : ConnectedComponents M.Carrier) (D : E.cappedCutComponents C) (x : E.tubes.core)
    (hxD : ConnectedComponents.mk (E.capping.coreInclusion x) = D.1) (q : Q.Carrier)
    (hq : E.presentation (E.capping.coreInclusion x) = Sum.inl q) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component D.1).toClosedOrientedManifold
      (Q.component (ConnectedComponents.mk q)).toClosedOrientedManifold) := by
  obtain ⟨ρ⟩ := E.cappedRetainedPresentationRealization x q hq
  rw [hxD] at ρ
  exact ⟨ρ⟩

theorem exists_orientedDiffeomorph_cappedCutPiece_of_presentation_eq_inr
    (C : ConnectedComponents M.Carrier) (D : E.cappedCutComponents C) (x : E.tubes.core)
    (hxD : ConnectedComponents.mk (E.capping.coreInclusion x) = D.1) (d : E.discarded.Carrier)
    (hd : E.presentation (E.capping.coreInclusion x) = Sum.inr d) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component D.1).toClosedOrientedManifold
      (E.discarded.component (ConnectedComponents.mk d)).toClosedOrientedManifold) := by
  obtain ⟨ρ⟩ := E.cappedDiscardedPresentationRealization x d hd
  rw [hxD] at ρ
  exact ⟨ρ⟩

private theorem forall₂_map_map_of {α β : Type*} (R : β → β → Prop) (f g : α → β) :
    ∀ l : List α, (∀ a, R (f a) (g a)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => List.Forall₂.nil
  | a :: l, h => List.Forall₂.cons (h a) (forall₂_map_map_of R f g l h)

private theorem forall₂_append {β : Type*} {R : β → β → Prop} :
    ∀ {l₁ l₂ l₃ l₄ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | _, _, _, _, List.Forall₂.nil, h₂ => h₂
  | _, _, _, _, List.Forall₂.cons ha ht, h₂ => List.Forall₂.cons ha (forall₂_append ht h₂)

private theorem forall₂_self {β : Type*} {R : β → β → Prop} (h : ∀ a, R a a) :
    ∀ l : List β, List.Forall₂ R l l
  | [] => List.Forall₂.nil
  | a :: l => List.Forall₂.cons (h a) (forall₂_self h l)

theorem forall₂_cappedCutPieceSummands_cappedCutPieceFactors
    (C : ConnectedComponents M.Carrier) :
    List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        A.toClosedOrientedManifold B.toClosedOrientedManifold))
      (E.cappedCutPieceSummands C) (E.cappedCutPieceFactors C) :=
  forall₂_map_map_of _ _ _
    (E.cappedCutPieceEnumeration C) fun D =>
      E.exists_orientedDiffeomorph_cappedCutPiece_cappedFactor C D

theorem exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceSummands
    (C : ConnectedComponents M.Carrier) (K : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (E.cappedCutPieceSummands C ++ K)).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceFactors C ++ K)).toClosedOrientedManifold) :=
  DifferentialGeometry.Topology.finiteConnectedSum_orientedDiffeomorph_of_forall₂
    (forall₂_append (E.forall₂_cappedCutPieceSummands_cappedCutPieceFactors C)
      (forall₂_self (fun A =>
        ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold⟩) K))

def cutComponentPiece (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ → ∃ b : ℕ,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceSummands C ++
        List.replicate b S)).toClosedOrientedManifold)

theorem cutComponentPieceDecomposition_of_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.cutComponentPieceGluing S) :
    E.cutComponentPiece S := by
  intro C hC
  obtain ⟨b, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := E.exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceSummands C
    (List.replicate b S)
  exact ⟨b, ⟨ρ.trans σ.symm⟩⟩

theorem cutComponentPieceGluing_of_cutComponentPiece
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.cutComponentPiece S) :
    E.cutComponentPieceGluing S := by
  intro C hC
  obtain ⟨b, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := E.exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceSummands C
    (List.replicate b S)
  exact ⟨b, ⟨ρ.trans σ⟩⟩

theorem cutComponentPieceDecomposition_iff_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.cutComponentPiece S ↔ E.cutComponentPieceGluing S :=
  ⟨E.cutComponentPieceGluing_of_cutComponentPiece S,
    E.cutComponentPieceDecomposition_of_cutComponentPieceGluing S⟩

theorem sphericalSummandCompletion_of_cutComponentPiece
    (S : ConnectedClosedOrientedManifold.{u} 3) (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) (hC : E.cutIndices C ≠ ∅)
    (h : E.cutComponentPiece S) : ∃ b : ℕ,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++
          List.replicate b S)).toClosedOrientedManifold) :=
  E.sphericalSummandCompletion_of_cutComponentPieceGluing S C hinj hC
    ((E.cutComponentPieceDecomposition_iff_cutComponentPieceGluing S).mp h)

theorem cutComponentPieceDecomposition_iff_sphericalSummandCompletion
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C)) :
    E.cutComponentPiece S ↔ E.sphericalSummandCompletion S :=
  (E.cutComponentPieceDecomposition_iff_cutComponentPieceGluing S).trans
    (E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).symm

theorem cutComponentPieceDecomposition_of_cutSphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutSphericalGraphSumRealization S) : E.cutComponentPiece S :=
  (E.cutComponentPieceDecomposition_iff_cutComponentPieceGluing S).mpr
    (E.cutComponentPieceGluing_of_cutSphericalGraphSumRealization S hinj h)

theorem cutSphericalGraphSumRealization_of_cutComponentPieceDecomposition_of_exponentDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutComponentPiece S) (hdet : E.sphericalSummandExponentDetermined S) :
    E.cutSphericalGraphSumRealization S :=
  E.cutSphericalGraphSumRealization_of_cutComponentPieceGluing_of_exponentDetermined S hinj
    ((E.cutComponentPieceDecomposition_iff_cutComponentPieceGluing S).mp h) hdet

theorem cutComponentPieceDecomposition_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutComponentPiece S :=
  fun C hC => absurd (h C) hC

theorem cutComponentPieceDecomposition_of_isEmpty_index [IsEmpty E.tubes.Index]
    (S : ConnectedClosedOrientedManifold.{u} 3) : E.cutComponentPiece S :=
  E.cutComponentPieceDecomposition_of_forall_cutIndices_eq_empty S
    fun C => E.cutIndices_eq_empty_of_isEmpty_index C

theorem cutComponentPieceDecomposition_iff_of_orientedDiffeomorph
    {S S' : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      S.toClosedOrientedManifold S'.toClosedOrientedManifold)) :
    E.cutComponentPiece S ↔ E.cutComponentPiece S' :=
  (E.cutComponentPieceDecomposition_iff_cutComponentPieceGluing S).trans
    ((E.cutComponentPieceGluing_iff_of_orientedDiffeomorph h).trans
      (E.cutComponentPieceDecomposition_iff_cutComponentPieceGluing S').symm)

theorem subsingleton_cappedCutComponents_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    Subsingleton (E.cappedCutComponents C) := by
  refine ⟨fun D D' => ?_⟩
  have hspec : ConnectedComponents.mk ((Classical.choose D.2 : E.tubes.core) : M.Carrier) = C ∧
      ConnectedComponents.mk (E.capping.coreInclusion (Classical.choose D.2)) = D.1 :=
    Classical.choose_spec D.2
  have hspec' : ConnectedComponents.mk ((Classical.choose D'.2 : E.tubes.core) : M.Carrier) = C ∧
      ConnectedComponents.mk (E.capping.coreInclusion (Classical.choose D'.2)) = D'.1 :=
    Classical.choose_spec D'.2
  refine Subtype.ext ?_
  rw [← hspec.2, ← hspec'.2]
  have himg := E.image_coreComponentSet_eq_componentSet C hC
    (x := Classical.choose D.2) hspec.1
  have hmem : E.capping.coreInclusion (Classical.choose D'.2) ∈
      E.capping.coreInclusion '' E.coreComponentSet C :=
    ⟨Classical.choose D'.2, hspec'.1, rfl⟩
  rw [himg, ClosedOrientedManifold.mem_componentSet] at hmem
  exact hmem.symm

theorem injective_cappedFactor_of_subsingleton
    (C : ConnectedComponents M.Carrier) [Subsingleton (E.cappedCutComponents C)] :
    Function.Injective (E.cappedFactor C) := by
  intro A B _
  exact Subsingleton.elim A B

theorem injective_cappedFactor_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    Function.Injective (E.cappedFactor C) :=
  fun A B _ => (E.subsingleton_cappedCutComponents_of_cutIndices_eq_empty C hC).elim A B

def summandSidesSeparated : Prop :=
  ∀ (c : ConnectedComponents Q.Carrier) (c' : ConnectedComponents E.discarded.Carrier),
    Q.component c ≠ E.discarded.component c'

theorem injective_cappedFactor_of_componentSeparated_of_sidesSeparated
    (hQ : ClosedOrientedManifold.componentSeparated Q)
    (hD : ClosedOrientedManifold.componentSeparated E.discarded)
    (hside : E.summandSidesSeparated) (C : ConnectedComponents M.Carrier) :
    Function.Injective (E.cappedFactor C) := by
  have key : ∀ (p p' : E.tubes.core),
      E.outgoingFactor (E.presentation (E.capping.coreInclusion p)) =
        E.outgoingFactor (E.presentation (E.capping.coreInclusion p')) →
      ConnectedComponents.mk (E.presentation (E.capping.coreInclusion p)) =
        ConnectedComponents.mk (E.presentation (E.capping.coreInclusion p')) := by
    intro p p' hfac
    rcases hp : E.presentation (E.capping.coreInclusion p) with q | d
    · rcases hp' : E.presentation (E.capping.coreInclusion p') with q' | d'
      · have hq : ConnectedComponents.mk q = ConnectedComponents.mk q' := by
          rw [hp, hp'] at hfac
          exact hQ hfac
        exact congrArg (Continuous.connectedComponentsMap continuous_inl) hq
      · rw [hp, hp'] at hfac
        exact absurd hfac (hside _ _)
    · rcases hp' : E.presentation (E.capping.coreInclusion p') with q' | d'
      · rw [hp, hp'] at hfac
        exact absurd hfac.symm (hside _ _)
      · have hq : ConnectedComponents.mk d = ConnectedComponents.mk d' := by
          rw [hp, hp'] at hfac
          exact hD hfac
        exact congrArg (Continuous.connectedComponentsMap continuous_inr) hq
  intro D D' hfac
  have hx := (Classical.choose_spec D.2).2
  have hx' := (Classical.choose_spec D'.2).2
  refine E.cappedCutOutputComponent_injective C ?_
  change E.presentation.continuous.connectedComponentsMap D.1 =
    E.presentation.continuous.connectedComponentsMap D'.1
  rw [← hx, ← hx', Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
  exact key _ _ hfac

noncomputable def cappedCutPieceFactorSet (C : ConnectedComponents M.Carrier) :
    Finset (ConnectedClosedOrientedManifold.{u} 3) := by
  classical
  exact (E.cappedCutPieceFactors C).toFinset

theorem mem_cappedCutPieceFactorSet_iff (C : ConnectedComponents M.Carrier)
    (F : ConnectedClosedOrientedManifold.{u} 3) :
    F ∈ E.cappedCutPieceFactorSet C ↔ F ∈ E.associatedFactors C := by
  classical
  have h : E.cappedCutPieceFactorSet C = (E.cappedCutPieceFactors C).toFinset := rfl
  rw [h, List.mem_toFinset, E.mem_cappedCutPieceFactors_iff]

theorem card_cappedCutPieceFactorSet (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceFactorSet C).card = (E.associatedFactors C).ncard := by
  classical
  have h : E.cappedCutPieceFactorSet C = (E.associatedFactors_finite C).toFinset := by
    ext F
    rw [E.mem_cappedCutPieceFactorSet_iff, Set.Finite.mem_toFinset]
  rw [h, Set.ncard_eq_toFinset_card _ (E.associatedFactors_finite C)]

theorem incidenceCycleRank_add_card_cappedCutPieceFactorSet
    (C : ConnectedComponents M.Carrier) :
    E.incidenceCycleRank C + (E.cappedCutPieceFactorSet C).card = (E.cutIndices C).card + 1 := by
  rw [E.card_cappedCutPieceFactorSet C, E.incidenceCycleRank_add_ncard_associatedFactors C]

noncomputable def cappedCutPieceFactorList (C : ConnectedComponents M.Carrier) :
    List (ConnectedClosedOrientedManifold.{u} 3) := by
  classical
  exact (E.cappedCutPieceFactorSet C).toList

theorem nodup_cappedCutPieceFactorList (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceFactorList C).Nodup := by
  classical
  rw [cappedCutPieceFactorList]
  exact (E.cappedCutPieceFactorSet C).nodup_toList

theorem mem_cappedCutPieceFactorList_iff (C : ConnectedComponents M.Carrier)
    (F : ConnectedClosedOrientedManifold.{u} 3) :
    F ∈ E.cappedCutPieceFactorList C ↔ F ∈ E.associatedFactors C := by
  classical
  rw [cappedCutPieceFactorList, Finset.mem_toList, E.mem_cappedCutPieceFactorSet_iff]

theorem cappedCutPieceFactorList_perm_canonicalEnumeration
    (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceFactorList C).Perm (E.canonicalEnumeration C) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq (E.nodup_cappedCutPieceFactorList C)
    (E.completeEnumeration_canonicalEnumeration C).1 ?_
  ext F
  simp only [List.mem_toFinset]
  exact ⟨fun h => (E.completeEnumeration_canonicalEnumeration C).2.2 F
      ((E.mem_cappedCutPieceFactorList_iff C F).mp h),
    fun h => (E.mem_cappedCutPieceFactorList_iff C F).mpr
      ((E.completeEnumeration_canonicalEnumeration C).2.1 F h)⟩

def cutComponentPieceDistinctGluing (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ → ∃ b : ℕ,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceFactorList C ++
        List.replicate b S)).toClosedOrientedManifold)

theorem cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.cutComponentPieceDistinctGluing S ↔ E.sphericalSummandCompletion S := by
  constructor
  · intro h C hC
    obtain ⟨b, ⟨ρ⟩⟩ := h C hC
    obtain ⟨σ⟩ := finiteConnectedSum_perm
      ((E.cappedCutPieceFactorList_perm_canonicalEnumeration C).append_right
        (List.replicate b S))
    exact ⟨b, ⟨ρ.trans σ⟩⟩
  · intro h C hC
    obtain ⟨b, ⟨ρ⟩⟩ := h C hC
    obtain ⟨σ⟩ := finiteConnectedSum_perm
      ((E.cappedCutPieceFactorList_perm_canonicalEnumeration C).append_right
        (List.replicate b S))
    exact ⟨b, ⟨ρ.trans σ.symm⟩⟩

theorem cutComponentPieceGluing_iff_cutComponentPieceDistinctGluing
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C)) :
    E.cutComponentPieceGluing S ↔ E.cutComponentPieceDistinctGluing S :=
  (E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).symm.trans
    (E.cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion S).symm

theorem cutCoreComponent_ne_of_cutEndFactor_ne
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (z z' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h : E.cutEndFactor C a false z ≠ E.cutEndFactor C a true z') :
    E.cutCoreComponent C a false z ≠ E.cutCoreComponent C a true z' :=
  fun hcomp => h (Subtype.ext (congrArg (E.cappedFactor C) hcomp))

theorem cutEndFactor_mem_cappedCutPieceFactors
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C) (side : Bool)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (E.cutEndFactor C a side z : ConnectedClosedOrientedManifold.{u} 3) ∈
      E.cappedCutPieceFactors C := by
  rw [E.mem_cappedCutPieceFactors_iff]
  exact (E.cutEndFactor C a side z).2

theorem eq_cutEndFactor_false_or_eq_true_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) (A : ↥(E.associatedFactors C)) :
    A = E.cutEndFactor C a false sphereBasePoint ∨
      A = E.cutEndFactor C a true sphereBasePoint := by
  classical
  rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
  · have hsub : ∀ a ∈ E.associatedFactors C, ∀ b ∈ E.associatedFactors C, a = b :=
      (Set.ncard_le_one (E.associatedFactors_finite C)).mp (by omega)
    exact Or.inl (Subtype.ext (hsub A A.2 (E.cutEndFactor C a false sphereBasePoint)
      (E.cutEndFactor C a false sphereBasePoint).2))
  · have hne := E.cutEndFactor_ne_of_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
      C a hcard h2
    have huniv : ({E.cutEndFactor C a false sphereBasePoint,
        E.cutEndFactor C a true sphereBasePoint} : Set ↥(E.associatedFactors C)) = Set.univ := by
      have hcardV : Nat.card ↥(E.associatedFactors C) ≤ 2 := by
        have hle := (E.cutIncidenceGraph_connected C).card_vert_le_card_edgeSet_add_one
        have hedge : Nat.card ↥((E.cutIncidenceGraph C).edgeSet) ≤ 1 := by
          have h := E.ncard_edgeSet_le_card_cutIndices C
          rw [hcard] at h
          simpa only [Nat.card_coe_set_eq] using h
        omega
      have hpair : ({E.cutEndFactor C a false sphereBasePoint,
          E.cutEndFactor C a true sphereBasePoint} : Set ↥(E.associatedFactors C)).ncard = 2 :=
        Set.ncard_pair hne
      let _ : Fintype ↥(E.associatedFactors C) := (E.associatedFactors_finite C).fintype
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
      rw [hpair, Set.ncard_univ]
      exact hcardV
    have hmem : A ∈ ({E.cutEndFactor C a false sphereBasePoint,
        E.cutEndFactor C a true sphereBasePoint} : Set ↥(E.associatedFactors C)) :=
      huniv ▸ Set.mem_univ A
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem

theorem cutComponentPieceDecomposition_of_singleTube_dichotomy
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hcard : ∀ C : ConnectedComponents M.Carrier,
      E.cutIndices C ≠ ∅ → (E.cutIndices C).card = 1)
    (hsphere : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ →
      E.incidenceCycleRank C = 1 →
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.cappedCutPieceSummands C ++
            [S])).toClosedOrientedManifold))
    (hsplit : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ →
      E.incidenceCycleRank C = 0 →
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.cappedCutPieceSummands C)).toClosedOrientedManifold)) :
    E.cutComponentPiece S := by
  intro C hC
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hC
  have h1 := hcard C hC
  by_cases h : E.cutEndFactor C ⟨a, ha⟩ false sphereBasePoint =
      E.cutEndFactor C ⟨a, ha⟩ true sphereBasePoint
  · have hcyc := (E.incidenceCycleRank_eq_one_iff_cutEndFactor_eq_of_card_cutIndices_eq_one
      C ⟨a, ha⟩ h1).mpr h
    exact ⟨1, by simpa using hsphere C hC hcyc⟩
  · have hcyc := (E.incidenceCycleRank_eq_zero_iff_cutEndFactor_ne_of_card_cutIndices_eq_one
      C ⟨a, ha⟩ h1).mpr h
    exact ⟨0, by simpa using hsplit C hC hcyc⟩

end SphericalCutCapTransition

end DifferentialGeometry.Topology

end

end

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Tube" => S2 × Set.Icc (-2 : ℝ) 2

local instance partialGraphClosedCellCharted : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance partialGraphClosedCellIsManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

structure MarkedBall (N : ClosedOrientedManifold.{u} 3) where
  ball : ClosedCell 3 → N.Carrier
  ball_embedding : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ ball
  neighborhood : Set N.Carrier
  isOpen_neighborhood : IsOpen neighborhood
  range_ball_subset_neighborhood : range ball ⊆ neighborhood

namespace MarkedBall

variable {N : ClosedOrientedManifold.{u} 3}

def boundary (B : MarkedBall N) : S2 → N.Carrier := B.ball ∘ sphereToClosedCell

theorem boundary_mem_neighborhood (B : MarkedBall N) (z : S2) : B.boundary z ∈ B.neighborhood :=
  B.range_ball_subset_neighborhood (mem_range_self (sphereToClosedCell z))

end MarkedBall

structure MarkedManifoldGraph where
  Vertex : Type u
  Edge : Type u
  vertexFintype : Fintype Vertex
  edgeFintype : Fintype Edge
  edgeDecidableEq : DecidableEq Edge
  endpoint : Edge → Bool → Vertex
  vertexManifold : Vertex → ConnectedClosedOrientedManifold.{u} 3
  flag : (e : Edge) → (b : Bool) →
    MarkedBall (vertexManifold (endpoint e b)).toClosedOrientedManifold
  flag_neighborhood_disjoint : ∀ (v : Vertex)
      (f f' : {p : Edge × Bool // endpoint p.1 p.2 = v}), f ≠ f' →
      Disjoint (f.2 ▸ (flag f.1.1 f.1.2).neighborhood) (f'.2 ▸ (flag f'.1.1 f'.1.2).neighborhood)
  attach : (e : Edge) → (b : Bool) → S2 → (vertexManifold (endpoint e b)).Carrier
  attach_eq : ∀ (e : Edge) (b : Bool) (z : S2),
    attach e b z = (flag e b).ball (sphereToClosedCell z)

attribute [instance] MarkedManifoldGraph.vertexFintype MarkedManifoldGraph.edgeFintype
  MarkedManifoldGraph.edgeDecidableEq

private theorem reachable_sup_edge_of_walk {V : Type u} {H : SimpleGraph V} {a b : V} :
    ∀ {u v : V}, (H ⊔ SimpleGraph.edge a b).Walk u v →
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable v b) ∨
        (H.Reachable u b ∧ H.Reachable v a)
  | _, _, .nil => Or.inl (SimpleGraph.Reachable.refl _)
  | _, _, .cons hadj p => by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
    have ih := reachable_sup_edge_of_walk p
    rcases hadj with hadj | ⟨hmem, _⟩
    · have huw : H.Reachable _ _ := hadj.reachable
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (huw.trans h)
      · exact Or.inr (Or.inl ⟨huw.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨huw.trans h1, h2⟩)
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h.symm⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2.symm
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h.symm⟩)
        · exact Or.inl h2.symm
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)

private theorem connectedComponents_mk_eq_of_preconnectedSpace {α : Type u} [TopologicalSpace α]
    (h : PreconnectedSpace α) (x y : α) : ConnectedComponents.mk x = ConnectedComponents.mk y :=
  @Subsingleton.elim _ (@ConnectedComponents.subsingleton α inferInstance h) x y

theorem reachable_sup_edge_iff {V : Type u} (H : SimpleGraph V) (a b u v : V) :
    (H ⊔ SimpleGraph.edge a b).Reachable u v ↔
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable v b) ∨
        (H.Reachable u b ∧ H.Reachable v a) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨p⟩ := h
    exact reachable_sup_edge_of_walk p
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · by_cases hab : a = b
      · subst hab
        exact (h1.mono le_sup_left).trans (h2.mono le_sup_left).symm
      · refine (h1.mono le_sup_left).trans ((SimpleGraph.Adj.reachable ?_).trans
          (h2.mono le_sup_left).symm)
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · by_cases hab : a = b
      · subst hab
        exact (h1.mono le_sup_left).trans (h2.mono le_sup_left).symm
      · refine (h1.mono le_sup_left).trans ((SimpleGraph.Adj.reachable ?_).trans
          (h2.mono le_sup_left).symm)
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm hab⟩

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

def source (e : G.Edge) : G.Vertex := G.endpoint e false

def target (e : G.Edge) : G.Vertex := G.endpoint e true

def removedBallSet (S : Finset G.Edge) (v : G.Vertex) : Set (G.vertexManifold v).Carrier :=
  {x | ∃ (e : G.Edge) (_ : e ∈ S) (b : Bool) (h : G.endpoint e b = v),
    x ∈ h ▸ (range (G.flag e b).ball \
      range ((G.flag e b).ball ∘ sphereToClosedCell))}

abbrev puncturedCarrier (S : Finset G.Edge) (v : G.Vertex) : Type u :=
  {x : (G.vertexManifold v).Carrier // x ∉ G.removedBallSet S v}

abbrev cylinderCarrier (_ : G.Edge) : Type := Tube

def gluedEdges (S : Finset G.Edge) : Finset G.Edge := S

def remainingEdges (S : Finset G.Edge) : Finset G.Edge := Sᶜ

theorem mem_gluedEdges (S : Finset G.Edge) (e : G.Edge) : e ∈ G.gluedEdges S ↔ e ∈ S :=
  Iff.rfl

theorem mem_remainingEdges (S : Finset G.Edge) (e : G.Edge) :
    e ∈ G.remainingEdges S ↔ e ∉ S := Finset.mem_compl

theorem remainingEdges_insert (S : Finset G.Edge) (e : G.Edge) :
    G.remainingEdges (insert e S) = (G.remainingEdges S).erase e := by
  ext f
  simp only [remainingEdges, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem mem_remainingEdges_insert (S : Finset G.Edge) (e f : G.Edge) :
    f ∈ G.remainingEdges (insert e S) ↔ f ≠ e ∧ f ∈ G.remainingEdges S := by
  rw [remainingEdges_insert, Finset.mem_erase]

def processedGraph (S : Finset G.Edge) : SimpleGraph G.Vertex :=
  S.sup fun e => SimpleGraph.edge (G.source e) (G.target e)

theorem processedGraph_insert (S : Finset G.Edge) (e : G.Edge) :
    G.processedGraph (insert e S) =
      SimpleGraph.edge (G.source e) (G.target e) ⊔ G.processedGraph S :=
  Finset.sup_insert

theorem processedGraph_mono {S T : Finset G.Edge} (h : S ⊆ T) :
    G.processedGraph S ≤ G.processedGraph T := by
  rw [processedGraph, processedGraph]
  refine Finset.sup_le fun e he => ?_
  exact Finset.le_sup (f := fun e => SimpleGraph.edge (G.source e) (G.target e)) (h he)

theorem processedGraph_reachable_insert (S : Finset G.Edge) (e : G.Edge) (u v : G.Vertex) :
    (G.processedGraph (insert e S)).Reachable u v ↔
      (G.processedGraph S).Reachable u v ∨
        ((G.processedGraph S).Reachable u (G.source e) ∧
          (G.processedGraph S).Reachable v (G.target e)) ∨
        ((G.processedGraph S).Reachable u (G.target e) ∧
          (G.processedGraph S).Reachable v (G.source e)) := by
  rw [G.processedGraph_insert S e, sup_comm]
  exact reachable_sup_edge_iff (G.processedGraph S) (G.source e) (G.target e) u v

theorem reachable_source_target_insert (S : Finset G.Edge) (e : G.Edge) :
    (G.processedGraph (insert e S)).Reachable (G.source e) (G.target e) :=
  (G.processedGraph_reachable_insert S e _ _).mpr
    (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩))

theorem not_reachable_insert_of_not_reachable (S : Finset G.Edge) (e : G.Edge) {u v : G.Vertex}
    (huv : ¬ (G.processedGraph S).Reachable u v)
    (h1 : ¬ (G.processedGraph S).Reachable u (G.source e))
    (h2 : ¬ (G.processedGraph S).Reachable u (G.target e)) :
    ¬ (G.processedGraph (insert e S)).Reachable u v := by
  rw [G.processedGraph_reachable_insert S e]
  rintro (h | ⟨h1', -⟩ | ⟨h1', -⟩)
  exacts [huv h, h1 h1', h2 h1']

abbrev twoVertex (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) : MarkedManifoldGraph.{0} where
  Vertex := Bool
  Edge := PUnit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  edgeDecidableEq := inferInstance
  endpoint := fun _ b => b
  vertexManifold := fun _ => N
  flag := fun _ b => if b then B' else B
  flag_neighborhood_disjoint := fun v f f' hne => by
    refine absurd (Subtype.ext ?_) hne
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact f.2.trans f'.2.symm
  attach := fun _ b => (if b then B' else B).ball ∘ sphereToClosedCell
  attach_eq := fun _ _ _ => rfl

theorem not_reachable_twoVertex_empty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) :
    ¬ ((twoVertex N B B').processedGraph ∅).Reachable false true := by
  rw [show (twoVertex N B B').processedGraph (∅ : Finset PUnit) = ⊥ from Finset.sup_empty,
    SimpleGraph.reachable_bot]
  exact Bool.false_ne_true

theorem reachable_twoVertex_insert (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) :
    ((twoVertex N B B').processedGraph
      (insert PUnit.unit (∅ : Finset PUnit))).Reachable false true :=
  (twoVertex N B B').reachable_source_target_insert ∅ PUnit.unit

end MarkedManifoldGraph

structure PartialRealization (G : MarkedManifoldGraph.{u}) (S : Finset G.Edge) where
  realization : ClosedOrientedManifold.{u} 3
  vertexPiece : (v : G.Vertex) → C(G.puncturedCarrier S v, realization.Carrier)
  cylinderPiece : (e : G.Edge) → e ∈ S → C(G.cylinderCarrier e, realization.Carrier)
  survivingFlag : (e : G.Edge) → e ∉ S → MarkedBall realization
  covers : ∀ x : realization.Carrier,
    (∃ (v : G.Vertex) (y : G.puncturedCarrier S v), vertexPiece v y = x) ∨
    (∃ (e : G.Edge) (he : e ∈ S) (y : G.cylinderCarrier e), cylinderPiece e he y = x)
  survivingFlag_neighborhood_disjoint : ∀ (e e' : G.Edge) (he : e ∉ S) (he' : e' ∉ S), e ≠ e' →
    Disjoint (survivingFlag e he).neighborhood (survivingFlag e' he').neighborhood

namespace PartialRealization

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge} (P : PartialRealization G S)

def survivingFlags (e : {e : G.Edge // e ∉ S}) : MarkedBall P.realization :=
  P.survivingFlag e.1 e.2

def assignedToProcessedComponents : Prop :=
  ∀ (v v' : G.Vertex) (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v'),
    P.vertexPiece v y = P.vertexPiece v' y' → (G.processedGraph S).Reachable v v'

def componentCorrespondence : Prop :=
  ∀ (v v' : G.Vertex) (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v'),
    ConnectedComponents.mk (P.vertexPiece v y) = ConnectedComponents.mk (P.vertexPiece v' y') ↔
      (G.processedGraph S).Reachable v v'

theorem assignedToProcessedComponents_of_componentCorrespondence (h : P.componentCorrespondence) :
    P.assignedToProcessedComponents :=
  fun v v' y y' hv => (h v v' y y').mp (by simpa using congrArg ConnectedComponents.mk hv)

theorem component_eq_of_reachable (h : P.componentCorrespondence) {v v' : G.Vertex}
    (hv : (G.processedGraph S).Reachable v v')
    (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v') :
    ConnectedComponents.mk (P.vertexPiece v y) = ConnectedComponents.mk (P.vertexPiece v' y') :=
  (h v v' y y').mpr hv

theorem component_eq_source_target_insert (e : G.Edge)
    (P : PartialRealization G (insert e S)) (h : P.componentCorrespondence)
    (y : G.puncturedCarrier (insert e S) (G.source e))
    (y' : G.puncturedCarrier (insert e S) (G.target e)) :
    ConnectedComponents.mk (P.vertexPiece (G.source e) y) =
      ConnectedComponents.mk (P.vertexPiece (G.target e) y') :=
  P.component_eq_of_reachable h (G.reachable_source_target_insert S e) y y'

def IsConnectedSumPresentable (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  ∃ b : ℕ, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
    (finiteConnectedSum (Vlist ++ List.replicate b Z)).toClosedOrientedManifold)

def IsPartialInvariant (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  P.IsConnectedSumPresentable Z Vlist ∧ P.componentCorrespondence

end PartialRealization

namespace MarkedManifoldGraph

abbrev oneVertex (N : ConnectedClosedOrientedManifold.{u} 3) : MarkedManifoldGraph.{u} where
  Vertex := PUnit
  Edge := PEmpty.{u + 1}
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  edgeDecidableEq := inferInstance
  endpoint := fun e => PEmpty.elim e
  vertexManifold := fun _ => N
  flag := fun e => PEmpty.elim e
  flag_neighborhood_disjoint := fun _ f => PEmpty.elim f.1.1
  attach := fun e => PEmpty.elim e
  attach_eq := fun e => PEmpty.elim e

end MarkedManifoldGraph

namespace PartialRealization

def oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    PartialRealization (MarkedManifoldGraph.oneVertex N) ∅ where
  realization := N.toClosedOrientedManifold
  vertexPiece := fun _ => ⟨Subtype.val, continuous_subtype_val⟩
  cylinderPiece := fun e => PEmpty.elim e
  survivingFlag := fun e => PEmpty.elim e
  covers := fun x =>
    Or.inl ⟨PUnit.unit, ⟨x, by rintro ⟨e, -, -⟩; exact PEmpty.elim e⟩, rfl⟩
  survivingFlag_neighborhood_disjoint := fun e => PEmpty.elim e

theorem componentCorrespondence_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    (oneVertexEmpty N).componentCorrespondence := by
  have hpre : PreconnectedSpace (oneVertexEmpty N).realization.Carrier :=
    inferInstanceAs (PreconnectedSpace N.Carrier)
  intro v v' y y'
  constructor
  · intro _
    exact SimpleGraph.Reachable.refl v
  · intro _
    exact connectedComponents_mk_eq_of_preconnectedSpace hpre _ _

theorem nonempty_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (PartialRealization (MarkedManifoldGraph.oneVertex N) ∅) :=
  ⟨oneVertexEmpty N⟩

theorem remainingEdges_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    (MarkedManifoldGraph.oneVertex N).remainingEdges (∅ : Finset PEmpty.{u + 1}) = ∅ :=
  rfl

theorem orientedDiffeomorph_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph (oneVertexEmpty N).realization
      (finiteConnectedSum [N]).toClosedOrientedManifold) :=
  ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩

end PartialRealization

structure PartialStepLaw (G : MarkedManifoldGraph.{u})
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop where
  initial : ∃ P : PartialRealization G ∅, P.IsPartialInvariant Z Vlist
  step : ∀ (S : Finset G.Edge) (P : PartialRealization G S) (e : G.Edge), e ∉ S →
    P.IsPartialInvariant Z Vlist →
      ∃ P' : PartialRealization G (insert e S), P'.IsPartialInvariant Z Vlist

theorem exists_invariant_of_stepLaw {G : MarkedManifoldGraph.{u}}
    {Z : ConnectedClosedOrientedManifold.{u} 3}
    {Vlist : List (ConnectedClosedOrientedManifold.{u} 3)}
    (h : PartialStepLaw G Z Vlist) (S : Finset G.Edge) :
    ∃ P : PartialRealization G S, P.IsPartialInvariant Z Vlist := by
  induction S using Finset.induction_on with
  | empty => exact h.initial
  | insert e S he ih =>
    obtain ⟨P, hP⟩ := ih
    exact h.step S P e he hP

theorem exists_connectedSumPresentation_full_of_stepLaw {G : MarkedManifoldGraph.{u}}
    {Z : ConnectedClosedOrientedManifold.{u} 3}
    {Vlist : List (ConnectedClosedOrientedManifold.{u} 3)}
    (h : PartialStepLaw G Z Vlist) :
    ∃ (P : PartialRealization G Finset.univ) (b : ℕ),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
        (finiteConnectedSum (Vlist ++ List.replicate b Z)).toClosedOrientedManifold) := by
  obtain ⟨P, hpres, -⟩ := exists_invariant_of_stepLaw h Finset.univ
  exact ⟨P, hpres⟩

theorem oneVertexStepLaw (N : ConnectedClosedOrientedManifold.{u} 3)
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    PartialStepLaw (MarkedManifoldGraph.oneVertex N) Z [N] where
  initial := ⟨PartialRealization.oneVertexEmpty N,
    ⟨0, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩,
    PartialRealization.componentCorrespondence_oneVertexEmpty N⟩
  step := fun _ _ e _ _ => PEmpty.elim e

theorem exists_connectedSumPresentation_oneVertex_of_stepLaw
    (N Z : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ (P : PartialRealization (MarkedManifoldGraph.oneVertex N) Finset.univ) (b : ℕ),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
        (finiteConnectedSum ([N] ++ List.replicate b Z)).toClosedOrientedManifold) :=
  exists_connectedSumPresentation_full_of_stepLaw (oneVertexStepLaw N Z)

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3}

def ComponentPresentationData (E : SphericalCutCapTransition M Q)
    (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ →
    ∃ (L : List (ConnectedClosedOrientedManifold.{u} 3)) (b : ℕ),
      List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph A.toClosedOrientedManifold
          B.toClosedOrientedManifold)) L (E.cappedCutPieceFactorList C) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (L ++ List.replicate b S)).toClosedOrientedManifold)

theorem componentPresentationData_of_cutComponentPieceDistinctGluing
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.cutComponentPieceDistinctGluing S) : E.ComponentPresentationData S := by
  intro C hC
  obtain ⟨b, hb⟩ := h C hC
  exact ⟨E.cappedCutPieceFactorList C, b, List.forall₂_same.mpr fun A _ =>
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold⟩, hb⟩

theorem cutComponentPieceDistinctGluing_of_componentPresentationData
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.ComponentPresentationData S) : E.cutComponentPieceDistinctGluing S := by
  intro C hC
  obtain ⟨L, b, hL, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := DifferentialGeometry.Topology.finiteConnectedSum_orientedDiffeomorph_of_forall₂
    (List.rel_append hL (List.forall₂_same.mpr fun A _ =>
      ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold⟩))
  exact ⟨b, ⟨ρ.trans σ⟩⟩

theorem sphericalSummandCompletion_of_componentPresentationData
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.ComponentPresentationData S) : E.sphericalSummandCompletion S :=
  (E.cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion S).mp
    (E.cutComponentPieceDistinctGluing_of_componentPresentationData S h)

theorem componentPresentationData_iff_cutComponentPieceDistinctGluing
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.ComponentPresentationData S ↔ E.cutComponentPieceDistinctGluing S :=
  ⟨E.cutComponentPieceDistinctGluing_of_componentPresentationData S,
    E.componentPresentationData_of_cutComponentPieceDistinctGluing S⟩

theorem componentPresentationData_of_forall_cutIndices_eq_empty
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.ComponentPresentationData S :=
  E.componentPresentationData_of_cutComponentPieceDistinctGluing S
    ((E.cutComponentPieceGluing_iff_cutComponentPieceDistinctGluing S
        fun C => E.injective_cappedFactor_of_cutIndices_eq_empty C (h C)).mp
      (E.cutComponentPieceGluing_of_forall_cutIndices_eq_empty S h))

theorem componentPresentationData_iff_sphericalSummandCompletion
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.ComponentPresentationData S ↔ E.sphericalSummandCompletion S :=
  (E.componentPresentationData_iff_cutComponentPieceDistinctGluing S).trans
    (E.cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion S)

end SphericalCutCapTransition

end DifferentialGeometry.Topology
