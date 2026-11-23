module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkRelations
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

theorem zeroLink_configuration (b : Bool) :
    ∃ (ι : Type) (dom inner outer : ι → Set (configurationW b).Carrier)
      (uv : ι → (configurationW b).Carrier → ℝ),
      ZeroLink (Equiv.refl _) (configurationRows b).zero dom inner outer uv := by
  cases b
  · refine ⟨Fin 1, fun _ => univ, fun _ => ∅, fun _ => univ,
      fun _ => wholeFunction standardThreeSphere, finCongr rfl, fun i => ?_⟩
    refine ⟨?_, ?_, by simp, by simp, fun x _ => rfl, ?_⟩
    · ext x
      refine ⟨fun _ => ⟨x, mem_univ x, rfl⟩, fun _ => ?_⟩
      have h := Set.ext_iff.1 zeroClosedPiece_cover x
      exact h.2 (mem_univ x)
    · change (wholePiece standardThreeSphere).map '' (𝓡∂ 3).boundary
        (wholePiece standardThreeSphere).Piece = _
      rw [wholePiece_boundary, image_empty, frontier_univ, image_empty]
      rfl
    · exact ⟨wholeFunction standardThreeSphere, univ, isOpen_univ, subset_univ _,
        fun _ _ => rfl, fun _ => rfl⟩
  · exact ⟨Fin 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      finCongr rfl, fun i => i.elim0⟩

theorem slimLink_configuration (b : Bool) :
    ∃ (κ : Type) (comp : κ → Set (configurationW b).Carrier)
      (slimSet : Set (configurationW b).Carrier),
      SlimLink (Equiv.refl _) (configurationRows b).slim comp slimSet := by
  cases b
  · refine ⟨Fin 0, fun k => k.elim0, ∅, ?_, finCongr rfl, fun j => j.elim0⟩
    rw [image_empty]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0
  · refine ⟨Fin 1, fun _ => univ, univ, ?_, finCongr rfl, fun j => ?_⟩
    · have h := Set.ext_iff.1 slimPieces_union
      ext x
      refine ⟨fun _ => ⟨x, mem_univ x, rfl⟩, fun _ => ?_⟩
      exact (h x).2 (mem_univ x)
    · have h := Set.ext_iff.1 (wholePiece_range sphereTwoTimesCircleLift)
      ext x
      refine ⟨fun _ => ⟨x, mem_univ x, rfl⟩, fun _ => ?_⟩
      exact (h x).2 (mem_univ x)

theorem edgeLink_configuration (b : Bool) :
    EdgeLink (Equiv.refl (configurationW b).Carrier) (configurationRows b).edge
      (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) 0 ∅ ∅ ∅ ∅ := by
  have : IsEmpty (configurationRows b).edge.Base := ⟨fun c => c.elim⟩
  have hcb : (configurationRows b).edge.cbase = ∅ := rfl
  have hsrc : ((configurationRows b).edge.source : Set (configurationW b).Carrier) = ∅ :=
    TopologicalSpace.Opens.coe_bot
  refine ⟨fun c => isEmptyElim c, Topology.IsEmbedding.of_subsingleton _, range_eq_empty _, ?_,
    ?_, ?_, rfl, fun c => isEmptyElim c, fun c => isEmptyElim c, ?_⟩
  · rw [hcb, image_empty]
  · rw [hsrc, image_empty]
  · intro x
    exact (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  · change (emptyEdges (configurationQ b)).edgePiece = _
    rw [emptyEdgePiece, image_empty]
    rfl

theorem circleLink_configuration (b : Bool) :
    CircleLink (Equiv.refl (configurationW b).Carrier) (configurationRows b).circle
      (fun _ => (0 : ℝ)) ∅ ∅ ∅ ∅ := by
  have : IsEmpty (configurationRows b).circle.Base := ⟨fun c => PEmpty.elim c⟩
  have hcb : (configurationRows b).circle.cbase = ∅ := rfl
  have hdom : ((configurationRows b).circle.domain : Set (configurationW b).Carrier) = ∅ :=
    TopologicalSpace.Opens.coe_bot
  refine ⟨fun c => isEmptyElim c, Topology.IsEmbedding.of_subsingleton _, range_eq_empty _, ?_,
    ?_, ?_, fun c => isEmptyElim c, ?_⟩
  · rw [hcb, image_empty]
  · rw [hdom, image_empty]
  · intro x
    exact (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  · change (emptyCircles (configurationQ b)).region = _
    rw [emptyCircleRegion, image_empty]
    rfl

theorem regionsLink_configuration (b : Bool) :
    ∃ M₁ M₂ M₃ : Set (configurationW b).Carrier,
      RegionsLink (Equiv.refl _) (configurationRows b) M₁ M₂ M₃ := by
  cases b
  · refine ⟨∅, ∅, ∅, ?_, ?_, ?_⟩
    · rw [image_empty]
      exact zeroCuspComplement_zeroDomains_eq_empty
    · rw [image_empty]
      exact configurationSlimExcisedRegion_eq_empty false
    · rw [image_empty]
      exact configurationEdgeExcisedRegion_eq_empty false
  · refine ⟨univ, ∅, ∅, ?_, ?_, ?_⟩
    · rw [image_univ]
      exact (slim_zeroCuspComplement_eq_univ.trans (Equiv.surjective _).range_eq.symm)
    · rw [image_empty]
      exact configurationSlimExcisedRegion_eq_empty true
    · rw [image_empty]
      exact configurationEdgeExcisedRegion_eq_empty true

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

section SphereCutConfiguration

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

theorem sphereSlimCut_subset_interior_empty : (SlimSubmersion.empty zeroW).slabImage ∪
    (SlimSubmersion.empty zeroW).facePoints ⊆ interior (∅ : Set (SlimSubmersion.empty zeroW).Base) := by
  change (∅ : Set PEmpty.{1}) ∪ ∅ ⊆ interior ∅
  simp

def sphereSlimCut : SlimCutPieces (SmoothDecompositionGeometry.smoothGeometry zeroDomains zeroCusps
    (SlimSubmersion.empty zeroW))
    (CutChoice.cutChoice zeroDomains zeroCusps (SlimSubmersion.empty zeroW) ∅ ∅
      isCompact_empty isCompact_empty (empty_inter _).symm sphereSlimCut_subset_interior_empty
      (by simp)) where
  pieces := zeroSlim
  componentEquiv :=
    { toFun := fun j => j.elim0
      invFun := fun K => False.elim (by
        obtain ⟨x, hx, -⟩ := K.2
        exact hx)
      left_inv := fun j => j.elim0
      right_inv := fun K => False.elim (by
        obtain ⟨x, hx, -⟩ := K.2
        exact hx) }
  piece_range := fun j => j.elim0
  shared_eq := fun e => e.1.1.elim0

def sphereStageGeometry : SmoothDecompositionGeometry zeroW (BoundaryTori.empty zeroW) :=
  SmoothDecompositionGeometry.smoothGeometry zeroDomains zeroCusps (SlimSubmersion.empty zeroW)

def sphereCutChoice : CutChoice sphereStageGeometry :=
  CutChoice.cutChoice zeroDomains zeroCusps (SlimSubmersion.empty zeroW) ∅ ∅ isCompact_empty
    isCompact_empty (empty_inter _).symm sphereSlimCut_subset_interior_empty (by simp)

theorem sphereCutChoice_slimBoundaryRegion_eq_empty : sphereCutChoice.M₂ = ∅ := by
  change zeroCuspComplement zeroDomains zeroCusps \ _ = ∅
  rw [zeroCuspComplement_zeroDomains_eq_empty, empty_sdiff]

theorem sphereCutChoice_slimSet_eq_empty : sphereCutChoice.slimSet = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hx⟩ => hx

def sphereCutGeometry : CutGeometry sphereStageGeometry sphereCutChoice :=
  CutGeometry.ofSlim zeroDomains zeroCusps (SlimSubmersion.empty zeroW) sphereCutChoice
    sphereSlimCut sphereCutChoice_slimBoundaryRegion_eq_empty
    (eq_univ_of_univ_subset fun x _ =>
      Or.inl (Or.inl (Or.inl (mem_iUnion.2
        ⟨(0 : Fin 1), zeroClosedPiece_cover.symm ▸ mem_univ x⟩))))
    (fun _x hx => (TopologicalSpace.Opens.mem_bot.mp hx.1).elim)
    (fun _ b => b.elim0)
    (configurationResidualEmpty false) (configurationSharedEmpty false)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
end
end SphereCutConfiguration
