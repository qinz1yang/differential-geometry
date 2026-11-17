module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry

@[expose] public section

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
    (fun x hx => (CircleRegion.false_of_bot zeroW ⟨x, hx.1⟩).elim)
    (fun _ b => b.elim0)
    (configurationResidualEmpty false) (configurationSharedEmpty false)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
