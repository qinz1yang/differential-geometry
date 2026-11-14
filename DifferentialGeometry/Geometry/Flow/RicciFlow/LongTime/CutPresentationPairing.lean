module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationCollar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMapOrient
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensGluing

@[expose] public section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem rmapK_leftCollar (i : Fin F.count) {y : Torus × EuclideanHalfSpace 1}
    (hy : y ∈ halfCollarSource) :
    rmapK F (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one y) = F.collar i (y.1, -(y.2.val 0)) := by
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  have hq : (y.1, smoothSideParam (-1) (y.2.val 0)) ∈ signedCollarSource :=
    smoothSideParam_mem_source neg_one_eq_one_or_eq_neg_one y.1 h0 hy
  have hx : (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one y).1 = F.collar i (y.1, smoothSideParam (-1) (y.2.val 0)) :=
    smoothSideCollar_val F i neg_one_eq_one_or_eq_neg_one hy
  change rmap (smoothSideCollar F i neg_one_eq_one_or_eq_neg_one y) = _
  rw [rmap_collar i hq hx]
  have hneg : smoothSideParam (-1) (y.2.val 0) < 0 := by
    have := half_le_psi h0
    simp only [smoothSideParam]; linarith
  rw [rhoHat_of_neg hneg]
  have : -(smoothSideParam (-1) (y.2.val 0)) = Analysis.Calculus.collarStretch (y.2.val 0) := by
    simp only [smoothSideParam]; ring
  rw [this, rho_psi]

theorem rmapK_rightCollar (i : Fin F.count) {y : Torus × EuclideanHalfSpace 1}
    (hy : y ∈ halfCollarSource) :
    rmapK F (smoothSideCollar F i one_eq_one_or_eq_neg_one y) = F.collar i (y.1, y.2.val 0) := by
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  have hq : (y.1, smoothSideParam 1 (y.2.val 0)) ∈ signedCollarSource :=
    smoothSideParam_mem_source one_eq_one_or_eq_neg_one y.1 h0 hy
  have hx : (smoothSideCollar F i one_eq_one_or_eq_neg_one y).1 = F.collar i (y.1, smoothSideParam 1 (y.2.val 0)) :=
    smoothSideCollar_val F i one_eq_one_or_eq_neg_one hy
  change rmap (smoothSideCollar F i one_eq_one_or_eq_neg_one y) = _
  rw [rmap_collar i hq hx]
  have hpos : 0 ≤ smoothSideParam 1 (y.2.val 0) := by
    have := half_le_psi h0
    simp only [smoothSideParam]; linarith
  rw [rhoHat_of_nonneg hpos]
  have : smoothSideParam 1 (y.2.val 0) = Analysis.Calculus.collarStretch (y.2.val 0) := by
    simp only [smoothSideParam]; ring
  change F.collar i (y.1, collarStretchSymm (smoothSideParam 1 (y.2.val 0))) = _
  rw [this, rho_psi]

def cutPairing : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing (cutCarrier F) where
  count := F.count
  gluing := (cutGluing F).gluing
  leftParam := (cutGluing F).leftParam
  rightParam := (cutGluing F).rightParam
  matching := (cutGluing F).matching
  matching_eq := (cutGluing F).matching_eq
  leftCollar := fun i => smoothSideCollar F i neg_one_eq_one_or_eq_neg_one
  rightCollar := fun i => smoothSideCollar F i one_eq_one_or_eq_neg_one
  left_source := fun i => rfl
  right_source := fun i => rfl
  left_zero := fun i t => by
    rw [smoothSideCollar_zero]; rfl
  right_zero := fun i t => by
    rw [smoothSideCollar_zero]; rfl
  reversing := fun i =>
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.reversesBoundaryOrientation_of_seam (contMDiff_rmapK F)
      (rmapK_mfderiv_bijective F) M.orientation (rmapK_oriented F)
      (l := smoothSideCollar F i neg_one_eq_one_or_eq_neg_one) (r := smoothSideCollar F i one_eq_one_or_eq_neg_one)
      (smoothSideCollar_source F i neg_one_eq_one_or_eq_neg_one) (smoothSideCollar_source F i one_eq_one_or_eq_neg_one)
      ((cutGluing F).matching i) (S := F.collar i) (F.source_eq i)
      (fun y hy => rmapK_leftCollar F i hy)
      (fun y hy => rmapK_rightCollar F i hy)

end DifferentialGeometry.RicciFlow.LongTime
