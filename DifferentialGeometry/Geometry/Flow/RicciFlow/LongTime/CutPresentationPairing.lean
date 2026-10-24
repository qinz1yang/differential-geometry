import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMapOrient
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensGluing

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
    rmapK F (sideCollar_S12 F i hL_C2a y) = F.collar i (y.1, -(y.2.val 0)) := by
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  have hq : (y.1, sideParam_S12 (-1) (y.2.val 0)) ∈ signedCollarSource :=
    sideParam_mem_source_S12 hL_C2a y.1 h0 hy
  have hx : (sideCollar_S12 F i hL_C2a y).1 = F.collar i (y.1, sideParam_S12 (-1) (y.2.val 0)) :=
    sideCollar_val_S12 F i hL_C2a hy
  change rmap (sideCollar_S12 F i hL_C2a y) = _
  rw [rmap_collar i hq hx]
  have hneg : sideParam_S12 (-1) (y.2.val 0) < 0 := by
    have := half_le_psi h0
    simp only [sideParam_S12]; linarith
  rw [rhoHat_of_neg hneg]
  have : -(sideParam_S12 (-1) (y.2.val 0)) = collarStretch (y.2.val 0) := by
    simp only [sideParam_S12]; ring
  rw [this, rho_psi]

theorem rmapK_rightCollar (i : Fin F.count) {y : Torus × EuclideanHalfSpace 1}
    (hy : y ∈ halfCollarSource) :
    rmapK F (sideCollar_S12 F i hR_C2a y) = F.collar i (y.1, y.2.val 0) := by
  have h0 : 0 ≤ y.2.val 0 := y.2.2
  have hq : (y.1, sideParam_S12 1 (y.2.val 0)) ∈ signedCollarSource :=
    sideParam_mem_source_S12 hR_C2a y.1 h0 hy
  have hx : (sideCollar_S12 F i hR_C2a y).1 = F.collar i (y.1, sideParam_S12 1 (y.2.val 0)) :=
    sideCollar_val_S12 F i hR_C2a hy
  change rmap (sideCollar_S12 F i hR_C2a y) = _
  rw [rmap_collar i hq hx]
  have hpos : 0 ≤ sideParam_S12 1 (y.2.val 0) := by
    have := half_le_psi h0
    simp only [sideParam_S12]; linarith
  rw [rhoHat_of_nonneg hpos]
  have : sideParam_S12 1 (y.2.val 0) = collarStretch (y.2.val 0) := by
    simp only [sideParam_S12]; ring
  change F.collar i (y.1, collarStretchSymm (sideParam_S12 1 (y.2.val 0))) = _
  rw [this, rho_psi]

def cutPairing : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.TorusPairing (cutCarrier F) where
  count := F.count
  gluing := (cutGluing F).gluing
  leftParam := (cutGluing F).leftParam
  rightParam := (cutGluing F).rightParam
  matching := (cutGluing F).matching
  matching_eq := (cutGluing F).matching_eq
  leftCollar := fun i => sideCollar_S12 F i hL_C2a
  rightCollar := fun i => sideCollar_S12 F i hR_C2a
  left_source := fun i => rfl
  right_source := fun i => rfl
  left_zero := fun i t => by
    rw [sideCollar_zero_S12]; rfl
  right_zero := fun i t => by
    rw [sideCollar_zero_S12]; rfl
  reversing := fun i =>
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.reversesBoundaryOrientation_of_seam (contMDiff_rmapK F)
      (rmapK_mfderiv_bijective F) M.orientation (rmapK_oriented F)
      (l := sideCollar_S12 F i hL_C2a) (r := sideCollar_S12 F i hR_C2a)
      (sideCollar_source_S12 F i hL_C2a) (sideCollar_source_S12 F i hR_C2a)
      ((cutGluing F).matching i) (S := F.collar i) (F.source_eq i)
      (fun y hy => rmapK_leftCollar F i hy)
      (fun y hy => rmapK_rightCollar F i hy)

end DifferentialGeometry.RicciFlow.LongTime
