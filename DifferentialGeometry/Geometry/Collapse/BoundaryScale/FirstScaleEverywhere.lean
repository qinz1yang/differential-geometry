module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryBallVolume
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleInterior

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable (W : CompactCarrier) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem exists_ballVolume_gt_cube_of_boundary (p : W.Carrier)
    (hp : p ∈ W.model.boundary W.Carrier) {w : ℝ} (hw : 0 < w)
    (hwc : w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 2) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  let c := Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 2
  have hc : 0 < c := by dsimp only [c, Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume]; positivity
  let b := (c + w) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hwb : w < b := by dsimp only [b, c]; linarith
  have hbc : b < c := by dsimp only [b, c]; linarith
  let ε := 1 - b / c
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hc).mpr hbc)
  have hε1 : ε < 1 := by dsimp only [ε]; linarith [div_pos hb hc]
  obtain ⟨ρ, hρ, hsmall⟩ := exists_ballVolume_boundary_ratio W g p hp ε hε hε1
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro r hr hra
  have hl := ENNReal.toReal_mono (Comparison.Volume.ballVolume_ne_top g p r)
    (hsmall r hr (hra.trans_lt (half_lt_self hρ)))
  rw [ENNReal.toReal_ofReal (by positivity)] at hl
  have heq : (1 - ε) * c = b := by
    dsimp only [ε]
    rw [sub_sub_cancel, div_mul_cancel₀ b hc.ne']
  change (1 - ε) * c * r ^ 3 ≤ _ at hl
  rw [heq] at hl
  exact (mul_lt_mul_of_pos_right hwb (pow_pos hr 3)).trans_le hl

theorem firstVolumeScale_spec_of_boundary (p : W.Carrier)
    (hp : p ∈ W.model.boundary W.Carrier) {w : ℝ} (hw : 0 < w)
    (hwc : w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 2) :
    0 < Comparison.Volume.firstVolumeScale g p w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g p (Comparison.Volume.firstVolumeScale g p w)).toReal = w * Comparison.Volume.firstVolumeScale g p w ^ 3 ∧
      ∀ r : ℝ, 0 < r → r < Comparison.Volume.firstVolumeScale g p w →
        w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal :=
  Real.firstPositiveCrossing_cube_spec_of_bounded
    ((Comparison.Volume.ballVolume_toReal_monotone g p).monotoneOn (Ioi 0))
    (fun r _ => Comparison.Volume.ballVolume_toReal_continuousWithinAt_left g p r) hw
    (exists_ballVolume_gt_cube_of_boundary W g p hp hw hwc)
    ⟨(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := W.model) (M := W.Carrier) g univ).toReal,
      fun r _ => Comparison.Volume.ballVolume_toReal_le_total g p r⟩

theorem firstVolumeScale_pos_of_boundary (p : W.Carrier)
    (hp : p ∈ W.model.boundary W.Carrier) {w : ℝ} (hw : 0 < w)
    (hwc : w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 2) : 0 < Comparison.Volume.firstVolumeScale g p w :=
  (firstVolumeScale_spec_of_boundary W g p hp hw hwc).1

theorem firstVolumeScale_spec_everywhere (p : W.Carrier) {w : ℝ} (hw : 0 < w)
    (hwc : w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4) :
    0 < Comparison.Volume.firstVolumeScale g p w ∧
      (DifferentialGeometry.Geometry.Measure.ballVolume g p (Comparison.Volume.firstVolumeScale g p w)).toReal = w * Comparison.Volume.firstVolumeScale g p w ^ 3 ∧
      ∀ r : ℝ, 0 < r → r < Comparison.Volume.firstVolumeScale g p w →
        w * r ^ 3 < (DifferentialGeometry.Geometry.Measure.ballVolume g p r).toReal := by
  have hc : 0 < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume := by
    dsimp only [Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume]; positivity
  rcases W.model.isInteriorPoint_or_isBoundaryPoint p with hi | hb
  · exact firstVolumeScale_spec_of_distanceToBoundary_pos W g p
      (distanceToBoundary_pos_of_mem_interior W g hi) hw (by
        change w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume
        linarith)
  · exact firstVolumeScale_spec_of_boundary W g p hb hw (by linarith)

theorem firstVolumeScale_pos_everywhere (p : W.Carrier) {w : ℝ} (hw : 0 < w)
    (hwc : w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume / 4) : 0 < Comparison.Volume.firstVolumeScale g p w :=
  (firstVolumeScale_spec_everywhere W g p hw hwc).1

end DifferentialGeometry.Geometry.Collapse
