import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCurvHI
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem scalar_ge_of_not_sectionalBoundedBelow {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (H : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (y : s.stage.Carrier) {Λ : ℝ}
    (hΛ : Real.exp 3 ≤ 2 * Λ)
    (hnot : ¬ SectionalBoundedBelowAt s.normalizedMetric y (-Λ)) :
    2 * Λ * (Real.log (2 * Λ) - 3) ≤ metricScalarAt s.normalizedMetric y := by
  have ht := s.positive
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel y) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt s.metric y hdim
  have hΛpos : 0 < 2 * Λ := lt_of_lt_of_le (Real.exp_pos 3) hΛ
  have hlog3 : 3 ≤ Real.log (2 * Λ) := (Real.le_log_iff_exp_le hΛpos).mpr hΛ
  have hnot' : ¬ SectionalBoundedBelowAt s.metric y (-(Λ / s.time)) := by
    intro hsec
    apply hnot
    have := hsec.scaleMetric s.time⁻¹ (inv_pos.mpr ht)
    have heq : -(Λ / s.time) / s.time⁻¹ = -Λ := by field_simp
    rw [heq] at this
    exact this
  have hlam : Λ / s.time < -leastCurvatureOperatorEigenvalueAt s.metric y
      (metricAlgebraicCurvatureTensorAt s.metric y) := by
    by_contra hle
    rw [not_lt] at hle
    apply hnot'
    rw [sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt hdim,
      curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le B hB]
    exact hle
  set lam := leastCurvatureOperatorEigenvalueAt s.metric y
    (metricAlgebraicCurvatureTensorAt s.metric y) with hlamdef
  have hreg := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion s.metric
    (H.pinchingShift + s.time) y).mp (slice_inFixedHamiltonIveyRegion H s y)
  rw [← hlamdef] at hreg
  have hXpos : 0 < -(2 * lam) := by
    have : 0 < Λ / s.time := div_pos (by linarith) ht
    linarith
  have hbar : fixedHamiltonIveyBarrier (H.pinchingShift + s.time) (-(2 * lam)) ≤
      metricScalarAt s.metric y := by
    rcases hreg with h | h
    · exact absurd h (not_le.mpr (by linarith))
    · exact h
  set X := -(2 * lam) with hX
  have hX1 : 2 * Λ / s.time < X := by
    have : 2 * (Λ / s.time) < X := by rw [hX]; linarith
    calc 2 * Λ / s.time = 2 * (Λ / s.time) := by ring
      _ < X := this
  have hX2 : 2 * Λ < s.time * X := by
    have := mul_lt_mul_of_pos_left hX1 ht
    calc 2 * Λ = s.time * (2 * Λ / s.time) := by field_simp
      _ < s.time * X := this
  have hsc : metricScalarAt s.normalizedMetric y = s.time * metricScalarAt s.metric y := by
    change metricScalarAt (scaleMetric s.time⁻¹ _ s.metric) y = _
    rw [metricScalarAt_scaleMetric, inv_inv]
  have hshift := H.pinchingShift_pos
  have haX : s.time * X ≤ (H.pinchingShift + s.time) * X := by
    nlinarith
  have hlogX : Real.log (2 * Λ) ≤ Real.log ((H.pinchingShift + s.time) * X) :=
    Real.log_le_log hΛpos (by linarith)
  have hbar' : X * (Real.log ((H.pinchingShift + s.time) * X) - 3) ≤
      metricScalarAt s.metric y := hbar
  rw [hsc]
  have hfac : 0 ≤ Real.log ((H.pinchingShift + s.time) * X) - 3 := by linarith
  calc 2 * Λ * (Real.log (2 * Λ) - 3)
      ≤ (s.time * X) * (Real.log ((H.pinchingShift + s.time) * X) - 3) := by
        apply mul_le_mul hX2.le (by linarith) (by linarith) (by positivity)
    _ = s.time * (X * (Real.log ((H.pinchingShift + s.time) * X) - 3)) := by ring
    _ ≤ s.time * metricScalarAt s.metric y := mul_le_mul_of_nonneg_left hbar' ht.le

end DifferentialGeometry.RicciFlow.LongTime
