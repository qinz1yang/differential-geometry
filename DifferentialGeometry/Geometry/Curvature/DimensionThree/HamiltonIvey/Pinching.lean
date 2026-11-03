module

public import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem scalar_ge_of_not_sectionalBoundedBelow
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ E = 3) {a s Λ : ℝ}
    (hs : 0 < s) (hsa : s < a)
    (hHI : (metricScalarAt g x, 2 * leastCurvatureOperatorEigenvalueAt g x
      (metricAlgebraicCurvatureTensorAt g x)) ∈ fixedHamiltonIveyRegion a)
    (hΛ : Real.exp 3 ≤ 2 * Λ)
    (hnot : ¬ SectionalBoundedBelowAt (scaleMetric s⁻¹ (inv_pos.mpr hs) g) x (-Λ)) :
    2 * Λ * (Real.log (2 * Λ) - 3) ≤
      metricScalarAt (scaleMetric s⁻¹ (inv_pos.mpr hs) g) x := by
  let : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt g x (by
    change Module.finrank ℝ E = 3
    exact hdim)
  have hΛpos : 0 < 2 * Λ := lt_of_lt_of_le (Real.exp_pos 3) hΛ
  have hnotg : ¬ SectionalBoundedBelowAt g x (-(Λ / s)) := by
    intro hsec
    apply hnot
    have hscale := hsec.scaleMetric s⁻¹ (inv_pos.mpr hs)
    have heq : -(Λ / s) / s⁻¹ = -Λ := by field_simp [hs.ne']
    simpa only [heq] using hscale
  have hlam : Λ / s < -leastCurvatureOperatorEigenvalueAt g x
      (metricAlgebraicCurvatureTensorAt g x) := by
    by_contra hle
    rw [not_lt] at hle
    apply hnotg
    rw [sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt hdim]
    exact (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      B hB).mpr hle
  set lam := leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x)
  set X : ℝ := -(2 * lam) with hX
  have hXpos : 0 < X := by
    have hΛs : 0 < Λ / s := div_pos (by linarith [Real.exp_pos 3]) hs
    rw [hX]
    linarith
  have hbar : fixedHamiltonIveyBarrier a X ≤ metricScalarAt g x := by
    change 0 ≤ 2 * lam ∨ fixedHamiltonIveyBarrier a (-(2 * lam)) ≤ metricScalarAt g x at hHI
    rcases hHI with hnonneg | hbar
    · have hneg : 2 * lam < 0 := by
        rw [hX] at hXpos
        linarith
      exact absurd hnonneg (not_le.mpr hneg)
    · simpa only [hX] using hbar
  have hX1 : 2 * Λ / s < X := by
    have h2 : 2 * (Λ / s) < 2 * (-lam) := by linarith
    rw [hX]
    calc 2 * Λ / s = 2 * (Λ / s) := by ring
      _ < 2 * (-lam) := h2
      _ = -(2 * lam) := by ring
  have hX2 : 2 * Λ < s * X := by
    have hmul := mul_lt_mul_of_pos_left hX1 hs
    calc 2 * Λ = s * (2 * Λ / s) := by field_simp [hs.ne']
      _ < s * X := hmul
  have hlog2 : 3 ≤ Real.log (2 * Λ) := (Real.le_log_iff_exp_le hΛpos).mpr hΛ
  have hlogX : Real.log (2 * Λ) ≤ Real.log (a * X) := by
    apply Real.log_le_log hΛpos
    calc 2 * Λ ≤ s * X := hX2.le
      _ ≤ a * X := (mul_lt_mul_of_pos_right hsa hXpos).le
  have hsc : metricScalarAt (scaleMetric s⁻¹ (inv_pos.mpr hs) g) x =
      s * metricScalarAt g x := by
    rw [metricScalarAt_scaleMetric, inv_inv]
  rw [hsc]
  have hfac : 0 ≤ Real.log (a * X) - 3 := by linarith
  calc 2 * Λ * (Real.log (2 * Λ) - 3)
      ≤ (s * X) * (Real.log (a * X) - 3) := by
        apply mul_le_mul hX2.le (by linarith) (by linarith)
        exact (mul_pos hs hXpos).le
    _ = s * (X * (Real.log (a * X) - 3)) := by ring
    _ ≤ s * metricScalarAt g x := mul_le_mul_of_nonneg_left hbar hs.le

end DifferentialGeometry.Geometry.Curvature.DimensionThree
