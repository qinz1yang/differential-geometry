module

public import DifferentialGeometry.Geometry.Curvature.OperatorScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.PhiAlmostNonnegative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}

theorem parabolicRescale {S S' : SolutionOn (I := I) (M := M) D} {Phi : ℝ → ℝ}
    {Q θ a s : ℝ} (hQ : 0 < Q)
    (hpinch : DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative S (Icc a s) Phi)
    (hleft : a ≤ s - θ / Q)
    (hmetric : ∀ t ∈ Icc (-θ) 0,
      S'.base.metric t = scaleMetric Q hQ (S.base.metric (s + t / Q))) :
    DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative S' (Icc (-θ) 0)
      (DifferentialGeometry.RicciFlow.Perelman.rescalePinchingFunction Q Phi) := by
  intro t ht x
  have ht' : s + t / Q ∈ Icc a s := by
    constructor
    · have hlow : s - θ / Q ≤ s + t / Q := by
        have hdiv : -θ / Q ≤ t / Q := div_le_div_of_nonneg_right ht.1 hQ.le
        simpa only [sub_eq_add_neg, neg_div, add_comm, add_left_comm, add_assoc] using add_le_add_left hdiv s
      exact hleft.trans hlow
    · have hdiv : t / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.2 hQ.le
      simpa only [add_comm, add_left_comm, add_assoc, add_zero] using add_le_add_left hdiv s
  let g := S.base.metric (s + t / Q)
  have hp : curvatureOperatorLowerBoundAt g x (metricAlgebraicCurvatureTensorAt g x)
      (Phi (metricScalarAt g x)) := hpinch (s + t / Q) ht' x
  change curvatureOperatorLowerBoundAt (S'.base.metric t) x
    (metricAlgebraicCurvatureTensorAt (S'.base.metric t) x)
    (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi (metricScalarAt (S'.base.metric t) x))
  rw [hmetric t ht, metricScalarAt_scaleMetric]
  have hcoef : DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi
      (Q⁻¹ * metricScalarAt g x) = Q⁻¹ * Phi (metricScalarAt g x) := by
    unfold DifferentialGeometry.Analysis.rescalePinchingFunction
    rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
  rw [hcoef]
  exact (curvatureOperatorLowerBoundAt_scaleMetric_iff g Q hQ x
    (Q⁻¹ * Phi (metricScalarAt g x))).mpr (by
      convert hp using 2
      rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul])

end DifferentialGeometry.PDE.RicciFlow.Perelman.PhiAlmostNonnegative
