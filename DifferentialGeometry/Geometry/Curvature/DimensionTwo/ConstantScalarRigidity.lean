module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceShrinker
public import DifferentialGeometry.Geometry.Operator.TracelessHessian

@[expose] public section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_eq_two_of_tracelessHess_eq_zero (hdim : Module.finrank ℝ E = 2)
    (k : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hf : ∀ x, ΔG k f x = metricScalarAt k x - 2)
    (hM : ∀ x, tracelessHessAt k f x = 0) (hpos : ∃ x, metricScalarAt k x ≠ 0) :
    ∀ x, metricScalarAt k x = 2 := by
  have hsol : gradientRicciSoliton (I := I) k (-f) 2 := by
    intro x v w
    have h1 := congrArg (fun A => A (vec2 v w)) (hM x)
    simp only [tracelessHessAt_vec2] at h1
    have hneg : hessFun (I := I) k (⇑(-f)) x v w = -hessFun (I := I) k f x v w := by
      have h2 : (⇑(-f) : M → ℝ) = (-1 : ℝ) • (⇑f : M → ℝ) := by
        funext y; simp
      rw [h2, hessFun_smul]
      simp
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two k hdim x v w, hneg]
    rw [hf x] at h1
    change hessFun (I := I) k f x v w - (metricScalarAt k x - 2) / 2 * k.inner x v w = 0 at h1
    linarith
  exact (DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.complete_surface_shrinker_compact_constant_scalar k (-f) two_pos hdim
    (RiemannianMetricComplete.of_compact k) hsol hpos).2

end DifferentialGeometry.Geometry.Curvature

end
