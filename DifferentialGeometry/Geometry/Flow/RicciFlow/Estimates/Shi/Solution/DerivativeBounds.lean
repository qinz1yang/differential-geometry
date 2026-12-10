module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompactSlab
public import DifferentialGeometry.Geometry.Operator.CovariantTensor

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_curvature_first_second_derivative_bounds_on_slab
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {a₀ a b R : ℝ} (hbuffer : a₀ < a) (hab : a ≤ b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric a₀))
    (hR : 0 ≤ R)
    (hcurv : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ R) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      (∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 5
          (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t)
            (CovariantDerivative.rm04Section (I := I) (S.metric t)
              (metricCov (I := I) (S.metric t)) (metricCov_smooth (I := I) (S.metric t))) x) ≤ D₁) ∧
      (∀ t ∈ Icc a b, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 6
          (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t)
            (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t)
              (CovariantDerivative.rm04Section (I := I) (S.metric t)
                (metricCov (I := I) (S.metric t)) (metricCov_smooth (I := I) (S.metric t)))) x) ≤ D₂) := by
  obtain ⟨K, hK, hbound⟩ := shi_curvature_derivative_bound_on_slab
    (I := I) S hS hbuffer hab hslab hreg hcomplete hR hcurv
  refine ⟨K, K, hK, hK, ?_, ?_⟩
  · intro t ht x
    have h := hbound 1 (by omega) t ht x
    have hfield : DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t) (S.rm04 t) x =
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 1 x := by
      simp only [DifferentialGeometry.Geometry.Operator.metricNabla0S_apply, DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0S_apply, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero]
      rfl
    change normSq0S (I := I) (S.metric t) x 5
      (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t) (S.rm04 t) x) ≤ K
    rw [hfield]
    exact h
  · intro t ht x
    have h := hbound 2 le_rfl t ht x
    have hfield : DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t)
        (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t) (S.rm04 t)) x =
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 2 x := by
      simp only [DifferentialGeometry.Geometry.Operator.metricNabla0S_apply, DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0S_apply, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ,
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero]
      rfl
    change normSq0S (I := I) (S.metric t) x 6
      (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t)
        (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (S.metric t) (S.rm04 t)) x) ≤ K
    rw [hfield]
    exact h

end DifferentialGeometry.RicciFlow
