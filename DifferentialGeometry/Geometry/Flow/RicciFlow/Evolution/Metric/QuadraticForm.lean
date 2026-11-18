module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}

theorem abs_deriv_metric_inner_le_riemannNorm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) (v : TangentSpace I x) :
    |deriv (fun u => (S.base.metric u).inner x v v) t| ≤
      2 * (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) *
          (S.base.metric t).inner x v v := by
  have hd := metricDerivAt S hS ⟨t, ht⟩ x v v
  have hd' : HasDerivAt (fun u => (S.base.metric u).inner x v v)
      (-2 * S.ricciAt t x (vec2 v v)) t := by
    simpa only [SolutionOn.family_metric] using hd
  have hric := tensor02_quadForm_abs_le_of_unit_bound (S.base.metric t) (S.ricciAt t x)
    (fun u hu => ricci_unit_quad_le_of_solution S x u hu) v
  change |S.ricciAt t x (vec2 v v)| ≤
    (Module.finrank ℝ E : ℝ) ^ 2 *
      Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) *
        (S.base.metric t).inner x v v at hric
  rw [hd'.deriv, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  calc
    _ ≤ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) *
          (S.base.metric t).inner x v v) :=
      mul_le_mul_of_nonneg_left hric (by norm_num)
    _ = _ := by ring

end DifferentialGeometry.RicciFlow
