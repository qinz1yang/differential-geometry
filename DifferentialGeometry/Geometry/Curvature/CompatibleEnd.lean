module

public import DifferentialGeometry.Geometry.Metric.ConformalChart
public import DifferentialGeometry.Geometry.Metric.ConformalEstimates
public import DifferentialGeometry.Geometry.Neck.StandardCapCurvature

@[expose] public section

open DifferentialGeometry.Geometry.Neck

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold

namespace DifferentialGeometry.Geometry.Neck

abbrev CompatibleEnd.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CompatibleEnd.S2 := Metric.sphere (0 : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) 1

theorem sectionalCurvature_conformalChart_pos (q : CompatibleEnd.S2 × ℝ) (hq : q.2 < 0)
    (u v : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3)
    (hplane : metric.inner (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) u u *
      metric.inner (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) v v -
      (metric.inner (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) u v) ^ 2 ≠ 0) :
    0 < sectionalCurvature metric (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) u v := by
  apply sectionalCurvature_pos _ u v hplane
  rw [conformalChart_norm]
  exact conformalRadius_lt_transitionEnd hq

theorem exists_compatible_end_collar {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ 2 * A < 1 / 2 ∧
      (∀ q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.S2 × ℝ, q.2 ∈ Ico (-2 * A) 0 → ∀ u v : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3,
        metric.inner (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) u u *
          metric.inner (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) v v -
          (metric.inner (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) u v) ^ 2 ≠ 0 →
        0 < sectionalCurvature metric (conformalChart q : DifferentialGeometry.Geometry.Neck.CompatibleEnd.E3) u v) ∧
      (∀ z ∈ Ioo (-A) 0,
        conformalFactor z < 0 ∧ 0 < deriv conformalFactor z ∧
          deriv (deriv conformalFactor) z < 0 ∧
          max |conformalFactor z| |deriv conformalFactor z| ≤
            ε * (-deriv (deriv conformalFactor) z)) ∧
      intervalDerivativeNorm contDiff_conformalFactor 2 (-A) 0 < ε := by
  obtain ⟨A, hA, hsmall, _, hsigns, hnorm⟩ := exists_conformal_collar hε
  exact ⟨A, hA, hsmall, fun q hq u v hp =>
    sectionalCurvature_conformalChart_pos q hq.2 u v hp, hsigns, hnorm⟩

end DifferentialGeometry.Geometry.Neck
