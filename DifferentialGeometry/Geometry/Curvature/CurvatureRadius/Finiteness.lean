module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureRadius_lt_top_of_not_sectionalBoundedBelowAt_zero
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (p y : M)
    (hy : ¬ SectionalBoundedBelowAt g y 0) : curvatureRadius g p < ⊤ := by
  unfold SectionalBoundedBelowAt at hy
  push Not at hy
  obtain ⟨v, w, hvw⟩ := hy
  rw [zero_mul] at hvw
  set G := g.inner y v v * g.inner y w w - g.inner y v w ^ 2 with hG
  set K := Curvature.metricRm04StandardAt g y v w w v with hK
  have hG0 : 0 ≤ G := sub_nonneg.mpr (DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g y v w)
  set R := dist p y + 1 + (G + 1) / (-K) with hR
  have hKpos : 0 < -K := neg_pos.mpr hvw
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (G + 1) / (-K) := div_nonneg (by linarith) hKpos.le
    have := dist_nonneg (x := p) (y := y)
    linarith
  have hRpos : 0 < R := by linarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hGR : (G + 1) / (-K) ≤ R := by
    have := dist_nonneg (x := p) (y := y)
    linarith
  have hfail : ¬ SectionalBoundedBelowAt g y (-(R ^ 2)⁻¹) := by
    intro h
    have h1 := h v w
    rw [← hG, ← hK] at h1
    have h2 : G + 1 ≤ -K * R ^ 2 := by
      rw [div_le_iff₀ hKpos] at hGR
      nlinarith
    have h3 : (R ^ 2)⁻¹ * G < -K := by
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hdR : dist p y ≤ R := by
    have : 0 ≤ (G + 1) / (-K) := div_nonneg (by linarith) hKpos.le
    linarith
  have hle := curvatureRadius_le_of_not_sectionalBoundedBelowAt g (p := p) hRpos
    (by rw [hmetric]; exact ENNReal.ofReal_le_ofReal hdR) hfail
  exact hle.trans_lt ENNReal.ofReal_lt_top

end DifferentialGeometry.Geometry.Riemannian
