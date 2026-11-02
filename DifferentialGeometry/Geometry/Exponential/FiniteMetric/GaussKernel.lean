import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Speed
import DifferentialGeometry.Geometry.Connection.MetricSpray

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.MetricKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ContinuousDualEquiv E]

local instance gaussBilinNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance gaussBilinNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem hasDerivAt_gauss_chart {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Z : ℝ × ℝ → E × E} {t₀ : ℝ}
    {q : ℝ → ℝ} {c : ℝ}
    (hZ : ContDiffAt ℝ 2 Z (0, t₀))
    (hflow : ∀ᶠ p in 𝓝 ((0 : ℝ), t₀),
      HasDerivAt (fun t => Z (p.1, t)) (metricSpray B (Z p)) p.2)
    (hB : DifferentiableAt ℝ B (Z (0, t₀)).1) (hco : IsCoercive (B (Z (0, t₀)).1))
    (hsym : ∀ v w, B (Z (0, t₀)).1 v w = B (Z (0, t₀)).1 w v)
    (hspeed : (fun s => B (Z (s, t₀)).1 (Z (s, t₀)).2 (Z (s, t₀)).2) =ᶠ[𝓝 0] q)
    (hq : HasDerivAt q c 0) :
    HasDerivAt (fun t => B (Z (0, t)).1 (Z (0, t)).2 (fderiv ℝ Z (0, t) (1, 0)).1) (c / 2) t₀ := by
  exact DifferentialGeometry.MetricSpray.hasDerivAt_inner_velocity_variation
    hZ hflow hB hco hsym hspeed hq

end DifferentialGeometry.MetricKoszul
