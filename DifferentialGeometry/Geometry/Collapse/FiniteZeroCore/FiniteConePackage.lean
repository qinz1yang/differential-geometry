module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.GlobalComparison
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeLimitProperties
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.Toponogov

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_finite_cone_package {N : Type u} [MetricSpace N] [ProperSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [SigmaCompactSpace N] [RiemannianBundle (fun x : N => TangentSpace I x)]
    [IsRiemannianManifold I N] [CompleteSpace N] {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (hsec : ∀ (y : N) (w₁ w₂ : TangentSpace I y), 0 ≤ G.sectionalCurvature y w₁ w₂) (q : N) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
      ProperSpace C ∧ CompleteSpace C ∧ fourPointComparison 0 (univ : Set C) ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApprox N C ((inferInstance : MetricSpace N).rescale R⁻¹
          (inv_pos.mpr hR)) mC q o τ) := by
  have hcomp := DifferentialGeometry.Geometry.FiniteComparison.fourPointComparison_zero_univ_finite
    G hn hGnorm hsec
  have hseg : ∀ a b : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := fun a b =>
    Metric.exists_metric_segment_of_approximate_midpoints
      (DifferentialGeometry.Geometry.FiniteComparison.approximate_midpoints_finite G hn hGnorm) a b
  obtain ⟨C, mC, o, hH, hp, hc, -, hcompC, -, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero hcomp hseg q
  exact ⟨C, mC, o, hH, hp, hc, hcompC, hK⟩

end DifferentialGeometry.Geometry.Collapse
