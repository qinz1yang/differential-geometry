module

public import DifferentialGeometry.Geometry.Collapse.SimultaneousComparisonRows
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Real
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u v

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_radial_prefix_scaled_le {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)]
        [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M), IsMetricNorm g → ∀ p : M,
      (∀ y ∈ ball p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2))) →
      ∀ (C : Type v) [MetricSpace C] (o : C), RadialConeData o →
      ∀ {δ : ℝ}, KleinerLottApprox p o δ →
        δ < min (1 / 600 : ℝ) (min (1 / 60) ((1 - cos θ) / 600)) →
      ∀ q : M, 1 / 10 ≤ dist p q → dist p q ≤ 10 →
      ∃ z : M, dist q z = dist p q ∧
        (∀ x : M, 0 < dist q x → dist q x + dist x z = dist q z → ∀ lam : ℝ, 0 < lam →
          lam * (dist p x - dist p q) ≤ lam * dist q x) ∧
        ∀ x : M, dist q x + dist x p = dist q p → ∀ lam : ℝ, 0 ≤ lam →
          lam * (dist p x - dist p q) ≤ 0 := by
  obtain ⟨θ, hθ, hθone, h⟩ := exists_radial_calibration.{u, v} (E := E) (H := H)
    (I := I) hσ hσone
  refine ⟨θ, hθ, hθone, ?_⟩
  intro M _ _ _ _ _ _ _ _ g hEnorm p hsec C _ o hC δ φ hδ q hq1 hq2
  obtain ⟨z, hz, -, hout, hin⟩ := h M g hEnorm p hsec C o hC φ hδ q hq1 hq2
  refine ⟨z, hz, fun x hx hxz lam hlam => ((hout x hx hxz).2.2 lam hlam).2, ?_⟩
  intro x hx lam hlam
  rw [hin x hx lam]
  have := mul_nonneg hlam dist_nonneg (a := lam) (b := dist q x)
  linarith

end Radial

end DifferentialGeometry.Geometry.Collapse
