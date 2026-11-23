module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroSelection
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.MetricSegment
public import DifferentialGeometry.Geometry.Collapse.MetricCompletenessBounds
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeLimitProperties
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.ProperSpace
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_cone_at_infinity_package_of_sectional_nonneg {M : Type u} [mM : MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (hsec : ∀ y, SectionalBoundedBelowAt g y 0) (p : M) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
      ProperSpace C ∧ CompleteSpace C ∧
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
      fourPointComparison 0 (univ : Set C) ∧ dimH (univ : Set C) ≤ dimH (univ : Set M) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApprox M C (mM.rescale R⁻¹ (inv_pos.mpr hR)) mC p o ε) := by
  have := properSpace_of_riemannianEDistOf_eq g hmetric
  exact exists_cone_at_infinity_package_of_fourPointComparison_zero
    (fourPointComparison_zero_univ_of_sectional_nonneg g hmetric hsec)
    (segments_of_riemannianEDistOf_eq g hmetric) p

end DifferentialGeometry.Geometry.Collapse

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Real Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem model_clauses_of_sectional_nonneg {N : Type*} [MetricSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [SigmaCompactSpace N] [CompleteSpace N]
    [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
    [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
    (gN : SmoothRiemannianMetric I N) (hgN : IsMetricNorm (I := I) gN)
    (hsec : ∀ x, SectionalBoundedBelowAt gN x 0) :
    ProperSpace N ∧ fourPointComparison 0 (univ : Set N) ∧
      ∀ x y : N, ∃ f : Icc (0 : ℝ) 1 → N, Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧
        f ⟨1, by norm_num⟩ = y ∧ ∀ s t, dist (f s) (f t) = dist x y * dist s t := by
  have hmetric : ∀ a b : N, riemannianEDistOf (I := I) gN a b = ENNReal.ofReal (dist a b) := by
    intro a b
    rw [riemannianEDistOf_eq_riemannianEDist gN hgN, ← IsRiemannianManifold.out (I := I)]
    exact edist_dist a b
  exact ⟨properSpace_of_riemannianEDistOf_eq gN hmetric,
    fourPointComparison_zero_univ_of_sectional_nonneg gN hmetric hsec,
    segments_of_riemannianEDistOf_eq gN hmetric⟩

end DifferentialGeometry.Geometry.Collapse
