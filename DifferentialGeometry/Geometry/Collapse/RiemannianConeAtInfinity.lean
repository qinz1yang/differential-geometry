module

public import DifferentialGeometry.Geometry.Collapse.CompleteRiemannianSegments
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

theorem properSpace_of_riemannianEDistOf_eq {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) :
    ProperSpace M := by
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  refine ProperSpace.of_isCompact_closedBall_of_le 0 fun p r hr => ?_
  have heq : Metric.closedBall p r = riemannianClosedBallOf g p r := by
    ext y
    rw [Metric.mem_closedBall, dist_comm]
    change dist p y ≤ r ↔ riemannianEDistOf (I := I) g p y ≤ ENNReal.ofReal r
    rw [hmetric, ENNReal.ofReal_le_ofReal_iff hr]
  rw [heq]
  exact isCompact_riemannianClosedBallOf hg p r

theorem fourPointComparison_zero_univ_of_sectional_nonneg {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
    (hsec : ∀ y, SectionalBoundedBelowAt g y 0) :
    fourPointComparison 0 (univ : Set M) := by
  intro z _ a _ b _ c _ hax hbx hcx
  let R := 1 + dist a z + dist b z + dist c z
  have hz : z ∈ ball z R := by
    simp only [mem_ball, dist_self, R]
    positivity
  have ha : a ∈ ball z R := by
    simp only [mem_ball, R]
    linarith [dist_nonneg (x := b) (y := z), dist_nonneg (x := c) (y := z)]
  have hb : b ∈ ball z R := by
    simp only [mem_ball, R]
    linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := c) (y := z)]
  have hc : c ∈ ball z R := by
    simp only [mem_ball, R]
    linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := b) (y := z)]
  exact fourPointComparison_of_sectional_lower_bound_on_eight_ball g hmetric z le_rfl
    (fun y _ => by rw [neg_zero]; exact hsec y) z hz a ha b hb c hc hax hbx hcx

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
