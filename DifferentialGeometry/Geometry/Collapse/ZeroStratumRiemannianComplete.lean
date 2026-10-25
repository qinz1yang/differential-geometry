import DifferentialGeometry.Geometry.Collapse.OriginalRadialSplitting
import DifferentialGeometry.Geometry.Metric.Approximation.AnnularExactStrainerExplicit
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli
import DifferentialGeometry.Geometry.Metric.Approximation.AnnularExactStrainer
import DifferentialGeometry.Geometry.Metric.Approximation.LineUnitBallSplitting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroSelection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Inputs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem inducedMetricSpace_fourPointComparison_levels_of_complete
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete (I := I) g) (o : M)
    {κ R : ℝ} (hκ : 0 ≤ κ)
    (hsec : ∀ y ∈ riemannianBallOf g o (8 * R), SectionalBoundedBelowAt g y (-κ)) :
    letI := inducedMetricSpace g
    ∀ K : ℝ, κ ≤ K → fourPointComparison K (ball o R) := by
  let := inducedMetricSpace g
  have : CompleteSpace M := riemannianMetricComplete_iff_inducedMetricSpace.mp hg
  intro K hK
  apply fourPointComparison_of_sectional_lower_bound_on_eight_ball g
    (inducedMetricSpace_hmetric g) o (hκ.trans hK)
  intro y hy
  rw [inducedMetricSpace_ball g o (8 * R)] at hy
  exact (hsec y hy).mono (by linarith)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem dimH_le_finrank_inducedMetricSpace (g : SmoothRiemannianMetric I M) (s : Set M) :
    letI := inducedMetricSpace g
    dimH s ≤ Module.finrank ℝ E := by
  let := inducedMetricSpace g
  exact (dimH_mono (subset_univ s)).trans
    (dimH_univ_le_finrank_of_riemannian_distance g (inducedMetricSpace_hmetric g))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem sectionalBoundedBelowAt_scaleMetric_of_riemannianBallOf_four_hundred
    {g : SmoothRiemannianMetric I M} {p q : M}
    (hsec : ∀ y ∈ riemannianBallOf g p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2)))
    {σ lam : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hlam : 0 < lam) (hσinv : σ⁻¹ ≤ lam)
    (hsub : ∀ z ∈ riemannianBallOf g q (σ⁻¹ / lam), z ∈ riemannianBallOf g p 400) :
    ∀ y ∈ riemannianBallOf (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) q σ⁻¹,
      SectionalBoundedBelowAt (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) y (-σ) := by
  intro y hy
  have hy' : y ∈ riemannianBallOf g q (σ⁻¹ / lam) := by
    have h := riemannianBallOf_scaleMetric (lam ^ 2) (pow_pos hlam 2) g q (σ⁻¹ / lam)
    rw [Real.sqrt_sq hlam.le, show lam * (σ⁻¹ / lam) = σ⁻¹ by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hlam.ne']] at h
    rwa [h] at hy
  have hσlam : 1 ≤ σ * lam := by
    have h := mul_le_mul_of_nonneg_left hσinv hσ.le
    rwa [mul_inv_cancel₀ hσ.ne'] at h
  exact (sectionalBoundedBelowAt_scaleMetric_iff (pow_pos hlam 2)).mpr
    ((hsec y (hsub y hy')).mono (show (-σ) * lam ^ 2 ≤ -((1 / 60) ^ 2) by
      nlinarith [hσlam, hσinv, hσone, hσ, hlam]))

end Inputs

theorem exists_annular_exact_scale_strainer_riemannian_of_complete {σ : ℝ} (hσ : 0 < σ)
    (hσone : σ < 1) :
    ∃ θ δσ Λσ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < δσ ∧ 0 < Λσ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
        [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete (I := I) g → ∀ p : M,
      (∀ y ∈ riemannianBallOf g p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2))) →
      letI := inducedMetricSpace g
      ∀ (C : Type v) [MetricSpace C] (o : C), RadialConeData o →
      ∀ {δ : ℝ}, KleinerLottApprox p o δ → δ < δσ →
      ∀ q : M, 1 / 10 ≤ dist p q → dist p q ≤ 10 → ∀ (lam : ℝ) (hlam : 0 < lam), Λσ ≤ lam →
      (∀ y ∈ riemannianBallOf (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) q σ⁻¹,
        SectionalBoundedBelowAt (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) y (-σ)) ∧
      ∃ a b z : M,
        dist q z = dist p q ∧ 2 * dist p q - dist p z < 15 * δ ∧
        Real.pi - θ <
          comparisonAngleNegCurvature ((1 / 60) ^ 2) (dist q p) (dist q z) (dist p z) ∧
        dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
        dist q a + dist a p = dist q p ∧ dist q b + dist b z = dist q z ∧
        Real.pi - σ < comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
          (lam * dist a b) := by
  obtain ⟨θ, δσ, Λσ, hθ, hθone, hδσ, hΛσ, hK⟩ := exists_annular_exact_scale_strainer.{u, v} hσ hσone
  refine ⟨θ, δσ, max Λσ σ⁻¹, hθ, hθone, hδσ, lt_max_of_lt_left hΛσ, ?_⟩
  intro M _ _ _ _ _ _ g hg p hsec
  let := inducedMetricSpace g
  intro C _ o H δ φ hδ q hq1 hq2 lam hlam hΛ
  refine ⟨?_, hK M C (inducedMetricSpace_segments_of_complete hg) p o H φ hδ ?_
    q hq1 hq2 lam ((le_max_left _ _).trans hΛ)⟩
  · refine sectionalBoundedBelowAt_scaleMetric_of_riemannianBallOf_four_hundred hsec hσ hσone
      hlam ((le_max_right _ _).trans hΛ) ?_
    intro y hy
    rw [← inducedMetricSpace_ball g] at hy ⊢
    have h1 : dist y q < σ⁻¹ / lam := hy
    have hs1 : σ⁻¹ / lam ≤ 1 := by
      rw [div_le_one hlam]
      exact (le_max_right _ _).trans hΛ
    change dist y p < 400
    linarith [dist_triangle y q p, dist_comm q p]
  · refine inducedMetricSpace_fourPointComparison_levels_of_complete hg p (by positivity) ?_ _ le_rfl
    intro y hy
    apply hsec y
    rw [← inducedMetricSpace_ball g] at hy ⊢
    exact _root_.Metric.ball_subset_ball (by norm_num) hy

theorem exists_line_unit_ball_splitting_parameter_riemannian_of_complete {β : ℝ} (hβ : 0 < β)
    (hβone : β < 1) :
    ∃ δℓ Λℓ : ℝ, 0 < δℓ ∧ 0 < Λℓ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
        [SigmaCompactSpace M] [ConnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete (I := I) g → ∀ p : M,
      (∀ y ∈ riemannianBallOf g p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2))) →
      letI m := inducedMetricSpace g
      ∀ {δ o : ℝ}, KleinerLottApprox p o δ → δ < δℓ →
      ∀ q ∈ ball p 1, ∀ (lam : ℝ) (hlam : 0 < lam), Λℓ ≤ lam →
        @HasEuclideanSplitting.{u, 0} M (m.rescale lam hlam) q 1 β := by
  obtain ⟨δℓ, Λℓ, hδℓ, hΛℓ, hK⟩ := exists_line_unit_ball_splitting_parameter.{u}
    (n := Module.finrank ℝ E) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hβ hβone
  refine ⟨δℓ, Λℓ, hδℓ, hΛℓ, ?_⟩
  intro M _ _ _ _ _ _ g hg p hsec
  let m := inducedMetricSpace g
  have : CompleteSpace M := riemannianMetricComplete_iff_inducedMetricSpace.mp hg
  have hsec' : ∀ y ∈ riemannianBallOf g p (8 * 7), SectionalBoundedBelowAt g y (-((1 / 60) ^ 2)) := by
    intro y hy
    apply hsec y
    have hsub : riemannianBallOf g p (8 * 7) ⊆ riemannianBallOf g p 400 := by
      rw [← inducedMetricSpace_ball g, ← inducedMetricSpace_ball g]
      exact _root_.Metric.ball_subset_ball (by norm_num)
    exact hsub hy
  intro δ o
  exact hK M (inducedMetricSpace_segments_of_complete hg)
    p (dimH_le_finrank_inducedMetricSpace g _)
    (inducedMetricSpace_fourPointComparison_levels_of_complete hg p (by positivity) hsec' _ le_rfl)

theorem annular_exact_scale_strainer_riemannian_explicit_of_complete {σ θ : ℝ} (hσ : 0 < σ)
    (hσone : σ < 1) (hθ : 0 < θ) (hθpi : θ < Real.pi / 2)
    (hθside : annularStrainerSide σ < 2 * σ⁻¹ * Real.cos (θ / 2))
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
    [SigmaCompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete (I := I) g) (p : M)
    (hsec : ∀ y ∈ riemannianBallOf g p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2)))
    {C : Type*} [MetricSpace C] (o : C) (H : RadialConeData o) :
    letI := inducedMetricSpace g
    ∀ {δ : ℝ}, KleinerLottApprox p o δ →
      δ < min ((1 / 10) / 60) (min (1 / (4 * 10 + 20)) ((1 / 10) * (1 - Real.cos θ) / 60)) →
      ∀ q : M, 1 / 10 ≤ dist p q → dist p q ≤ 10 → ∀ (lam : ℝ) (hlam : 0 < lam),
      max (2 * σ⁻¹ / (1 / 10)) (max ((1 / 60) / Real.sqrt σ) 2) ≤ lam →
      (∀ y ∈ riemannianBallOf (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) q σ⁻¹,
        SectionalBoundedBelowAt (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) y (-σ)) ∧
      ∃ a b z : M,
        dist q z = dist p q ∧ 2 * dist p q - dist p z < 15 * δ ∧
        Real.pi - θ <
          comparisonAngleNegCurvature ((1 / 60) ^ 2) (dist q p) (dist q z) (dist p z) ∧
        dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
        dist q a + dist a p = dist q p ∧ dist q b + dist b z = dist q z ∧
        Real.pi - σ < comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
          (lam * dist a b) := by
  let := inducedMetricSpace g
  intro δ φ hδ q hq1 hq2 lam hlam hΛ
  have hσinv : σ⁻¹ ≤ lam := by
    have h := (le_max_left _ _).trans hΛ
    have hpos : 0 ≤ σ⁻¹ := (inv_pos.mpr hσ).le
    have he : 2 * σ⁻¹ / (1 / 10) = 20 * σ⁻¹ := by ring
    rw [he] at h
    linarith
  refine ⟨?_, annular_exact_scale_strainer_explicit hσ hσone hθ hθpi hθside
    (inducedMetricSpace_segments_of_complete hg) p o H φ hδ ?_ q hq1 hq2 lam hΛ⟩
  · refine sectionalBoundedBelowAt_scaleMetric_of_riemannianBallOf_four_hundred hsec hσ hσone
      hlam hσinv ?_
    intro y hy
    rw [← inducedMetricSpace_ball g] at hy ⊢
    have h1 : dist y q < σ⁻¹ / lam := hy
    have hs1 : σ⁻¹ / lam ≤ 1 := by
      rw [div_le_one hlam]
      exact hσinv
    change dist y p < 400
    linarith [dist_triangle y q p, dist_comm q p]
  · refine inducedMetricSpace_fourPointComparison_levels_of_complete hg p (by positivity) ?_ _ le_rfl
    intro y hy
    apply hsec y
    rw [← inducedMetricSpace_ball g] at hy ⊢
    exact _root_.Metric.ball_subset_ball (by norm_num) hy

end DifferentialGeometry.Geometry.Collapse
