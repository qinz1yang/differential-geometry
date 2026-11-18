module

public import DifferentialGeometry.Geometry.Metric.Approximation.AnnularExactStrainerExplicit
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Geometry.Comparison.CurvatureRescaling
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow
public import DifferentialGeometry.Geometry.Metric.RiemannianShortCurves
public import DifferentialGeometry.Topology.MetricSpace.GeodesicMidpoint
public import DifferentialGeometry.Topology.MetricSpace.CurveMidpoint

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.MetricGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Inputs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

private theorem inducedMetricSpace_segments_of_complete {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g) :
    letI := inducedMetricSpace g
    ∀ x y : M, ∃ f : Icc (0 : ℝ) 1 → M,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
        ∀ s t, dist (f s) (f t) = dist x y * dist s t := by
  let := inducedMetricSpace g
  have hcomplete : CompleteSpace M := riemannianMetricComplete_iff_inducedEMetricSpace.mp hg
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsRiemannianManifold I M := inducedMetricSpace_isRiemannianManifold g
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  intro x y
  exact Metric.exists_metric_segment_of_approximate_midpoints (X := M)
    (Metric.approximate_midpoints_of_arbitrarily_short_curves (X := M)
      (fun a b η hη => DifferentialGeometry.Geometry.Metric.exists_arbitrarily_short_riemannian_curve
        g (inducedMetricSpace_hmetric g) a b hη)) x y

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem sectionalBoundedBelowAt_scaleMetric_iff {c : ℝ} (hc : 0 < c)
    {g : SmoothRiemannianMetric I M} {x : M} {K : ℝ} :
    SectionalBoundedBelowAt (scaleMetric c hc g) x K ↔ SectionalBoundedBelowAt g x (K * c) := by
  constructor
  · intro h
    exact h.of_scaleMetric hc
  · intro h
    have := h.scaleMetric c hc
    rwa [mul_div_cancel_right₀ K hc.ne'] at this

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
  · refine fourPointComparison_ball_of_complete_of_sectionalBoundedBelowAt hg p (by positivity) ?_ _ le_rfl
    intro y hy
    apply hsec y
    rw [← inducedMetricSpace_ball g] at hy ⊢
    exact _root_.Metric.ball_subset_ball (by norm_num) hy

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
  · refine fourPointComparison_ball_of_complete_of_sectionalBoundedBelowAt hg p (by positivity) ?_ _ le_rfl
    intro y hy
    apply hsec y
    rw [← inducedMetricSpace_ball g] at hy ⊢
    exact _root_.Metric.ball_subset_ball (by norm_num) hy

end Inputs

end DifferentialGeometry.MetricGeometry

end
