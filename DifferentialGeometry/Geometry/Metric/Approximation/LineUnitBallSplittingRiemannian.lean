module

public import DifferentialGeometry.Geometry.Metric.Approximation.LineUnitBallSplitting
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpaceDimension
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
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

universe u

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
  have : CompleteSpace M := riemannianMetricComplete_iff_inducedEMetricSpace.mp hg
  have hsec' : ∀ y ∈ riemannianBallOf g p (8 * 7), SectionalBoundedBelowAt g y (-((1 / 60) ^ 2)) := by
    intro y hy
    apply hsec y
    have hsub : riemannianBallOf g p (8 * 7) ⊆ riemannianBallOf g p 400 := by
      rw [← inducedMetricSpace_ball g, ← inducedMetricSpace_ball g]
      exact _root_.Metric.ball_subset_ball (by norm_num)
    exact hsub hy
  intro δ o
  exact hK M (inducedMetricSpace_segments_of_complete hg)
    p (DifferentialGeometry.dimH_le_finrank_inducedMetricSpace g _)
    (fourPointComparison_ball_of_complete_of_sectionalBoundedBelowAt hg p (by positivity) hsec' _ le_rfl)

end Inputs

end DifferentialGeometry.MetricGeometry

end
