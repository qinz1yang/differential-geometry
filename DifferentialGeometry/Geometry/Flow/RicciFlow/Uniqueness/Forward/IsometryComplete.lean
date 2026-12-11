module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BufferedReference

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a₀ a b K : ℝ} (ha : a₀ < a) (hab : a < b)
    (hcarrier : Icc a₀ b ⊆ D.carrier) (hregular : Ioo a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.metric a₀))
    (hK : 0 ≤ K)
    (hcurvature : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (Phi : M ≃ₘ⟮I, I⟯ M)
    (hinitial : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric a) Phi = S.metric a) :
    ∀ t ∈ Icc a b,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi = S.metric t := by
  let P := S.pullback Phi
  have hP : IsSolutionOn P D := IsSolutionOn.pullback S hS Phi
  have hcurvatureP : ∀ t ∈ Icc a₀ b, ∀ x : M,
      normSq0S (P.metric t) x 4 (P.rm04 t x) ≤ K := by
    intro t ht x
    change normSq0S (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi) x 4
      (metricRm04At (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi) x) ≤ K
    rw [DifferentialGeometry.Geometry.Metric.Convergence.Naturality.riemannNormSq_cross]
    exact hcurvature t ht (Phi x)
  exact forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
    P S hP hS ha hab
    (fun t ht => hcarrier ⟨ha.le.trans ht.1, ht.2⟩) hcarrier
    (fun t ht => hregular ⟨ha.trans ht.1, ht.2⟩) hregular hcomplete hK hK
    (fun t ht => hcurvatureP t ⟨ha.le.trans ht.1, ht.2⟩) hcurvature hinitial

end DifferentialGeometry.RicciFlow
