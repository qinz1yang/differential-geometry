module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
public import DifferentialGeometry.Geometry.Metric.Family.Gauge

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metricGaugeVelocityWithin_eq_ricciSharp [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {J : Set ℝ} {t : ℝ}
    (ht : t ∈ D.regular) (hJ : UniqueDiffWithinAt ℝ J t) (x : M) :
    metricGaugeVelocityWithin S.metric J t x =
      ricciSharp (I := I) (S.metric t) x := by
  apply DifferentialGeometry.metricGaugeVelocityWithin_eq_ricciSharp_of_hasDerivWithinAt S.metric hJ x
    (((hS.smoothMetric.metricCLMSmoothAt
      (x := x) (D.regular_isOpen.mem_nhds ht)).contMDiffWithinAt).of_le (by simp))
  intro v w
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
    (metricDerivAt S hS ⟨t, ht⟩ x v w).hasDerivWithinAt (s := J)

theorem metricGaugeVelocity_eq_ricciSharp [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    metricGaugeVelocity S.metric t x =
      ricciSharp (I := I) (S.metric t) x := by
  have h := metricGaugeVelocityWithin_eq_ricciSharp S hS ht
    (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := t)) x
  rw [metricGaugeVelocityWithin_eq_metricGaugeVelocity _ (by simp) _] at h
  exact h

theorem exists_uhlenbeck_isometry_on_interval [I.Boundaryless]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hJD : J ⊆ D.regular)
    (h : RiemannianMetric V) (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ : TotalSpace (F →L[ℝ] E)
        (fun x => V x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.metric t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (F →L[ℝ] E) (fun x => V x →L[ℝ] TangentSpace I x)))
        (J ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => (⟨p.2, (ι p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] F) (fun x => TangentSpace I x →L[ℝ] V x)))
        (J ×ˢ (univ : Set M)) ∧
      (∀ x v, ∀ t ∈ J, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (I := I) (S.metric t) x (ι t x v)) J t) ∧
      ∀ t ∈ J, ∀ x v w,
        (S.metric t).inner x (ι t x v) (ι t x w) = h.inner x v w := by
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) := fun p hp =>
    (hS.smoothMetric.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds (hJD hp.1))).contMDiffWithinAt
  apply DifferentialGeometry.exists_metric_freezing_isometry_of_hasDerivWithinAt_ricci hJ ht₀ S.metric hg
    (h := h) (ι₀ := ι₀) (hι₀ := hι₀) (h₀ := h₀)
  intro t ht x v w
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
    (metricDerivAt S hS ⟨t, hJD ht⟩ x v w).hasDerivWithinAt (s := J)

end DifferentialGeometry.RicciFlow
