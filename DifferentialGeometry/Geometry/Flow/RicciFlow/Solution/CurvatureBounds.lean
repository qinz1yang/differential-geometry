module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.UniformBounds
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private theorem exists_curvature_bound_on_closed_interval_of_innerProductSpace
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact (hS.smoothMetric.metricCLMSmoothAt
      (D.regular_isOpen.mem_nhds (hreg hp.1))).contMDiffWithinAt
  have hgram := DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn S.metric (Icc a b) hmetric
  exact DifferentialGeometry.Geometry.Metric.Family.rm04_slabSup S.metric S.metric S.metric hgram hgram hgram

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

theorem exists_curvature_bound_on_closed_interval_of_isSolutionOn
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := S.pullback Φ.symm
  have hU : IsSolutionOn U D := hS.pullback S Φ.symm
  obtain ⟨C, hC, hbound⟩ :=
    exists_curvature_bound_on_closed_interval_of_innerProductSpace U hU hreg
  refine ⟨C, hC, fun t ht x => ?_⟩
  have hb := hbound t ht x
  change normSq0S (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Φ.symm) x 4
    (metricRm04At (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Φ.symm) x) ≤ C at hb
  rw [DifferentialGeometry.Geometry.Metric.Convergence.Naturality.riemannNormSq_cross] at hb
  exact hb

omit [I.Boundaryless] in
theorem exists_curvature_bound_on_carrier_interval_of_isSolutionOn
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hsub : Set.Icc a b ⊆ D.carrier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : M,
      normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C := by
  have hg : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Set.Icc a b)
      (fun t x => DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField (I := I) (S.metric t) x) := by
    have hmono := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
      hS.smoothMetric.metricTensor_cont (by intro s hs; exact hsub hs)
    refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr (I := I) (M := M) hmono ?_
    intro t _ x
    rfl
  have hA : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4 (Set.Icc a b)
      (fun t x => S.rm04 t x) :=
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hS.rm04Cont
      (by intro s hs; exact hsub hs)
  obtain ⟨C, hC⟩ := (isCompact_univ :
      IsCompact (Set.univ : Set ({t : ℝ // t ∈ Set.Icc a b} × M))).exists_bound_of_continuousOn
    (DifferentialGeometry.Geometry.Metric.Family.continuous_normSq0S_family (I := I) S.metric
      (fun t x => S.rm04 t x) hg hA).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht x => ?_⟩
  have h := hC (⟨t, ht⟩, x) (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h
  have hfin : normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ max C 0 :=
    (le_abs_self _).trans (h.trans (le_max_left _ _))
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hfin

end DifferentialGeometry.RicciFlow
