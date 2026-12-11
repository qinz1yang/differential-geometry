module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.ModelChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeMonotonicity

public section

set_option autoImplicit false


namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem redVolume_anti_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ K)
    {tau₁ tau₂ : ℝ} (htau₁ : 0 < tau₁) (h12 : tau₁ ≤ tau₂)
    (hslab : Icc (T - tau₂) T ⊆ D.regular) :
    redVolume S T x tau₂ ≤ redVolume S T x tau₁ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := S.pullback Φ.symm
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨by simpa using (NeZero.ne (Module.finrank ℝ E))⟩
  have hU : IsSolutionOn U D := hS.pullback S Φ.symm
  have hcomplete : RiemannianMetricComplete (I := J) (U.metric T) :=
    RiemannianMetricComplete.pullbackCross (S.metric T) Φ.symm hg
  have hRmU : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := J) (U.metric t) z 4 (U.rm04 t z) ≤ K := by
    intro sigma hsigma hreg
    obtain ⟨K, hK⟩ := hRm sigma hsigma hreg
    refine ⟨K, fun t ht z => ?_⟩
    change normSq0S (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Φ.symm) z 4
      (metricRm04At (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Φ.symm) z) ≤ K
    rw [riemannNormSq_cross]
    exact hK t ht z
  have h := DifferentialGeometry.RicciFlow.redVolume_anti_of_rm
    U hU T hcomplete x hRmU htau₁ h12 hslab
  change redVolume U T x tau₂ ≤ redVolume U T x tau₁ at h
  rw [redVolume_transContinuousLinearEquiv S e T x tau₂,
    redVolume_transContinuousLinearEquiv S e T x tau₁] at h
  exact h

end DifferentialGeometry.RicciFlow.Perelman
