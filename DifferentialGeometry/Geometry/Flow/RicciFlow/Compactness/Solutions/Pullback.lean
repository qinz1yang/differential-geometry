module

public import DifferentialGeometry.Geometry.Metric.Family.SolutionFamilyPullbackSymm
public import DifferentialGeometry.Geometry.Metric.Family.SolutionFamilyPullback
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Family.Pullback
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic

@[expose] public section

section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff ENNReal

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace DifferentialGeometry
namespace RicciFlow

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ F] in
private theorem pullback_cross_coeff_eq
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (Φ : M ≃ₘ⟮I, J⟯ N)
    (x : M) (X Y : TangentSpace I x) :
    (fun t : ℝ => ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback (I := I) S Φ).metric t).inner x X Y)
      = fun t : ℝ => (S.metric t).inner (Φ x)
          (mfderiv I J (Φ : M → N) x X) (mfderiv I J (Φ : M → N) x Y) := by
  funext t
  exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (I := I) (S.metric t) Φ x X Y

variable [T2Space M] [T2Space N]
variable [BoundarylessManifold I M] [BoundarylessManifold J N]

private theorem pullback_equation
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hS : IsSolutionOn (I := J) S D)
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    MetricVariationEquationOn (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ) D := by
  intro t x X Y
  have hcoeff := pullback_cross_coeff_eq S Φ x X Y
  have hric :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I)
          (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).ricciAt (t : ℝ) x X Y
        = DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := J) S.ricciAt (t : ℝ) (Φ x)
            (mfderiv I J (Φ : M → N) x X) (mfderiv I J (Φ : M → N) x Y) := by
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField_apply]
    change metricRicciAt (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric (t : ℝ)) Φ) x (vec2 X Y)
        = metricRicciAt (I := J) (S.metric (t : ℝ)) (Φ x)
            (vec2 (mfderiv I J (Φ : M → N) x X) (mfderiv I J (Φ : M → N) x Y))
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    exact ricciTensor_cross (S.metric (t : ℝ)) Φ x X Y
  rw [hcoeff, hric]
  exact hS.equation t (Φ x)
    (mfderiv I J (Φ : M → N) x X) (mfderiv I J (Φ : M → N) x Y)

theorem IsSolutionOn.pullback {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := N)) (hS : IsSolutionOn (I := J) S D)
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsSolutionOn (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ) D where
  smoothMetric := hS.smoothMetric.pullback S.metric Φ
  smoothConnection := by
    intro t
    exact leviCivitaConnection_contMDiffCovariantDerivative
      ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).metric (t : ℝ))
  equation := pullback_equation S hS Φ
  scalarCont := by
    have heq : (fun q : ℝ × M => (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).scalar q.1 q.2)
        = (fun p : ℝ × N => S.scalar p.1 p.2)
            ∘ (fun q : ℝ × M => ((q.1, Φ q.2) : ℝ × N)) := by
      funext q
      exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback_scalar S Φ q.1 q.2
    rw [heq]
    exact hS.scalarCont.comp
      (continuous_fst.prodMk (Φ.continuous.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  scalarTime := by
    intro K t htK hKsub x
    have heq : (fun s : ℝ => (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).scalar s x)
        = fun s : ℝ => S.scalar s (Φ x) := by
      funext s
      exact DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback_scalar S Φ s x
    rw [heq]
    exact hS.scalarTime htK hKsub (Φ x)
  ricciCont := by
    apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.pullback
        (fun t x => S.ricci t x) hS.ricciCont Φ)
    intro t _ht x
    ext slots
    exact (metricRicci_cross (S.metric t) Φ x slots).symm
  rm04Cont := by
    apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.pullback
        (fun t x => S.rm04 t x) hS.rm04Cont Φ)
    intro t _ht x
    ext slots
    exact (metricRm04_cross (S.metric t) Φ x slots).symm
  ricciNormSpace := by
    intro t _ht x
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ) t) := by
      refine (contMDiff_normSq_twoTensor (I := I)
        ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).metric t)
        (metricRicci ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).metric t))).congr ?_
      intro y
      simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
    exact hsm.mdifferentiableAt (by simp)
  ricciNormGrad := by
    intro t _ht x
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ) t) := by
      refine (contMDiff_normSq_twoTensor (I := I)
        ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).metric t)
        (metricRicci ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).metric t))).congr ?_
      intro y
      simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
    exact gradientFun_mdiffAt ((DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S Φ).metric t) hsm x

def CompleteBoundedCurvatureSolutionOn.pullback {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [SigmaCompactSpace M] [SigmaCompactSpace N]
    (S : CompleteBoundedCurvatureSolutionOn (I := J) (M := N) (D := D))
    (Φ : M ≃ₘ⟮I, J⟯ N) :
    CompleteBoundedCurvatureSolutionOn (I := I) (M := M) (D := D) where
  solution := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback S.solution Φ
  isSolution := IsSolutionOn.pullback S.solution S.isSolution Φ
  complete t ht := RiemannianMetricComplete.pullbackCross (S.solution.metric t) Φ
    (S.complete t ht)
  curvatureBound t ht := by
    obtain ⟨C, hC, hbound⟩ := S.curvatureBound t ht
    refine ⟨C, hC, fun x => ?_⟩
    change normSq0S (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.solution.metric t) Φ) x 4
      (metricRm04At (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.solution.metric t) Φ) x) ≤ C
    rw [riemannNormSq_cross]
    exact hbound (Φ x)

end Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

def solutionOnPullback [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) := by
  exact { metric := fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric t) Φ }

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem solutionOnPullback_eq_pullback
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N) :
    solutionOnPullback S Φ = S.pullback Φ := by
  simp only [solutionOnPullback, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.pullback,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] in
private theorem pullback_coeff_eq
    [T2Space M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N)
    (x : M) (X Y : TangentSpace I x) :
    (fun t : ℝ => ((solutionOnPullback (I := I) S Φ).metric t).inner x X Y)
      = fun t : ℝ => (S.metric t).inner (Φ x)
          (mfderiv I I (Φ : M → N) x X) (mfderiv I I (Φ : M → N) x Y) := by
  funext t
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) (S.metric t) Φ x X Y

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricFamilySmoothOn_pullback
    [T2Space M]
    [T2Space N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) D (solutionOnPullback (I := I) S Φ).metric := by
  change DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric t) Φ)
  simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
    hS.smoothMetric.pullback S.metric Φ

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricVariationEquation_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    MetricVariationEquationOn (I := I) (solutionOnPullback (I := I) S Φ) D := by
  intro t x X Y
  have hcoeff := pullback_coeff_eq (I := I) S Φ x X Y
  have hric :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I)
          (solutionOnPullback (I := I) S Φ).ricciAt (t : ℝ) x X Y
        = DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt (t : ℝ) (Φ x)
            (mfderiv I I (Φ : M → N) x X) (mfderiv I I (Φ : M → N) x Y) := by
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField_apply]
    change metricRicciAt (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric (t : ℝ)) Φ) x (vec2 X Y)
        = metricRicciAt (I := I) (S.metric (t : ℝ)) (Φ x)
            (vec2 (mfderiv I I (Φ : M → N) x X) (mfderiv I I (Φ : M → N) x Y))
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback (I := I)
      (S.metric (t : ℝ)) Φ x X Y
  rw [hcoeff, hric]
  exact hS.equation t (Φ x)
    (mfderiv I I (Φ : M → N) x X) (mfderiv I I (Φ : M → N) x Y)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N) (t : ℝ) (x : M) :
    (solutionOnPullback (I := I) S Φ).scalar t x = S.scalar t (Φ x) := by
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, solutionOnPullback]
  exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricScalarAt_pullback (I := I)
    (S.metric t) Φ x

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarCont_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    ContinuousOn (fun q : ℝ × M => (solutionOnPullback (I := I) S Φ).scalar q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)) := by
  have heq : (fun q : ℝ × M => (solutionOnPullback (I := I) S Φ).scalar q.1 q.2)
      = (fun p : ℝ × N => S.scalar p.1 p.2)
          ∘ (fun q : ℝ × M => ((q.1, Φ q.2) : ℝ × N)) := by
    funext q; exact scalar_pullback (I := I) S Φ q.1 q.2
  rw [heq]
  exact hS.scalarCont.comp
    (continuous_fst.prodMk ((Φ.continuous).comp continuous_snd)).continuousOn
    (fun q hq => ⟨hq.1, Set.mem_univ _⟩)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalarTime_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) {K : Set ℝ} {t : ℝ} (htK : t ∈ K) (hKsub : K ⊆ D.carrier)
    (x : M) :
    DifferentiableWithinAt ℝ
      (fun s : ℝ => (solutionOnPullback (I := I) S Φ).scalar s x) K t := by
  have heq : (fun s : ℝ => (solutionOnPullback (I := I) S Φ).scalar s x)
      = fun s : ℝ => S.scalar s (Φ x) := by
    funext s; exact scalar_pullback (I := I) S Φ s x
  rw [heq]
  exact hS.scalarTime htK hKsub (Φ x)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciNorm_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N) (t : ℝ) (x : M) :
    DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (solutionOnPullback (I := I) S Φ) t x = DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t (Φ x) := by
  obtain ⟨B, hB⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric t) Φ) x
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric t) Φ) x 2
        (metricRicci (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric t) Φ) x)
      = DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) (Φ x) 2
          (metricRicci (I := I) (S.metric t) (Φ x))
  exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.normSq0S_pullback_eval_of_orthonormal (I := I)
    (g := S.metric t) Φ x 2 B hB
    (metricRicci (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (S.metric t) Φ) x)
    (metricRicci (I := I) (S.metric t) (Φ x))
    (fun slots => metricRicci_pullback_eval (S.metric t) Φ x slots)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciNormSpace_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) (t : ℝ) (ht : t ∈ D.carrier) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (solutionOnPullback (I := I) S Φ) t) x := by
  have heq : DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (solutionOnPullback (I := I) S Φ) t
      = (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) S t) ∘ (Φ : M → N) := by
    funext y; exact ricciNorm_pullback (I := I) S Φ t y
  rw [heq]
  exact (hS.ricciNormSpace t ht (Φ x)).comp x
    (Φ.contMDiff.mdifferentiableAt (by simp))

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricciCont_pullback
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 D.carrier
      (fun t x => (solutionOnPullback (I := I) S Φ).ricci t x) := by
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
    (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.pullback (I := I)
      (fun t x => S.ricci t x) hS.ricciCont Φ)
  intro t _ht x
  ext slots
  exact (metricRicci_pullback_eval (S.metric t) Φ x slots).symm

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rm04Cont_pullback
    [T2Space M]
    [T2Space N]
    [IsManifold I 1 M]
    [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4 D.carrier
      (fun t x => (solutionOnPullback (I := I) S Φ).rm04 t x) := by
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
    (DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.pullback (I := I)
      (fun t x => S.rm04 t x) hS.rm04Cont Φ)
  intro t _ht x
  ext slots
  exact (DifferentialGeometry.Geometry.Curvature.metricRm04_pullback_eval (I := I) (S.metric t) Φ x slots).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [CompleteSpace E] in
theorem smoothConnection_pullback
    [T2Space M]
    [IsManifold I 1 M]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (Φ : M ≃ₘ⟮I, I⟯ N) :
    ConnectionFamilySmoothOn (I := I) ((solutionOnPullback (I := I) S Φ).family D) := by
  intro t
  exact leviCivitaConnection_contMDiffCovariantDerivative (I := I)
    ((solutionOnPullback (I := I) S Φ).metric (t : ℝ))

omit [FiniteDimensional ℝ E] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isSolutionOn_pullback
    [FiniteDimensional ℝ E]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold I N]
    [IsManifold I 1 M] [IsManifold I 1 N]
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn (I := I) S D)
    (Φ : M ≃ₘ⟮I, I⟯ N) :
    IsSolutionOn (I := I) (solutionOnPullback (I := I) S Φ) D := by
  rw [solutionOnPullback_eq_pullback]
  exact hS.pullback S Φ

end RicciFlow
end DifferentialGeometry

end

end
section

set_option autoImplicit false

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {D : Analysis.TimeInterval.RealTimeInterval}

end DifferentialGeometry.RicciFlow

end
