module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Pullback
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

noncomputable section
open Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Topology.Covering.UniversalCover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

def _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.universalCover
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := UniversalCover M) :=
  { metric := fun t => liftedMetric (S.metric t) }

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.universalCover_scalar
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (x : UniversalCover M) :
    S.universalCover.scalar t x = S.scalar t (proj x) :=
  metricScalarAt_lifted (S.metric t) x

private theorem lifted_ricci (g : SmoothRiemannianMetric I M) (x : UniversalCover M)
    (v w : E) : ricciTensor (I := I) (liftedMetric g) x v w =
      ricciTensor (I := I) g (proj x) v w :=
  ricciTensor_lifted_natural g x v w
    (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric g) x)
    (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita g (proj x))

private theorem lifted_metricRicci (g : SmoothRiemannianMetric I M) (x : UniversalCover M)
    (slots : Fin 2 → E) : metricRicciAt (I := I) (liftedMetric g) x slots =
      metricRicciAt (I := I) g (proj x) slots := by
  have hslots₁ : (vec2 (I := I) (x := x) (slots 0) (slots 1) : Fin 2 → E) = slots := by
    ext i; fin_cases i <;> rfl
  have hslots₂ : (vec2 (I := I) (x := proj x) (slots 0) (slots 1) : Fin 2 → E) = slots := by
    ext i; fin_cases i <;> rfl
  have h₁ := metricRicciAt_apply_eq_ricciTensor (I := I) (liftedMetric g) x (slots 0) (slots 1)
  have h₂ := metricRicciAt_apply_eq_ricciTensor (I := I) g (proj x) (slots 0) (slots 1)
  exact (congrArg (metricRicciAt (liftedMetric g) x) hslots₁.symm).trans
    (h₁.trans ((lifted_ricci g x _ _).trans
      (h₂.symm.trans (congrArg (metricRicciAt g (proj x)) hslots₂))))

theorem IsSolutionOn.universalCover {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) :
    IsSolutionOn S.universalCover D where
  smoothMetric := by
    apply hS.smoothMetric.of_pullback (fun t => liftedMetric (S.metric t))
      proj (proj_contMDiff (I := I))
    intro t x v w
    rw [(proj_hasMFDerivAt_id (I := I) x).mfderiv]
    rfl
  smoothConnection := by
    intro t
    exact Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative
      (S.universalCover.metric (t : ℝ))
  equation := by
    intro t x v w
    have h := hS.equation t (proj x) v w
    have hRic := lifted_ricci (S.metric (t : ℝ)) x v w
    have hb := metricRicciAt_apply_eq_ricciTensor (I := I)
      (S.metric (t : ℝ)) (proj x) v w
    have hc := metricRicciAt_apply_eq_ricciTensor (I := I)
      (liftedMetric (S.metric (t : ℝ))) x v w
    change HasDerivWithinAt (fun s => (S.metric s).inner (proj x) v w)
      (-2 * metricRicciAt (S.metric (t : ℝ)) (proj x) (vec2 (x := proj x) v w))
      D.carrier (t : ℝ) at h
    have hd : metricRicciAt (S.metric (t : ℝ)) (proj x) (vec2 (x := proj x) v w) =
        metricRicciAt (liftedMetric (S.metric (t : ℝ))) x (vec2 (x := x) v w) :=
      hb.trans (hRic.symm.trans hc.symm)
    have hf : (fun s => (S.universalCover.metric s).inner x v w) =
        (fun s => (S.metric s).inner (proj x) v w) := by
      funext s
      exact (liftedMetric_inner_eq (S.metric s) x v w).symm
    change HasDerivWithinAt (fun s => (S.universalCover.metric s).inner x v w)
      (-2 * metricRicciAt (liftedMetric (S.metric (t : ℝ))) x (vec2 (x := x) v w))
      D.carrier (t : ℝ)
    rw [hf]
    exact h.congr_deriv (congrArg (fun z : ℝ => -2 * z) hd)
  scalarCont := by
    have heq : (fun q : ℝ × UniversalCover M => S.universalCover.scalar q.1 q.2) =
        (fun q : ℝ × M => S.scalar q.1 q.2) ∘
          (fun q : ℝ × UniversalCover M => (q.1, proj q.2)) := by
      funext q
      exact S.universalCover_scalar q.1 q.2
    rw [heq]
    exact hS.scalarCont.comp
      (continuous_fst.prodMk ((proj_contMDiff (I := I)).continuous.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  scalarTime := by
    intro K t htK hKsub x
    have heq : (fun s : ℝ => S.universalCover.scalar s x) =
        fun s : ℝ => S.scalar s (proj x) := by
      funext s
      exact S.universalCover_scalar s x
    rw [heq]
    exact hS.scalarTime htK hKsub (proj x)
  ricciCont := by
    apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      (hS.ricciCont.pullback_of_contMDiff _ proj ((proj_contMDiff (I := I)).of_le (by norm_num)))
    intro t _ x
    ext slots
    change metricRicciAt (S.metric t) (proj x)
      (fun k => mfderiv I I proj x (slots k)) =
      metricRicciAt (liftedMetric (S.metric t)) x slots
    rw [(proj_hasMFDerivAt_id (I := I) x).mfderiv]
    exact (lifted_metricRicci (S.metric t) x slots).symm
  rm04Cont := by
    apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      (hS.rm04Cont.pullback_of_contMDiff _ proj ((proj_contMDiff (I := I)).of_le (by norm_num)))
    intro t _ x
    ext slots
    change metricRm04At (S.metric t) (proj x)
      (fun k => mfderiv I I proj x (slots k)) =
      metricRm04At (liftedMetric (S.metric t)) x slots
    rw [(proj_hasMFDerivAt_id (I := I) x).mfderiv]
    exact (metricRm04At_liftedMetric_apply (S.metric t) x slots).symm
  ricciNormSpace := by
    intro t _ x
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (DifferentialGeometry.Geometry.Metric.Family.ricciNorm S.universalCover t) := by
      refine (contMDiff_normSq_twoTensor (S.universalCover.metric t)
        (metricRicci (S.universalCover.metric t))).congr ?_
      intro y
      simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
    exact hsm.mdifferentiableAt (by simp)
  ricciNormGrad := by
    intro t _ x
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (DifferentialGeometry.Geometry.Metric.Family.ricciNorm S.universalCover t) := by
      refine (contMDiff_normSq_twoTensor (S.universalCover.metric t)
        (metricRicci (S.universalCover.metric t))).congr ?_
      intro y
      simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
    exact Geometry.Operator.gradientFun_mdiffAt (S.universalCover.metric t) hsm x

omit [I.Boundaryless] in
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.universalCover_complete
    [SigmaCompactSpace M] [ConnectedSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) (hcomplete : RiemannianMetricComplete (S.metric t)) :
    let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    RiemannianMetricComplete (S.universalCover.metric t) := by
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact liftedMetric_complete (S.metric t) hcomplete

def CompleteBoundedCurvatureSolutionOn.universalCover {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [SigmaCompactSpace M] [ConnectedSpace M]
    (S : CompleteBoundedCurvatureSolutionOn (I := I) (M := M) (D := D)) :
    let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    CompleteBoundedCurvatureSolutionOn (I := I) (M := UniversalCover M) (D := D) := by
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact {
    solution := S.solution.universalCover
    isSolution := S.isSolution.universalCover S.solution
    complete := fun t ht => S.solution.universalCover_complete t (S.complete t ht)
    curvatureBound := by
      intro t ht
      obtain ⟨C, hC, hbound⟩ := S.curvatureBound t ht
      refine ⟨C, hC, fun x => ?_⟩
      change normSq0S (liftedMetric (S.solution.metric t)) x 4
        (metricRm04At (liftedMetric (S.solution.metric t)) x) ≤ C
      rw [normSq0S_metricRm04At_liftedMetric]
      exact hbound (proj x) }

end DifferentialGeometry.RicciFlow
