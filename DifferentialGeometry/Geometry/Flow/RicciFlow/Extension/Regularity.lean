module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RicciTimeContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramMetricFamilySmoothOn
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Analysis.Matrix.SmoothInverse
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.FirstOrder.DirichletPairing
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff


variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricVariationEquationOn_of_pde
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hpde : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x v w)
        (Set.Ici a) t) :
    MetricVariationEquationOn (I := I)
      ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) := by
  intro t x X Y
  have ht : (t : ℝ) ∈ Set.Ioo a b := t.2
  have htmem : (t : ℝ) ∈ Set.Ico a b := Set.Ioo_subset_Ico_self ht
  have h : HasDerivWithinAt (fun s : ℝ => (g s).inner x X Y)
      ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g (t : ℝ)) x X Y)
      (Set.Ico a b) (t : ℝ) :=
    (hpde (t : ℝ) htmem x X Y).mono Set.Ico_subset_Ici_self
  simpa [MetricVariationEquationOn,
    DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyVariationEquationOn,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen,
    metricRicciAt_apply_eq_ricciTensor] using h

omit [I.Boundaryless] in
omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem solutionOn_of_joint [I.Boundaryless]
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hjoint : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ t ∈ Set.Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g t) x v w)
        (Set.Ici a) t) :
    IsSolutionOn (I := I)
      ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closedOpen a b hab) := by
  have hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => (hjoint x₀ i j).mono (Set.prod_mono_left Set.Ioo_subset_Ico_self)
  have hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => (hjoint x₀ i j).continuousOn
  refine
    { smoothMetric := DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_of_chartGram (I := I) g hab hsmooth hcont
      smoothConnection := ?_
      equation := metricVariationEquationOn_of_pde (I := I) g hab hpde
      scalarCont := ?_
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := ?_
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · intro t
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection,
      DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn.connectionAt]
      using leviCivitaConnection_contMDiffCovariantDerivative (I := I) (g (t : ℝ))
  · exact (DifferentialGeometry.Geometry.Curvature.scalarCont_of_joint (I := I) g (Set.Ico a b) hjoint).congr
      (fun _ _ => rfl)
  · intro K t ht hK x
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using
      (scalarTime_of_joint (I := I) g (Set.Ico a b) (uniqueDiffOn_Ico a b) hjoint t
        (hK ht) x).mono hK
  · refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
        (I := I) g (Set.Ico a b) hjoint).1
      (fun t _ x => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  · refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      (DifferentialGeometry.Geometry.Curvature.rm04Cont_of_joint (I := I) g (Set.Ico a b) hjoint)
      (fun t _ x => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply]
  · intro t ht x
    have h := (DifferentialGeometry.Geometry.Connection.MetricTrace.contMDiff_normSq_twoTensor (I := I) (M := M)
      (g (t : ℝ)) (metricRicci (I := I) (M := M) (g (t : ℝ)))).mdifferentiableAt
      (by simp) (x := x)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
  · intro t ht x
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
          ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)) := by
      refine (DifferentialGeometry.Geometry.Connection.MetricTrace.contMDiff_normSq_twoTensor (I := I) (M := M)
        (g (t : ℝ)) (metricRicci (I := I) (M := M) (g (t : ℝ)))).congr ?_
      intro y
      simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
    exact gradientFun_mdiffAt (I := I) (g (t : ℝ)) hs x

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem isSolutionOn_of_metric_extension
    {α omega b : ℝ} (hαb : α < b) (hαω : α < omega)
    (g_ext : ℝ → SmoothRiemannianMetric I M)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S (Analysis.TimeInterval.RealTimeInterval.closedOpen α omega hαω))
    (hagree : ∀ s : ℝ, s < omega → g_ext s = S.metric s)
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_ext p.1) x₀ p.2 i j)
        (Set.Ioo α b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_ext p.1) x₀ p.2 i j)
        (Set.Ico α b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ t ∈ Set.Ico α b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivWithinAt (fun s : ℝ => (g_ext s).inner x v w)
        ((-2 : ℝ) * DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I) (g_ext t) x v w)
        (Set.Ici α) t) :
    IsSolutionOn (I := I)
      ({ metric := g_ext } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (Analysis.TimeInterval.RealTimeInterval.closedOpen α b hαb) := by
  have hnormSmooth (t : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I)
        ({ metric := g_ext } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) t) := by
    refine (DifferentialGeometry.Geometry.Connection.MetricTrace.contMDiff_normSq_twoTensor (I := I) (M := M)
      (g_ext t) (metricRicci (I := I) (M := M) (g_ext t))).congr ?_
    intro y
    simp only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicci_apply]
  refine
    { smoothMetric := ?_
      smoothConnection := ?_
      equation := ?_
      scalarCont := ?_
      scalarTime := ?_
      ricciCont := ?_
      rm04Cont := ?_
      ricciNormSpace := ?_
      ricciNormGrad := ?_ }
  · exact DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_of_chartGram (I := I) g_ext hαb hsmooth hcont
  · intro t
    exact leviCivitaConnection_contMDiffCovariantDerivative (I := I) (g_ext (t : ℝ))
  · exact metricVariationEquationOn_of_pde (I := I) g_ext hαb hpde
  · have hinterior : ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_ext q.1) q.2)
        (Set.Ioo α b ×ˢ (Set.univ : Set M)) :=
      DifferentialGeometry.Geometry.Curvature.scalarCont_interior_of_chartGram (I := I) g_ext α b hsmooth
    have hhalf : ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_ext q.1) q.2)
        (Set.Ico α omega ×ˢ (Set.univ : Set M)) := by
      refine hS.scalarCont.congr (fun q hq => ?_)
      change metricScalarAt (I := I) (g_ext q.1) q.2 =
        metricScalarAt (I := I) (S.metric q.1) q.2
      exact congrArg (fun g => metricScalarAt (I := I) g q.2) (hagree q.1 hq.1.2)
    have hglue : ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_ext q.1) q.2)
        (Set.Ico α b ×ˢ (Set.univ : Set M)) := by
      intro p hp
      rcases lt_or_ge p.1 omega with hlt | hge
      · have hU : {q : ℝ × M | q.1 < omega} ∈ nhds p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
        refine (continuousWithinAt_inter hU).mp ((hhalf.mono ?_).continuousWithinAt ⟨hp, hlt⟩)
        rintro ⟨t, x⟩ ⟨ht, htω⟩
        exact ⟨⟨ht.1.1, htω⟩, Set.mem_univ x⟩
      · have hU : {q : ℝ × M | α < q.1} ∈ nhds p :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds (lt_of_lt_of_le hαω hge)
        refine (continuousWithinAt_inter hU).mp ((hinterior.mono ?_).continuousWithinAt
          ⟨hp, lt_of_lt_of_le hαω hge⟩)
        rintro ⟨t, x⟩ ⟨ht, hαt⟩
        exact ⟨⟨hαt, ht.1.2⟩, Set.mem_univ x⟩
    exact hglue.congr (fun q _ => rfl)
  · intro K t htK hKsub x
    have hmain : DifferentiableWithinAt ℝ (fun s : ℝ => metricScalarAt (I := I) (g_ext s) x)
        (Set.Ico α b) t := by
      rcases (hKsub htK).1.eq_or_lt with hα | hα
      · have hgerm : Set.Ico α omega =ᶠ[nhds t] Set.Ico α b := by
          have h1 : Set.Iio omega ∈ nhds t := Iio_mem_nhds (hα ▸ hαω)
          have h2 : Set.Iio b ∈ nhds t := Iio_mem_nhds (hα ▸ hαb)
          filter_upwards [h1, h2] with s hs1 hs2
          simp only [Set.mem_Iio] at hs1 hs2
          exact ⟨fun h => ⟨h.1, hs2⟩, fun h => ⟨h.1, hs1⟩⟩
        refine (differentiableWithinAt_congr_set hgerm).mp ?_
        refine (hS.scalarTime (K := Set.Ico α omega) (t := t) ⟨hα.le, hα ▸ hαω⟩
          subset_rfl x).congr (fun s hs => ?_) ?_
        · change metricScalarAt (I := I) (g_ext s) x =
            metricScalarAt (I := I) (S.metric s) x
          exact congrArg (fun g => metricScalarAt (I := I) g x) (hagree s hs.2)
        · change metricScalarAt (I := I) (g_ext t) x =
            metricScalarAt (I := I) (S.metric t) x
          exact congrArg (fun g => metricScalarAt (I := I) g x) (hagree t (hα ▸ hαω))
      · have hgerm : Set.Ioo α b =ᶠ[nhds t] Set.Ico α b := by
          filter_upwards [Ioi_mem_nhds hα] with s hs1
          simp only [Set.mem_Ioi] at hs1
          exact ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hs1, h.2⟩⟩
        refine (differentiableWithinAt_congr_set hgerm).mp ?_
        exact scalarTime_interior_of_chartGram (I := I) g_ext α b hsmooth t
          ⟨hα, (hKsub htK).2⟩ x
    exact hmain.mono hKsub
  · have hinterior :
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
          (Set.Ioo α b) (fun t x => metricRicciAt (I := I) (g_ext t) x) :=
      DifferentialGeometry.Geometry.Curvature.ricciCont_interior_of_chartGram (I := I) g_ext α b hsmooth
    have hhalf :
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
          (Set.Ico α omega) (fun t x => metricRicciAt (I := I) (g_ext t) x) := by
      refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
        hS.ricciCont (fun t ht x => ?_)
      have h : g_ext t = S.metric t := hagree t ht.2
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, h]
    have hglued :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.of_union_closedOpen
        (I := I) (M := M) (a := α) (c := omega) (b := b) hαω hhalf hinterior
    refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      hglued (fun t _ x => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
  · have hinterior :
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
          (Set.Ioo α b)
          (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g_ext t) x) :=
      DifferentialGeometry.Geometry.Curvature.rm04Cont_interior_of_chartGram (I := I) g_ext α b hsmooth
    have hhalf :
        DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
          (Set.Ico α omega)
          (fun t x => DifferentialGeometry.Geometry.Curvature.metricRm04At (I := I) (g_ext t)
            x) := by
      refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
        hS.rm04Cont (fun t ht x => ?_)
      have h : g_ext t = S.metric t := hagree t ht.2
      simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply, h]
    have hglued :=
      DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.of_union_closedOpen
        (I := I) (M := M) (a := α) (c := omega) (b := b) hαω hhalf hinterior
    refine DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.congr
      hglued (fun t _ x => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply]
  · intro t ht x
    exact (hnormSmooth (t : ℝ)).mdifferentiableAt (by simp) (x := x)
  · intro t ht x
    exact gradientFun_mdiffAt (I := I) (g_ext (t : ℝ)) (hnormSmooth (t : ℝ)) x

end DifferentialGeometry.RicciFlow
