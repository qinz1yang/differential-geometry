module

public import DifferentialGeometry.Analysis.Calculus.FDeriv.ParametricMeasurability
public import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.TimeIntegral
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open Set MeasureTheory
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

private theorem measurable_inner_gradientFun_family_on_chart
    (g : T → SmoothRiemannianMetric I M) (alpha : M) (f h : T → M → ℝ)
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (chartAt H alpha).source)) :
    Measurable (fun z : T × (chartAt H alpha).source =>
      (g z.1).inner z.2 (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (f z.1) z.2)
        (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (h z.1) z.2)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology (chartAt H alpha).source :=
    (chartAt H alpha).secondCountableTopology_source
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hchart : Measurable (fun x : (chartAt H alpha).source => extChartAt I alpha x) := by
    have hc : ContinuousOn (extChartAt I alpha) (chartAt H alpha).source := by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) alpha
    exact hc.domRestrict.measurable
  have hcoord : Measurable (fun z : T × (chartAt H alpha).source =>
      (z.1, (⟨extChartAt I alpha z.2, (extChartAt I alpha).map_source
        (by simpa only [extChartAt_source] using z.2.property)⟩ :
        (extChartAt I alpha).target))) :=
    measurable_fst.prodMk ((hchart.comp measurable_snd).subtype_mk)
  have hpartial (u : T → M → ℝ) (hu : Continuous (Function.uncurry u))
      (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun z : T × (chartAt H alpha).source =>
        fderiv ℝ (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) alpha (u z.1)) (extChartAt I alpha z.2)
          (Multilinear.Coordinates.chartModelBasis E i)) := by
    have hc : ContinuousOn
        (Function.uncurry (fun t => DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) alpha (u t)))
        (univ ×ˢ (extChartAt I alpha).target) := by
      change ContinuousOn (fun z : T × E => u z.1 ((extChartAt I alpha).symm z.2)) _
      exact hu.comp_continuousOn (continuousOn_fst.prodMk
        ((continuousOn_extChartAt_symm alpha).comp continuousOn_snd Set.mapsTo_snd_prod))
    exact (ContinuousLinearMap.measurable_apply (Multilinear.Coordinates.chartModelBasis E i)).comp
      ((DifferentialGeometry.Analysis.Calculus.measurable_fderiv_with_param_on_open
        (isOpen_extChartAt_target (I := I) alpha) hc).comp hcoord)
  have hmatrix : Continuous (fun z : T × (chartAt H alpha).source =>
      chartGramMatrix (g z.1) alpha z.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hgram i j).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩)
  have hinv (i j : Fin (Module.finrank ℝ E)) :
      Measurable (fun z : T × (chartAt H alpha).source =>
        DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (g z.1) alpha z.2 i j) := by
    have hadj : Continuous (fun z : T × (chartAt H alpha).source =>
        (chartGramMatrix (g z.1) alpha z.2).adjugate i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hmatrix.matrix_adjugate)
    have hprod : Measurable (fun z : T × (chartAt H alpha).source =>
        (chartGramMatrix (g z.1) alpha z.2).det⁻¹ *
          (chartGramMatrix (g z.1) alpha z.2).adjugate i j) :=
      hmatrix.matrix_det.measurable.inv.mul hadj.measurable
    convert hprod using 1
    ext z
    rw [DifferentialGeometry.Geometry.Operator.chartInvGramMatrix, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,
      smul_eq_mul]
  have heq : (fun z : T × (chartAt H alpha).source =>
      (g z.1).inner z.2 (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (f z.1) z.2)
        (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (h z.1) z.2)) =
      (fun z : T × (chartAt H alpha).source =>
        ∑ i, ∑ j, DifferentialGeometry.Geometry.Operator.chartInvGramMatrix (g z.1) alpha z.2 i j *
          fderiv ℝ (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) alpha (f z.1)) (extChartAt I alpha z.2)
            (Multilinear.Coordinates.chartModelBasis E j) *
          fderiv ℝ (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) alpha (h z.1)) (extChartAt I alpha z.2)
            (Multilinear.Coordinates.chartModelBasis E i)) := by
    funext z
    rw [inner_gradientFun_eq_chartGradientBilin_of_mem_source
      (g z.1) alpha (f z.1) (h z.1) z.2.property, DifferentialGeometry.Geometry.Operator.chartGradientBilin_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hinv i j).mul (hpartial f hf j)).mul (hpartial h hh i)

theorem measurable_inner_gradientFun_family [LindelofSpace M]
    (g : T → SmoothRiemannianMetric I M) (f h : T → M → ℝ)
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (hgram : ∀ (alpha : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (chartAt H alpha).source)) :
    Measurable (fun z : T × M =>
      (g z.1).inner z.2 (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (f z.1) z.2)
        (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (h z.1) z.2)) := by
  obtain ⟨S, hSc, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun alpha : M => (chartAt H alpha).source)
    (fun alpha => (chartAt H alpha).open_source)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  intro A hA
  have heq : (fun z : T × M =>
      (g z.1).inner z.2 (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (f z.1) z.2)
        (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (h z.1) z.2)) ⁻¹' A =
      ⋃ alpha ∈ S, (Prod.map id ((↑) : (chartAt H alpha).source → M)) ''
        ((fun z : T × (chartAt H alpha).source =>
          (g z.1).inner z.2 (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (f z.1) z.2)
            (DifferentialGeometry.Geometry.Operator.gradientFun (g z.1) (h z.1) z.2)) ⁻¹' A) := by
    ext z
    constructor
    · intro hz
      obtain ⟨alpha, hS, hsource⟩ := mem_iUnion₂.mp (hcover (mem_univ z.2))
      exact mem_iUnion₂.mpr ⟨alpha, hS, ⟨(z.1, ⟨z.2, hsource⟩), hz, rfl⟩⟩
    · intro hz
      obtain ⟨alpha, _, w, hw, rfl⟩ := mem_iUnion₂.mp hz
      exact hw
  rw [heq]
  refine MeasurableSet.biUnion hSc ?_
  intro alpha _
  have hemb : MeasurableEmbedding
      (Prod.map (id : T → T) ((↑) : (chartAt H alpha).source → M)) :=
    (MeasurableEmbedding.id).prodMap
    (MeasurableEmbedding.subtype_coe (chartAt H alpha).open_source.measurableSet)
  exact hemb.measurableSet_image.mpr
    ((measurable_inner_gradientFun_family_on_chart g alpha f h hf hh (hgram alpha)) hA)

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian

end

end

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open Set MeasureTheory
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

attribute [local instance] borel
private local instance : BorelSpace M := ⟨rfl⟩

theorem integrable_integral_mul_inner_gradientFun_family
    (q : SmoothRiemannianMetric I M) (g : T → SmoothRiemannianMetric I M)
    (μ : Measure T) (f h : T → M → ℝ) (w : T × M → ℝ)
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (hgram : ∀ (alpha : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (chartAt H alpha).source))
    (hw : AEStronglyMeasurable w
      (μ.prod (riemannianVolumeMeasure (I := I) (M := M) q)))
    {B : T → ℝ} (hB : Integrable B μ)
    (hbound : ∀ᵐ t ∂μ,
      (∫ x, |w (t, x) * (g t).inner x
        (gradientFun (g t) (f t) x) (gradientFun (g t) (h t) x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ B t) :
    Integrable (fun t => ∫ x, w (t, x) * (g t).inner x
      (gradientFun (g t) (f t) x) (gradientFun (g t) (h t) x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
      |∫ t, ∫ x, w (t, x) * (g t).inner x
        (gradientFun (g t) (f t) x) (gradientFun (g t) (h t) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ| ≤ ∫ t, B t ∂μ := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hrho : Continuous
      (fun z : T × M => riemannianVolumeDensity q (g z.1) z.2) := by
    rw [← continuousOn_univ]
    simpa only [univ_prod_univ, trivializationAt_baseSet_eq_chartAt_source] using
      riemannianVolumeDensity_family_continuousOn q g (J := (univ : Set T))
        (fun alpha i j => by
          simpa only [trivializationAt_baseSet_eq_chartAt_source] using hgram alpha i j)
  have hpair := measurable_inner_gradientFun_family g f h hf hh hgram
  have hflux := hw.mul hpair.aestronglyMeasurable
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using
    integrable_integral_riemannianVolumeMeasure_of_integral_norm_le q g μ
      (hrho.aestronglyMeasurable.smul hflux) hB hbound

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian
