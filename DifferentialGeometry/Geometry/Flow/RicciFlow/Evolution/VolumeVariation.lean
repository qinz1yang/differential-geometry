module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
public import DifferentialGeometry.Geometry.Metric.Volume.ChartTraceFrame
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution

open _root_.Bundle Set Filter
open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Metric.Volume
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem compact_ricciFlow_volumeVariation_on_regular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun s : ℝ => ∫ x, f s x
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric s)))
      (∫ x, (deriv (fun s : ℝ => f s x) t - S.scalar t x * f t x)
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric t))) t := by
  classical
  have hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (S.metric p.1) x₀ p.2 i j)
        (D.regular ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    intro x₀ i j
    have hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞)
        ((trivializationAt E (TangentSpace I) x₀).localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E))
        (trivializationAt E (TangentSpace I) x₀).baseSet :=
      (trivializationAt E (TangentSpace I) x₀).isLocalFrameOn_localFrame_baseSet I ∞
        (Analysis.Multilinear.Coordinates.chartModelBasis E)
    have h := hS.smoothMetric.frameCompSmooth
      ((trivializationAt E (TangentSpace I) x₀).localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E)) hframe i j
    refine h.congr (fun p hp => ?_)
    have hx : p.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hp.2
    have hvec : ∀ m : Fin (Module.finrank ℝ E),
        (trivializationAt E (TangentSpace I) x₀).localFrame (Analysis.Multilinear.Coordinates.chartModelBasis E) m p.2 =
          chartBasisVecFiber (I := I) x₀ m p.2 := by
      intro m
      rw [Trivialization.localFrame_apply_of_mem_baseSet
        (e := trivializationAt E (TangentSpace I) x₀) (b := Analysis.Multilinear.Coordinates.chartModelBasis E) hx]
      simp only [Trivialization.basisAt, Module.Basis.map_apply, chartBasisVecFiber,
        Trivialization.linearEquivAt_symm_apply]
      rw [Trivialization.symmL_apply (e := trivializationAt E (TangentSpace I) x₀) hx]
    simp only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, hvec]
  obtain ⟨g', hg'reg, hg'eq⟩ := exists_metricFamilyRegularAt_eventuallyEq
    (I := I) (M := M) D.regular_isOpen ht hgram
  obtain ⟨ρ, hρsmooth, hρmem, hρeq⟩ := exists_time_retract D.regular_isOpen ht
  let f' : ℝ → M → ℝ := fun s x => f (ρ s) x
  have hρmdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 ρ := by
    rw [contMDiff_iff_contDiff]
    exact hρsmooth.of_le (by simp)
  have hinner : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) 1
      (fun p : ℝ × M => (ρ p.1, p.2)) :=
    (hρmdiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hf'smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => f' p.1 p.2) :=
    hf.comp_contMDiff hinner (fun p => ⟨hρmem p.1, Set.mem_univ p.2⟩)
  have hf'reg : FunctionRegularAt f' := by
    refine
      { hasDerivAt_time := ?_
        continuous_joint := hf'smooth.continuous
        continuous_deriv_joint := ?_ }
    · intro x s
      have hslice : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun r : ℝ => f' r x) :=
        hf'smooth.comp (contMDiff_id.prodMk contMDiff_const)
      have hdiff : DifferentiableAt ℝ (fun r : ℝ => f' r x) s := by
        rw [contMDiff_iff_contDiff] at hslice
        exact hslice.differentiable (by simp) s
      exact hdiff.hasDerivAt
    · rw [continuous_iff_continuousAt]
      intro p
      exact (DifferentialGeometry.timeDeriv_smoothAt (I := I)
        (F := fun q : ℝ × M => f' q.1 q.2) (p0 := p)
        (m := (0 : WithTop ℕ∞)) (n := (1 : WithTop ℕ∞))
        hf'smooth.contMDiffAt (by simp)).continuousAt
  have hvariation := first_variation_of_volume (I := I) (M := M)
    (g_fam := g') (f := f') (t₀ := t) hg'reg hf'reg
  have hvar' : HasDerivAt
      (fun s : ℝ => ∫ x, f' s x ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g' s)))
      (∫ x, (deriv (fun s : ℝ => f' s x) t
          + (1 / 2) * traceTimeDerivMetric (I := I) g' t x * f' t x)
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g' t))) t := by
    simpa only [riemannianMeasureFamily_def] using hvariation
  have hEq : DifferentialGeometry.Geometry.Metric.Family.MetricVariationEquationDerivAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S)
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt) t := by
    intro x X Y
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField_apply, DifferentialGeometry.Geometry.Metric.Family.flowG,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      metricDerivAt (I := I) S hS ⟨t, ht⟩ x X Y
  have hScalar : scalarRealizesRicciTraceInFrame (I := I)
      (S.scalar t) ((DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt) t)
      (volumeTraceInvMetricComponents (I := I) (M := M)
        ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t))
      (volumeTraceFrame (I := I) (M := M)) := by
    intro y
    have hy : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) y
    have hinv : MetricInverseInBasis (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t) y
        (chartBasisFamily (I := I) y hy)
        (fun i j => chartInvGramMatrix (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t)
          y y i j) :=
      chartInvGram_inverse (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t) y hy
    have htrace := metricTracePair0SAt_eq_sum_basis (I := I)
      ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t)
      (chartBasisFamily (I := I) y hy)
      (fun i j => chartInvGramMatrix (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t)
        y y i j)
      hinv (S.ricciAt t y)
    change S.scalar t y =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t) y y)⁻¹) i j *
          (S.ricciAt t y (vec2 (I := I) (chartBasisVecFiber (I := I) y i y)
            (chartBasisVecFiber (I := I) y j y)))
    rw [S.scalar_apply]
    change metricTracePair0SAt (I := I) ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t)
      (S.ricciAt t y) = _
    rw [htrace]
    simp only [chartBasisFamily_apply, chartInvGramMatrix]
  have htrace : ∀ x : M,
      traceTimeDerivMetric (I := I) (S.metric) t x = (-2 : ℝ) * S.scalar t x := by
    intro x
    have h := traceTimeDerivMetricAt_eq_neg_two_scalar (I := I) (M := M)
      (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S) (DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt)
      (S.scalar) (fun X Y => (hEq x X Y).deriv)
      (DifferentialGeometry.Geometry.Curvature.scalar_eq_trace
        (I := I) (M := M) (S.scalar t) ((DifferentialGeometry.Geometry.Metric.SolutionBasic.RicciAtFamily.toTensorField (I := I) S.ricciAt) t)
        (volumeTraceInvMetricComponents (I := I) (M := M)
          ((DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) (M := M) S).metric t))
        (volumeTraceFrame (I := I) (M := M)) hScalar x)
    simpa only [traceTimeDerivMetricAt_eq, metricFamilyForMeasure,
      DifferentialGeometry.Geometry.Metric.Family.flowG, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using h
  have hmass : (fun s : ℝ => ∫ x, f' s x
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g' s)))
      =ᶠ[𝓝 t] (fun s : ℝ => ∫ x, f s x
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric s))) := by
    filter_upwards [hρeq, hg'eq] with s hs hgs
    simp only [f', hs, hgs]
  have hvalue : (∫ x, (deriv (fun s : ℝ => f' s x) t
          + (1 / 2) * traceTimeDerivMetric (I := I) g' t x * f' t x)
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g' t)))
      = ∫ x, (deriv (fun s : ℝ => f s x) t - S.scalar t x * f t x)
        ∂(Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (S.metric t)) := by
    rw [hg'eq.eq_of_nhds]
    apply integral_congr_ae
    filter_upwards with x
    have hder : deriv (fun s : ℝ => f' s x) t = deriv (fun s : ℝ => f s x) t := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hρeq] with s hs
      simp only [f', hs]
    have hft : f' t x = f t x := by
      simp only [f', hρeq.eq_of_nhds]
    have htr : traceTimeDerivMetric (I := I) g' t x =
        traceTimeDerivMetric (I := I) (S.metric) t x :=
      traceTimeDerivMetric_eq_of_eventuallyEq (I := I) hg'eq x
    rw [hder, hft, htr, htrace x]
    ring
  have key : ∀ (F G : ℝ → ℝ) (a b : ℝ), F =ᶠ[𝓝 t] G → HasDerivAt F a t → a = b →
      HasDerivAt G b t :=
    fun F G a b hFG hF hab => (hF.congr_of_eventuallyEq hFG.symm).congr_deriv hab
  exact key _ _ _ _ hmass hvar' hvalue

end DifferentialGeometry.RicciFlow.Evolution

end
