module

public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import DifferentialGeometry.Geometry.Metric.Family.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.TimeSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff Interval _root_.Topology
open DifferentialGeometry.Analysis

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem ricciEdgeChartPDE
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ}
    (hpde : ∀ r ∈ Set.Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g r) x v w) (Set.Ici a) r)
    (α : M) {y : E} (ht : t ∈ Set.Ioo a b)
    (hy : y ∈ interior (extChartAt I α).target)
    (hgood : (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α) :
    derivWithin (fun s => chartGramPi (I := I) (g s) α y) (Set.Ioo a b) t =
      jetRicciFlow (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (jet2 (chartGramPi (I := I) (g t) α) y) := by
  have hStatic : ContDiffOn ℝ ∞ (chartGramPi (I := I) (g t) α)
      (interior (extChartAt I α).target) := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    exact (chartGramOnE_contDiffOn (I := I) (g t) α i j).mono interior_subset
  have hAt : ContDiffAt ℝ ∞ (chartGramPi (I := I) (g t) α) y :=
    hStatic.contDiffAt (isOpen_interior.mem_nhds hy)
  have hG : DifferentiableAt ℝ (chartGramPi (I := I) (g t) α) y :=
    hAt.differentiableAt (by simp)
  have hG1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (chartGramPi (I := I) (g t) α) z := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact (hStatic.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)
  have hG2 : DifferentiableAt ℝ
      (fun z => fderiv ℝ (chartGramPi (I := I) (g t) α) z) y :=
    (hAt.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  apply chartGramEvolution_of_pde g α (isOpen_Ioo.uniqueDiffWithinAt ht) hy hG hG1 hG2
  intro i k
  apply chartGramEntryPDE_of_metricPDE g α hgood
    ((extChartAt I α).right_inv (interior_subset hy)) i k
  exact (hpde t (Set.Ioo_subset_Ico_self ht) ((extChartAt I α).symm y)
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k ((extChartAt I α).symm y))).mono
      (fun r hr => hr.1.le)

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem ricciEdgeIntegral
    (g : ℝ → SmoothRiemannianMetric I M) {a b s t : ℝ}
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ r ∈ Set.Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u : ℝ => (g u).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g r) x v w) (Set.Ici a) r)
    (hs : a < s) (hst : s ≤ t) (ht : t < b)
    (x : M) (v w : TangentSpace I x) :
    (∫ r in s..t, (-2 : ℝ) * ricciTensor (I := I) (g r) x v w) =
      (g t).inner x v w - (g s).inner x v w := by
  have hRicFam := ricciCont_interior_of_chartGram (I := I) g a b hsmooth
  have hRicEval : ContinuousOn
      (fun r : ℝ => metricRicciAt (I := I) (g r) x
        (DifferentialGeometry.Geometry.Curvature.vec2 v w)) (Set.Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hRicFam.eval_continuous (P := {r : ℝ // r ∈ Set.Ioo a b})
      (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
      (fun r => r.2) continuous_const
      (v := fun i _ => DifferentialGeometry.Geometry.Curvature.vec2 v w i)
      (fun _ => continuous_const)
  have hRic : ContinuousOn
      (fun r : ℝ => ricciTensor (I := I) (g r) x v w) (Set.Ioo a b) := by
    refine hRicEval.congr (fun r _ => ?_)
    exact (metricRicciAt_apply_eq_ricciTensor (I := I) (g r) x v w).symm
  have hseg : Set.Icc s t ⊆ Set.Ioo a b := by
    intro r hr
    exact ⟨lt_of_lt_of_le hs hr.1, lt_of_le_of_lt hr.2 ht⟩
  have hint : IntervalIntegrable
      (fun r : ℝ => (-2 : ℝ) * ricciTensor (I := I) (g r) x v w)
      volume s t :=
    ContinuousOn.intervalIntegrable_of_Icc hst ((hRic.const_mul (-2)).mono hseg)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
  intro r hr
  rw [Set.uIcc_of_le hst] at hr
  have har : a < r := lt_of_lt_of_le hs hr.1
  have hrmem : r ∈ Set.Ico a b := ⟨har.le, lt_of_le_of_lt hr.2 ht⟩
  exact (hpde r hrmem x v w).hasDerivAt (Ici_mem_nhds har)

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] in
theorem ricciEdgeImproper
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ}
    (hsmooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hpde : ∀ r ∈ Set.Ico a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u : ℝ => (g u).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I) (g r) x v w) (Set.Ici a) r)
    (ht : t ∈ Set.Ioo a b) (x : M) (v w : TangentSpace I x) :
    Tendsto
      (fun s : ℝ => ∫ r in s..t, (-2 : ℝ) * ricciTensor (I := I) (g r) x v w)
      (𝓝[>] a) (𝓝 ((g t).inner x v w - (g a).inner x v w)) := by
  let f : ℝ → ℝ := fun r => (g r).inner x v w
  have hf : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    ((hpde a ⟨le_rfl, ht.1.trans ht.2⟩ x v w).continuousWithinAt.tendsto).mono_left
      (nhdsWithin_mono a Set.Ioi_subset_Ici_self)
  have hdiff : Tendsto (fun s : ℝ => f t - f s) (𝓝[>] a) (𝓝 (f t - f a)) :=
    tendsto_const_nhds.sub hf
  have heq :
      (fun s : ℝ => ∫ r in s..t, (-2 : ℝ) * ricciTensor (I := I) (g r) x v w)
        =ᶠ[𝓝[>] a] fun s => f t - f s := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with s hsa hst
    exact ricciEdgeIntegral (I := I) g hsmooth hpde hsa hst.le ht.2 x v w
  exact Filter.Tendsto.congr' heq.symm hdiff

end DifferentialGeometry.RicciFlow
