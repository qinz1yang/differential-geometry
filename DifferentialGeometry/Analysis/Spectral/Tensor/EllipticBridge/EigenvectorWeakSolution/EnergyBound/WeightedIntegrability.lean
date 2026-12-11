module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightLimit
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.CoefficientLimits
public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated.EffectiveSource
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.Image
import all Mathlib.MeasureTheory.Measure.CompleteLattice
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Sequences

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma ae_eq_zero_off_of_tendsto_Lp
    {μ : Measure EuclN} {K : Set EuclN} {F : ℕ → Lp ℝ 2 μ} {glim : Lp ℝ 2 μ}
    (hF : ∀ n, ∀ᵐ y ∂μ, y ∉ K → (F n : EuclN → ℝ) y = 0)
    (h_tendsto : Filter.Tendsto F atTop (𝓝 glim)) :
    ∀ᵐ y ∂μ, y ∉ K → (glim : EuclN → ℝ) y = 0 := by
  classical
  have h_inMeasure : TendstoInMeasure μ (fun n => (F n : EuclN → ℝ)) atTop
      (glim : EuclN → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp (p := 2) h_tendsto
  obtain ⟨ns, _hns_mono, h_ae⟩ := h_inMeasure.exists_seq_tendsto_ae
  have hF_sub : ∀ᵐ y ∂μ, ∀ i : ℕ, y ∉ K → (F (ns i) : EuclN → ℝ) y = 0 :=
    ae_all_iff.mpr (fun i => hF (ns i))
  filter_upwards [h_ae, hF_sub] with y h_lim h_zero hy
  have h_const : Filter.Tendsto (fun i => (F (ns i) : EuclN → ℝ) y) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr (fun i => (h_zero i hy).symm) tendsto_const_nhds
  exact tendsto_nhds_unique h_lim h_const

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (g : SmoothRiemannianMetric I M) (α : M) {w : EuclN → ℝ}
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hwK : ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ K → w y = 0)
    (hw : MemLp w 2 ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α))) :
    MemLp w 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have h_abs : (chartPulledWeightedMeasure (I := I) g α).restrict Ω ≪
      (volume : Measure EuclN).restrict Ω := by
    unfold chartPulledWeightedMeasure
    exact (withDensity_absolutelyContinuous (volume : Measure EuclN) _).restrict Ω
  have hwK' : ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict Ω),
      y ∉ K → w y = 0 :=
    h_abs.ae_le hwK
  obtain ⟨c, hc_pos, h_le⟩ :=
    Elliptic.Regularity.DiffChart.Differentiated.chartPulledWeightedMeasure_restrict_le_smul_volume_on_compact (I := I) (M := M)
      (g := g) α hK_compact hK_meas hK_in
  have h_le_Ω : ((chartPulledWeightedMeasure (I := I) g α).restrict Ω).restrict K ≤
      ENNReal.ofReal c • ((volume : Measure EuclN).restrict Ω).restrict K := by
    simpa only [Measure.restrict_restrict hK_meas,
      Set.inter_eq_self_of_subset_left hK_in] using h_le
  have hbound := MeasureTheory.eLpNorm_le_eLpNorm_of_restrict_le_smul_of_ae_eq_zero_off
    (μ := (chartPulledWeightedMeasure (I := I) g α).restrict Ω)
    (ν := (volume : Measure EuclN).restrict Ω) (K := K) hK_meas (le_of_lt hc_pos)
    h_le_Ω (f := w) hwK'
  rw [memLp_iff]
  exact lt_of_le_of_lt hbound
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.eLpNorm_lt_top)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponent_ae_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartPouKernel (I := I) (M := M) α →
        (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 := by
  classical
  have h_dense : DenseRange
      (fun S : Integration.L2.SmoothSections.SmoothCcTensor g r s => (S : TensorL2 r s g)) := by
    have h := UniformSpace.Completion.denseRange_coe
      (α := Integration.L2.SmoothSections.SmoothCcTensor g r s)
    exact h
  have h_mem : u ∈ closure (Set.range
      (fun S : Integration.L2.SmoothSections.SmoothCcTensor g r s => (S : TensorL2 r s g))) := h_dense u
  obtain ⟨x, hx_range, hx_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp h_mem
  choose S hS using hx_range
  have h_comp_tendsto : Filter.Tendsto
      (fun n => Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        ((S n : TensorL2 r s g)) α P₀)
      atTop
      (𝓝 (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀)) := by
    have h_clm := ((Integration.L2.Tensor.continuous_tensorL2ChartComponent (I := I) (M := M)
      g r s α P₀).tendsto u).comp hx_tendsto
    refine Filter.Tendsto.congr (fun n => ?_) h_clm
    simp only [Function.comp_apply, hS n]
  have h_term : ∀ n : ℕ,
      ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ chartPouKernel (I := I) (M := M) α →
          (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            ((S n : TensorL2 r s g)) α P₀ : EuclN → ℝ) y = 0 := by
    intro n
    have h_ae := Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_coeFn
      (I := I) (M := M) g r s (S n) α P₀
    filter_upwards [h_ae] with y hy hyK
    rw [hy]
    exact tensorChartComponent_eq_zero_off_chartPouKernel
      (I := I) (M := M) g r s (S n) α P₀.1 P₀.2 hyK
  exact ae_eq_zero_off_of_tendsto_Lp h_term h_comp_tendsto

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponent_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (fun y => (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
        EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (fun y => (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M)
      g r s u α P₀ : EuclN → ℝ) y) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    Lp.memLp (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀)
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_measurableSet (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (tensorL2ChartComponent_ae_zero_off_chartPouKernel
      (I := I) (M := M) g r s u α P₀)
    h_plain

def cutoffChartKernelEuclid (α : M) : Set EuclN :=
  toEuclidean '' (cutoffChartKernel (I := I) (M := M) α)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffChartKernelEuclid_isCompact (α : M) :
    IsCompact (cutoffChartKernelEuclid (I := I) (M := M) α) :=
  (cutoffChartKernel_isCompact (I := I) (M := M) α).image
    (toEuclidean (E := E)).continuous

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffChartKernelEuclid_measurableSet (α : M) :
    MeasurableSet (cutoffChartKernelEuclid (I := I) (M := M) α) :=
  (cutoffChartKernelEuclid_isCompact (I := I) (M := M) α).isClosed.measurableSet

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffChartKernelEuclid_subset_chartTargetEuclid (α : M) :
    cutoffChartKernelEuclid (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  classical
  unfold cutoffChartKernelEuclid chartTargetEuclid
  exact Set.image_mono (cutoffChartKernel_subset_target (I := I) (M := M) α)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffComponentEuclid_eq_zero_off_cutoffChartKernelEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ cutoffChartKernelEuclid (I := I) (M := M) α) :
    cutoffComponentEuclid (I := I) (M := M) g r s S α Idx Jdx y = 0 := by
  classical
  by_cases htar : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [cutoffComponentEuclid_apply_of_mem (I := I) (M := M) g r s S α Idx Jdx
      htar]
    set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
    have hb_notin : b ∉ tsupport (cutoffComponentScalar (I := I) (M := M)
        g r s S α Idx Jdx) := by
      intro hb_support
      apply hy
      refine ⟨extChartAt I α b, ?_, ?_⟩
      · exact cutoffComponentScalar_chartImage_subset_kernel
          (I := I) (M := M) g r s S α Idx Jdx ⟨b, hb_support, rfl⟩
      · have hmem : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
          DifferentialGeometry.Analysis.Elliptic.toEuclidean_symm_mem_target
            (I := I) (M := M) htar
        rw [hb_def, (extChartAt I α).right_inv hmem, toEuclidean.apply_symm_apply]
    exact image_eq_zero_of_notMem_tsupport hb_notin
  · exact cutoffComponentEuclid_apply_of_notMem (I := I) (M := M) g r s S α
      Idx Jdx htar

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 := by
  classical
  have h_dense : DenseRange
      (fun S : Integration.L2.SmoothSections.SmoothCcTensor g r s => (S : TensorL2 r s g)) :=
    UniformSpace.Completion.denseRange_coe (α := Integration.L2.SmoothSections.SmoothCcTensor g r s)
  obtain ⟨x, hx_range, hx_tendsto⟩ :=
    mem_closure_iff_seq_limit.mp (h_dense u)
  choose S hS using hx_range
  have h_comp_tendsto : Filter.Tendsto
      (fun n => tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        ((S n : TensorL2 r s g)) α P₀)
      atTop
      (𝓝 (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)) := by
    have h_clm :=
      ((tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α
        P₀).continuous.tendsto u).comp hx_tendsto
    refine Filter.Tendsto.congr (fun n => ?_) h_clm
    simp only [Function.comp_apply, hS n, tensorL2ChartComponentCutoffCLM_apply]
  have h_term : ∀ n : ℕ,
      ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
          (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            ((S n : TensorL2 r s g)) α P₀ : EuclN → ℝ) y = 0 := by
    intro n
    have h_ae := tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn
      (I := I) (M := M) g r s (S n) α P₀
    filter_upwards [h_ae] with y hy hyK
    rw [hy]
    exact cutoffComponentEuclid_eq_zero_off_cutoffChartKernelEuclid
      (I := I) (M := M) g r s (S n) α P₀.1 P₀.2 hyK
  exact ae_eq_zero_off_of_tendsto_Lp h_term h_comp_tendsto

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorL2ChartComponentCutoff_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (fun y => (tensorL2ChartComponentCutoff (I := I) (M := M)
        g r s u α P₀ : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (fun y => (tensorL2ChartComponentCutoff (I := I) (M := M)
      g r s u α P₀ : EuclN → ℝ) y) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    Lp.memLp (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (cutoffChartKernelEuclid_isCompact (I := I) (M := M) α)
    (cutoffChartKernelEuclid_measurableSet (I := I) (M := M) α)
    (cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) (M := M) α)
    (tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
      (I := I) (M := M) g r s u α P₀)
    h_plain

omit [CompleteSpace E] in
theorem crossLeftLimitComponent_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1)) :
    MemLp (fun y => (EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
        g r s i α P : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [EigenvectorWeakSolution.Cross.crossLeftLimitComponent]
  exact tensorL2ChartComponentCutoff_memLp_weighted (I := I) (M := M)
    g r (s + 1)
    (Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
      (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
    α P

omit [CompleteSpace E] in
theorem crossRightLimitComponent_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (fun y => (EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
        g r s i α P : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [EigenvectorWeakSolution.Cross.crossRightLimitComponent]
  exact tensorL2ChartComponentCutoff_memLp_weighted (I := I) (M := M) g r s
    (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
      (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
    α P

omit [CompleteSpace E] in
lemma covPrincipalRotationCoeffLimit_eq_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) α) :
    LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
        g r s i α P₀ y = 0 := by
  classical
  rw [LowerOrder.covPrincipalRotationCoeffLimit]
  refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
    Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => ?_))))
  rw [Set.indicator_of_notMem hy, zero_mul]

omit [CompleteSpace E] in
lemma covLowerOrderRotationValueCoeffLimit_eq_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) α) :
    LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
        g r s i α P₀ y = 0 := by
  classical
  rw [LowerOrder.covLowerOrderRotationValueCoeffLimit,
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ => by
        rw [Set.indicator_of_notMem hy, zero_mul])))),
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun l _ =>
        Finset.sum_eq_zero (fun p _ => by
          rw [Set.indicator_of_notMem hy, zero_mul]))))),
    add_zero]

omit [CompleteSpace E] in
lemma weightedGradCoeffDivLimit_eq_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) α) :
    LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ l y = 0 := by
  classical
  rw [LowerOrder.weightedGradCoeffDivLimit,
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun p _ => by
        rw [Set.indicator_of_notMem hy, zero_mul])))),
    Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun Q _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun p _ => by
        rw [Set.indicator_of_notMem hy, zero_mul])))),
    add_zero]

omit [CompleteSpace E] in
theorem covPrincipalRotationCoeffLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
        g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
      g r s i α P₀) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    LowerOrder.covPrincipalRotationCoeffLimit_memLp (I := I) (M := M)
      g r s i α P₀
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_measurableSet (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      covPrincipalRotationCoeffLimit_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ hy))
    h_plain

omit [CompleteSpace E] in
theorem covLowerOrderRotationValueCoeffLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
        g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (LowerOrder.covLowerOrderRotationValueCoeffLimit
      (I := I) (M := M) g r s i α P₀) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    LowerOrder.covLowerOrderRotationValueCoeffLimit_memLp (I := I) (M := M)
      g r s i α P₀
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_measurableSet (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      covLowerOrderRotationValueCoeffLimit_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ hy))
    h_plain

omit [CompleteSpace E] in
theorem weightedGradCoeffDivLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) :
    MemLp (LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ l) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
      g r s i α P₀ l) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    LowerOrder.weightedGradCoeffDivLimit_memLp (I := I) (M := M)
      g r s i α P₀ l
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_measurableSet (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      weightedGradCoeffDivLimit_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ l hy))
    h_plain

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem memLp_weighted_contDiffOn_mul
    (g : SmoothRiemannianMetric I M) (α : M)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    {K : Set EuclN} (hK_compact : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {w : EuclN → ℝ}
    (hw : MemLp w 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)))
    (hw_zero : ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ K → w y = 0) :
    MemLp (fun y => c y * w y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set μw : Measure EuclN :=
    (chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α) with hμw_def
  have hcontOn_K : ContinuousOn c K := hc.continuousOn.mono hK_in
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖c y‖ ≤ C := by
    by_cases hK_empty : K = ∅
    · exact ⟨0, le_refl _, fun y hy => absurd (hK_empty ▸ hy) (Set.notMem_empty y)⟩
    · obtain ⟨C₀, hC₀⟩ := hK_compact.bddAbove_image
        (hcontOn_K.norm)
      exact ⟨max C₀ 0, le_max_right _ _,
        fun y hy => (hC₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C, hC_nn, hC_bd⟩ := hbdd
  have hci_bd : ∀ y : EuclN, ‖K.indicator c y‖ ≤ C := by
    intro y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]; exact hC_bd y hy
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact hC_nn
  have hc_meas : AEStronglyMeasurable (K.indicator c) μw := by
    have hmeas_restr : AEStronglyMeasurable c (μw.restrict K) := by
      rw [hμw_def, Measure.restrict_restrict hK_meas,
        Set.inter_eq_self_of_subset_left hK_in]
      exact hcontOn_K.aestronglyMeasurable hK_meas
    exact (aestronglyMeasurable_indicator_iff hK_meas).mpr hmeas_restr
  have h_prod_eq : (fun y => c y * w y) =ᵐ[μw]
      (fun y => K.indicator c y * w y) := by
    filter_upwards [hw_zero] with y hy
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
    · rw [Set.indicator_of_notMem hyK, hy hyK, mul_zero, mul_zero]
  have h_bdd_mul : MemLp (fun y => K.indicator c y * w y) 2 μw := by
    have hpt : ∀ y : EuclN, ‖K.indicator c y * w y‖ ≤ ‖(C : ℝ) • w y‖ := by
      intro y
      have hlhs : ‖K.indicator c y * w y‖ = ‖K.indicator c y‖ * ‖w y‖ :=
        norm_mul _ _
      have hrhs : ‖(C : ℝ) • w y‖ = C * ‖w y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC_nn]
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (hci_bd y) (norm_nonneg _)
    exact lt_of_le_of_lt
      (eLpNorm_mono (μ := μw) (hc_meas.mul hw.aestronglyMeasurable) hpt)
      (hw.const_smul (C : ℝ))
  exact MemLp.ae_eq h_prod_eq.symm h_bdd_mul

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartPulledWeightedMeasure_restrict_absolutelyContinuous
    (g : SmoothRiemannianMetric I M) (α : M) :
    (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α) ≪
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) := by
  unfold chartPulledWeightedMeasure
  exact (withDensity_absolutelyContinuous (volume : Measure EuclN) _).restrict _

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ cutoffChartKernelEuclid (I := I) (M := M) α →
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
          EuclN → ℝ) y = 0 :=
  (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
    g α).ae_le
    (tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
      (I := I) (M := M) g r s u α P₀)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma componentLpLimit_ae_zero_off_chartPouKernel_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
      y ∉ chartPouKernel (I := I) (M := M) α →
        ((LowerOrder.componentLpLimit (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
  classical
  set uVec :=
    Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i
    with huVec_def
  have h_smul_w : (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => i.fst.val •
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s uVec α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) :=
    (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le
      (by rw [LowerOrder.componentLpLimit]; exact Lp.coeFn_smul i.fst.val _)
  have h_comp_zero :=
    (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le
      (tensorL2ChartComponent_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s uVec α P)
  filter_upwards [h_smul_w, h_comp_zero] with y hy hy_zero hyK
  rw [hy, smul_eq_mul, hy_zero hyK, mul_zero]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma componentLpLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set uVec :=
    Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i
    with huVec_def
  have h_comp : MemLp (fun y => (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M)
      g r s uVec α P : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    tensorL2ChartComponent_memLp_weighted (I := I) (M := M) g r s uVec α P
  have h_smul : (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => i.fst.val •
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s uVec α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) :=
    (chartPulledWeightedMeasure_restrict_absolutelyContinuous (I := I) (M := M)
      g α).ae_le
      (by rw [LowerOrder.componentLpLimit]; exact Lp.coeFn_smul i.fst.val _)
  exact (h_comp.const_smul i.fst.val).ae_eq h_smul.symm




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound

end
