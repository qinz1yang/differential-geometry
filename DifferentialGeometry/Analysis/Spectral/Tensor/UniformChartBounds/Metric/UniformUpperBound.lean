import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.LowerAllUpperIndices
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity

open DifferentialGeometry.TensorMetric
  (modelInnerAt)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [InnerProductSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
private lemma achart_eq_of_chartAt_eq {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀) :
    achart H b = achart H b₀ := by
  apply Subtype.ext
  exact h_chart

omit [Module.Finite ℝ E] [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartJinv_eq_id_of_chartAt_eq
    {b b₀ : M} (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) :
    chartTrivializationLinearMapSymm (I := I) (M := M) b₀ b = (1 : E →L[ℝ] E) := by
  unfold chartTrivializationLinearMapSymm
  rw [TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := I)
    (b₀ := b₀) (b := b) hb]
  rw [achart_eq_of_chartAt_eq (H := H) (M := M) h_chart]
  ext v
  apply (tangentBundleCore I M).coordChange_self (achart H b₀) b
  rw [tangentBundleCore_baseSet, coe_achart]
  exact hb

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma g_inner_eq_chartGramBilin_of_chartAt_eq
    (g : SmoothRiemannianMetric I M) {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) (v : E) :
    modelInnerAt (I := I) (M := M) g b v v =
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g b₀ b v v]
  rw [chartJinv_eq_id_of_chartAt_eq (I := I) (M := M) h_chart hb]
  rfl

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_continuousOn_chartSource
    (g : SmoothRiemannianMetric I M) (b₀ : M) :
    ContinuousOn (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b)
      (chartAt H b₀).source := by
  classical
  let hAdd : AddGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let hTop : IsTopologicalAddGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : ContinuousAdd (E →L[ℝ] E →L[ℝ] ℝ) :=
    @IsTopologicalAddGroup.toContinuousAdd _ _ hAdd hTop
  have h_eq : ∀ b : M,
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b =
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g b₀ b j k •
              (DifferentialGeometry.Tensor.Coordinates.chartCoordCLM E j).smulRight (DifferentialGeometry.Tensor.Coordinates.chartCoordCLM E k) := by
    intro b; rfl
  refine ContinuousOn.congr ?_ (fun b _ => (h_eq b).symm)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  have h_entry : ContinuousOn (fun b : M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g b₀ b j k)
      (chartAt H b₀).source := by
    have hsmooth := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g b₀ j k
    have h_set_eq : ((trivializationAt E (TangentSpace I) b₀).baseSet
        : Set M) = (chartAt H b₀).source :=
      trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M) b₀
    rw [h_set_eq] at hsmooth
    exact hsmooth.continuousOn
  exact h_entry.smul continuousOn_const

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_norm_continuousOn
    (g : SmoothRiemannianMetric I M) (b₀ : M) :
    ContinuousOn (fun b : M => ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖)
      (chartAt H b₀).source := by
  let hNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let hSemiComm : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    @NormedAddCommGroup.toSeminormedAddCommGroup _ hNorm
  let _ : SeminormedAddGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    @SeminormedAddCommGroup.toSeminormedAddGroup _ hSemiComm
  exact continuous_norm.comp_continuousOn
    (chartGramBilin_continuousOn_chartSource (I := I) (M := M) g b₀)

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma g_inner_le_chartGramBilin_norm_sq
    (g : SmoothRiemannianMetric I M) {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) (v : E) :
    modelInnerAt (I := I) (M := M) g b v v ≤
      ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ ^ 2 := by
  have h_eq : modelInnerAt (I := I) (M := M) g b v v =
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v :=
    g_inner_eq_chartGramBilin_of_chartAt_eq (I := I) (M := M) g h_chart hb v
  rw [h_eq]
  have h_abs_le :
      |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v| ≤
        ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ * ‖v‖ := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b).le_opNorm₂ v v
    simpa [Real.norm_eq_abs] using h
  calc DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v
      ≤ |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b v v| := le_abs_self _
    _ ≤ ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ * ‖v‖ := h_abs_le
    _ = ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ * ‖v‖ ^ 2 := by ring

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma exists_norm_bound_on_compact_subset_of_chartSource
    (g : SmoothRiemannianMetric I M) (b₀ : M)
    {K : Set M} (hK : IsCompact K) (hKsub : K ⊆ (chartAt H b₀).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ K,
      ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ ≤ C := by
  by_cases h_empty : K = ∅
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    rw [h_empty] at hb
    exact absurd hb (Set.notMem_empty _)
  have h_cont : ContinuousOn
      (fun b : M => ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖) K :=
    (chartGramBilin_norm_continuousOn (I := I) (M := M) g b₀).mono hKsub
  have h_bdd : BddAbove
      ((fun b : M => ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖) '' K) :=
    hK.bddAbove_image h_cont
  rcases h_bdd with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro b hb
  have h1 : ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g b₀ b‖ ≤ C :=
    hC ⟨b, hb, rfl⟩
  exact h1.trans (le_max_left _ _)

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_self_nonneg
    (g : SmoothRiemannianMetric I M) (α b : M) (v : E) :
    0 ≤ DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g α b v v]
  exact metric_inner_self_nonneg (I := I) (M := M) g b
    (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)

omit [InnerProductSpace ℝ E] [T2Space M] in
private lemma chartGramBilin_self_le_norm_sq
    (g : SmoothRiemannianMetric I M) (α b : M) (v : E) :
    DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v ≤
      ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ ^ 2 := by
  have h_abs_le :
      |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v| ≤
        ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ * ‖v‖ := by
    have h := (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b).le_opNorm₂ v v
    simpa [Real.norm_eq_abs] using h
  calc DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v
      ≤ |DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v| := le_abs_self _
    _ ≤ ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ * ‖v‖ := h_abs_le
    _ = ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ * ‖v‖ ^ 2 := by ring

omit [InnerProductSpace ℝ E] [T2Space M] in
theorem g_inner_sqrt_uniform_upper_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_base : Set M} (hK_base : IsCompact K_base)
    (hK_sub : K_base ⊆ (chartAt H α).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ K_base, ∀ v : E,
      Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v) ≤ K * ‖v‖ := by
  classical
  obtain ⟨C, hC_nn, h_norm_bound⟩ :=
    exists_norm_bound_on_compact_subset_of_chartSource
      (I := I) (M := M) g α hK_base hK_sub
  refine ⟨Real.sqrt C + 1, ?_, ?_⟩
  · have h_sqrt_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    linarith
  intro b hb v
  have h_norm_le : ‖DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b‖ ≤ C :=
    h_norm_bound b hb
  have h_norm_sq_nn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have h_sq_bound :
      DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v ≤ C * ‖v‖ ^ 2 := by
    refine (chartGramBilin_self_le_norm_sq (I := I) (M := M) g α b v).trans ?_
    exact mul_le_mul_of_nonneg_right h_norm_le h_norm_sq_nn
  have h_norm_nn : 0 ≤ ‖v‖ := norm_nonneg _
  have h_sqrt_le :
      Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := I) (M := M) g α b v v) ≤
        Real.sqrt (C * ‖v‖ ^ 2) :=
    Real.sqrt_le_sqrt h_sq_bound
  have h_sqrt_prod : Real.sqrt (C * ‖v‖ ^ 2) = Real.sqrt C * ‖v‖ := by
    rw [Real.sqrt_mul hC_nn, Real.sqrt_sq h_norm_nn]
  rw [h_sqrt_prod] at h_sqrt_le
  have h_step : Real.sqrt C * ‖v‖ ≤ (Real.sqrt C + 1) * ‖v‖ := by
    have h_sqrt_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    nlinarith [h_norm_nn]
  linarith

omit [InnerProductSpace ℝ E] [T2Space M] in
theorem g_inner_chartJinv_sqrt_uniform_upper_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K_base : Set M} (hK_base : IsCompact K_base)
    (hK_sub : K_base ⊆ (chartAt H α).source) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ∈ K_base, ∀ v : E,
      Real.sqrt (modelInnerAt (I := I) (M := M) g b
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)
          (chartTrivializationLinearMapSymm (I := I) (M := M) α b v)) ≤ K * ‖v‖ := by
  obtain ⟨K, hK_pos, h⟩ :=
    g_inner_sqrt_uniform_upper_bound_on_compact
      (I := I) (M := M) g α hK_base hK_sub
  refine ⟨K, hK_pos, ?_⟩
  intro b hb v
  rw [← DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g α b v v]
  exact h b hb v

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
