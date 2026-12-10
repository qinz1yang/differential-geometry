module

public import DifferentialGeometry.Geometry.Metric.Coordinates.LowerAllUpperIndices
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (tensorInnerPointwise_0s_nonneg)

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner




open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma chartTensorInnerPointwise_0s_symm
    (g : SmoothRiemannianMetric I M) (α b : M) (n : ℕ)
    (S T : Tensor0SModel n ℝ E) :
    chartTensorInnerPointwise0s (I := I) (M := M) n g α b S T =
      chartTensorInnerPointwise0s (I := I) (M := M) n g α b T S := by
  induction n with
  | zero =>
      change S _ * T _ = T _ * S _
      ring
  | succ n ih =>
      rw [chartTensorInnerPointwise_0s_succ, chartTensorInnerPointwise_0s_succ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      have hG :
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ j i =
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b)⁻¹ i j := by
        have hherm := (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_isHermitian (I := I) g α b).inv
        have := hherm.apply i j
        simpa [star_trivial] using this
      rw [ih, hG]

private lemma chartTensorInnerPointwise_0s_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) (n : ℕ)
    (T : Tensor0SModel n ℝ E) :
    0 ≤ chartTensorInnerPointwise0s (I := I) (M := M) n g α b T T := by
  set Tback : Tensor0SModel n ℝ E :=
    T.compContinuousLinearMap (fun _ : Fin n =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMap (I := I) (M := M) α b) with hTback_def
  have hbridge :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensorInnerPointwise_0s_bridge_identity (I := I) (M := M) g α n hb Tback Tback
  have hcomp_id :
      Tback.compContinuousLinearMap
          (fun _ : Fin n => DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge.chartTrivializationLinearMapSymm (I := I) (M := M) α b)
        = T := by
    refine ContinuousMultilinearMap.ext ?_
    intro v
    rw [hTback_def]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.chartJ_chartJinv (I := I) (M := M) α hb (v k)
  rw [hcomp_id] at hbridge
  rw [← hbridge]
  exact tensorInnerPointwise_0s_nonneg (I := I) (M := M) g b n Tback

def chartTensorInnerPointwiseRsModel
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T₀ T₁ : TensorRSModel r s ℝ E) : ℝ :=
  chartTensorInnerPointwise0s (I := I) (M := M) (r + s) g α b
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T₀)
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T₁)

lemma chartTensorInnerPointwise_rs_model_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T₀ T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ =
      chartTensorInnerPointwise0s (I := I) (M := M) (r + s) g α b
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T₀)
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T₁) :=
  rfl

lemma chartTensorInnerPointwise_rs_model_add_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T₀ T₀' T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (T₀ + T₀') T₁ =
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ +
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀' T₁ := by
  rw [chartTensorInnerPointwise_rs_model_def,
      chartTensorInnerPointwise_rs_model_def,
      chartTensorInnerPointwise_rs_model_def]
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndices_model_add]
  rw [chartTensorInnerPointwise_0s_add_left]

lemma chartTensorInnerPointwise_rs_model_smul_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (c : ℝ) (T₀ T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (c • T₀) T₁ =
      c * chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ := by
  rw [chartTensorInnerPointwise_rs_model_def,
      chartTensorInnerPointwise_rs_model_def]
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndices_model_smul]
  rw [chartTensorInnerPointwise_0s_smul_left]

lemma chartTensorInnerPointwise_rs_model_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T₀ T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ =
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₁ T₀ := by
  rw [chartTensorInnerPointwise_rs_model_def,
      chartTensorInnerPointwise_rs_model_def]
  exact chartTensorInnerPointwise_0s_symm (I := I) (M := M) g α b (r + s) _ _

lemma chartTensorInnerPointwise_rs_model_add_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T₀ T₁ T₁' : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        T₀ (T₁ + T₁') =
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ +
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁' := by
  rw [chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α b
        T₀ (T₁ + T₁')]
  rw [chartTensorInnerPointwise_rs_model_add_left]
  rw [chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α b T₁ T₀,
      chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α b T₁' T₀]

lemma chartTensorInnerPointwise_rs_model_smul_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (c : ℝ) (T₀ T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        T₀ (c • T₁) =
      c * chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ := by
  rw [chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α b
        T₀ (c • T₁)]
  rw [chartTensorInnerPointwise_rs_model_smul_left]
  rw [chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α b T₁ T₀]

lemma chartTensorInnerPointwise_rs_model_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (T : TensorRSModel r s ℝ E) :
    0 ≤ chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T := by
  rw [chartTensorInnerPointwise_rs_model_def]
  exact chartTensorInnerPointwise_0s_nonneg (I := I) (M := M) g α hb (r + s) _

section Smoothness

private lemma chartSeparableFormAt_basis_scalar_contMDiffOn
    (g : SmoothRiemannianMetric I M) {r : ℕ} (α : M)
    (φ_first ψ : Fin r → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r
            (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k))
            (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have heq :
      (fun b : M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r
            (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k))
            (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
        = fun b : M =>
            ∏ k : Fin r,
              DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin (I := I) (M := M) g α b
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k))
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)) := by
    funext b
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt_apply (I := I) (M := M) g α b r _ _
  rw [heq]
  refine contMDiffOn_finsetProd (fun k _ => ?_)
  have hentry :
      (fun b : M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear.chartGramBilin (I := I) (M := M) g α b
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k))
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
        = fun b : M =>
            ∑ j : Fin (Module.finrank ℝ E),
              ∑ kk : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b j kk *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ_first k)) j *
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFun
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)) kk := by
    funext b
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_apply]
  rw [hentry]
  refine contMDiffOn_finsetSum (fun j _ => ?_)
  refine contMDiffOn_finsetSum (fun kk _ => ?_)
  refine ContMDiffOn.mul ?_ contMDiffOn_const
  refine ContMDiffOn.mul ?_ contMDiffOn_const
  exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α j kk

private lemma chartLowerAllUpperIndices_model_basis_eval_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : TensorRSModel r s ℝ E)
    (φ : Fin (r + s) → Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T)
            (fun k : Fin (r + s) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  set v_last : Fin s → E :=
    fun j => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ (Fin.natAdd r j)) with hv_last
  set v_first : Fin r → E :=
    fun k => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ (Fin.castAdd s k)) with hv_first
  have hrewrite :
      (fun b : M =>
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T)
            (fun k : Fin (r + s) => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (φ k)))
        = fun b : M =>
            T (DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r v_first) v_last := by
    funext b
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndices_model_apply]
  rw [hrewrite]
  let evalLast : Tensor0SModel s ℝ E →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => E) ℝ v_last
  let composed : Tensor0SModel r ℝ E →L[ℝ] ℝ := evalLast.comp T
  have hcomposed_apply : ∀ Φ : Tensor0SModel r ℝ E,
      composed Φ = T Φ v_last := fun _ => rfl
  have hSep : ContMDiffOn I 𝓘(ℝ, Tensor0SModel r ℝ E) ∞
      (fun b : M => DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r v_first)
      (trivializationAt E (TangentSpace I) α).baseSet := by
    refine
      DifferentialGeometry.Geometry.Metric.Coordinates.contMDiffOn_into_tensor0SModel_of_eval_basisTuple (I := I) (M := M) _ ?_
    intro ψ
    have h_unfold :
        (fun b : M =>
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r v_first)
              (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)))
          = fun b : M =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r
                (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
                  (φ (Fin.castAdd s k)))
                (fun k : Fin r => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (ψ k)) := by
      funext b
      rfl
    rw [h_unfold]
    exact chartSeparableFormAt_basis_scalar_contMDiffOn
      (I := I) (M := M) g (r := r) α _ _
  have hcomp : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => composed
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r v_first))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    composed.contMDiff.comp_contMDiffOn hSep
  refine hcomp.congr ?_
  intro b _
  exact hcomposed_apply _

theorem chartTensorInnerPointwise_rs_model_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ T₁ : TensorRSModel r s ℝ E) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T₀ T₁)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hunfold :
      (fun b : M =>
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α b T₀ T₁)
        = fun b : M =>
            chartTensorInnerPointwise0s (I := I) (M := M) (r + s) g α b
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M)
                r s g α b T₀)
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M)
                r s g α b T₁) := by
    funext b
    rw [chartTensorInnerPointwise_rs_model_def]
  rw [hunfold]
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Bundle.chartTensorInnerPointwise_0s_contMDiffOn_smooth_args
    (I := I) (M := M) g α (r + s)
    (fun b : M => DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel
      (I := I) (M := M) r s g α b T₀)
    (fun b : M => DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel
      (I := I) (M := M) r s g α b T₁)
    (fun φ =>
      chartLowerAllUpperIndices_model_basis_eval_contMDiffOn
        (I := I) (M := M) g r s α T₀ φ)
    (fun φ =>
      chartLowerAllUpperIndices_model_basis_eval_contMDiffOn
        (I := I) (M := M) g r s α T₁ φ)

end Smoothness




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner

end
