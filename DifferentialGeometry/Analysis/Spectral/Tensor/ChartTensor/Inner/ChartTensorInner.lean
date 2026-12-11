module

public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.Defs

@[expose] public section

section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner




open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (covariantTensorInnerPointwise
    lowerAllUpperIndices
    lowerAllUpperIndices_apply
    separableFormAt
    separableFormAt_apply
    tensorInnerPointwise)
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma chartSeparableFormAt_chartJ_compose
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r : ℕ) (v_first : Fin r → E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r
        (fun k : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b (v_first k))
      = (separableFormAt (I := I) (M := M) g b r v_first).compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b) := by
  classical
  refine ContinuousMultilinearMap.ext ?_
  intro w
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt_apply]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, separableFormAt_apply]
  refine Finset.prod_congr rfl ?_
  intro k _
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramBilin_eq_innerJinv (I := I) (M := M) g α b]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.chartJinv_chartJ (I := I) (M := M) α hb (v_first k)]

theorem chartTensorInnerPointwise_0s_eq_tensorInnerPointwise_0s_chartJ
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (s : ℕ) (A B : Tensor0SModel s ℝ E) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.chartTensorInnerPointwise0s (I := I) (M := M) s g α b A B =
      covariantTensorInnerPointwise (I := I) (M := M) s g b
        (A.compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b))
        (B.compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)) := by
  classical
  have hbridge :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensorInnerPointwise_0s_bridge_identity (I := I) (M := M) g α s hb
      (A.compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b))
      (B.compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b))
  have hAcompose :
      (A.compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α
            b)).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) = A := by
    refine ContinuousMultilinearMap.ext ?_
    intro m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.chartJ_chartJinv (I := I) (M := M) α hb (m k)
  have hBcompose :
      (B.compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α
            b)).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) = B := by
    refine ContinuousMultilinearMap.ext ?_
    intro m
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.chartJ_chartJinv (I := I) (M := M) α hb (m k)
  rw [hAcompose, hBcompose] at hbridge
  exact hbridge.symm

theorem chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise_0s_compChartJ
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (T₀ T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ =
      covariantTensorInnerPointwise (I := I) (M := M) (r + s) g b
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T₀).compContinuousLinearMap
          (fun _ : Fin (r + s) => chartTrivializationLinearMap (I := I) (M := M) α b))
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T₁).compContinuousLinearMap
          (fun _ : Fin (r + s) => chartTrivializationLinearMap (I := I) (M := M) α b)) := by
  rw [chartTensorInnerPointwise_rs_model_def]
  exact chartTensorInnerPointwise_0s_eq_tensorInnerPointwise_0s_chartJ
    (I := I) (M := M) g α hb (r + s) _ _

noncomputable def chartRSTwist
    (α : M) (b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    TensorRSModel r s ℝ E :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b)).comp <|
    T.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b)))

@[simp]
lemma chartRSTwist_apply
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E)
    (α' : Tensor0SModel r ℝ E) :
    chartRSTwist (I := I) (M := M) α b r s T α' =
      (T (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α
              b))).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b) := by
  rfl

noncomputable def chartTransitionLinearEquiv
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    E ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := chartTrivializationLinearMap (I := I) (M := M) α b
      invFun := chartTrivializationLinearMapSymm (I := I) (M := M) α b
      left_inv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.chartJinv_chartJ (I := I) (M := M) α hb
      right_inv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.chartJ_chartJinv (I := I) (M := M) α hb
      map_add' := fun x y =>
        map_add (chartTrivializationLinearMap (I := I) (M := M) α b) x y
      map_smul' := fun c x =>
        map_smul (chartTrivializationLinearMap (I := I) (M := M) α b) c x }

@[simp]
lemma chartTransitionLinearEquiv_apply
    (α b : M) (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : E) :
    chartTransitionLinearEquiv (I := I) (M := M) α hb v =
      chartTrivializationLinearMap (I := I) (M := M) α b v := rfl

@[simp]
lemma chartTransitionLinearEquiv_symm_apply
    (α b : M) (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : E) :
    (chartTransitionLinearEquiv (I := I) (M := M) α hb).symm v =
      chartTrivializationLinearMapSymm (I := I) (M := M) α b v := rfl

lemma chartRSTwist_eq_congrLinearEquiv
    (α b : M) (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwist (I := I) (M := M) α b r s T =
      TensorRSModel.congrLinearEquiv
        (chartTransitionLinearEquiv (I := I) (M := M) α hb) r s T := by
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwist_apply]
  have hL : ((chartTransitionLinearEquiv (I := I) (M := M) α hb : E ≃L[ℝ] E) :
      E →L[ℝ] E) = chartTrivializationLinearMap (I := I) (M := M) α b := by
    ext v
    rfl
  have hL' : (((chartTransitionLinearEquiv (I := I) (M := M) α hb).symm : E ≃L[ℝ] E) :
      E →L[ℝ] E) = chartTrivializationLinearMapSymm (I := I) (M := M) α b := by
    ext v
    rfl
  rw [TensorRSModel.congrLinearEquiv]
  rw [ContinuousLinearEquiv.arrowCongr_apply]
  rw [ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply]
  rw [ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_symm]
  rw [ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply]
  rw [hL, hL']

lemma chartLowerAllUpperIndices_model_compChartJ
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (T : TensorRSModel r s ℝ E) :
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndicesModel (I := I) (M := M) r s g α b T).compContinuousLinearMap
        (fun _ : Fin (r + s) => chartTrivializationLinearMap (I := I) (M := M) α b)
      = lowerAllUpperIndices (I := I) (M := M) g r s b
          (chartRSTwist (I := I) (M := M) α b r s T) := by
  classical
  refine ContinuousMultilinearMap.ext ?_
  intro v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    DifferentialGeometry.Geometry.Metric.Coordinates.chartLowerAllUpperIndices_model_apply]
  rw [lowerAllUpperIndices_apply]
  rw [chartRSTwist_apply]
  have hsep :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartSeparableFormAt (I := I) (M := M) g α b r
          (fun i : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b
            (v (Fin.castAdd s i)))
        = (separableFormAt (I := I) (M := M) g b r
            (fun i : Fin r => v (Fin.castAdd s i))).compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b) := by
    have := chartSeparableFormAt_chartJ_compose (I := I) (M := M) g α hb r
      (fun i : Fin r => v (Fin.castAdd s i))
    exact this
  rw [hsep]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (T₀ T₁ : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁ =
      tensorInnerPointwise (I := I) (M := M) g r s b
        (chartRSTwist (I := I) (M := M) α b r s T₀)
        (chartRSTwist (I := I) (M := M) α b r s T₁) := by
  rw [chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise_0s_compChartJ
    (I := I) (M := M) g r s α hb T₀ T₁]
  rw [chartLowerAllUpperIndices_model_compChartJ
    (I := I) (M := M) g r s α hb T₀]
  rw [chartLowerAllUpperIndices_model_compChartJ
    (I := I) (M := M) g r s α hb T₁]
  rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner

end
