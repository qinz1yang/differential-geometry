module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentWkpNormBoundFromH1
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientLpNormPerIndex
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.SobolevBound

@[expose] public section

section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace HebeyBlock

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private noncomputable def perAlphaGradConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) : ℝ :=
  Classical.choose
    (exists_eLpNorm_sqrt_g_inner_gradFun_tensorChartComponentScalar_le_const_mul_h1Norm
      (I := I) (M := M) g r s α)

omit [CompleteSpace E] in
private lemma perAlphaGradConstant_intrinsic_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    0 ≤ perAlphaGradConstant (I := I) (M := M) g r s α :=
  (Classical.choose_spec
    (exists_eLpNorm_sqrt_g_inner_gradFun_tensorChartComponentScalar_le_const_mul_h1Norm
      (I := I) (M := M) g r s α)).1

omit [CompleteSpace E] in
private lemma perAlphaGradConstant_intrinsic_bound
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    eLpNorm (fun b : M => Real.sqrt
        (g.inner b
          (gradFun (I := I) g
            (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) b)
          (gradFun (I := I) g
            (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) b))) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal (perAlphaGradConstant (I := I) (M := M) g r s α) *
        (‖S‖₊ : ℝ≥0∞) :=
  (Classical.choose_spec
    (exists_eLpNorm_sqrt_g_inner_gradFun_tensorChartComponentScalar_le_const_mul_h1Norm
      (I := I) (M := M) g r s α)).2 S Idx Jdx

private noncomputable def totalActiveGradConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) : ℝ :=
  ∑ α ∈ chartAtlasPOUActiveFinset I M,
    perAlphaGradConstant (I := I) (M := M) g r s α

omit [CompleteSpace E] in
private lemma totalActiveGradConstant_intrinsic_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    0 ≤ totalActiveGradConstant (I := I) (M := M) g r s := by
  classical
  unfold totalActiveGradConstant
  exact Finset.sum_nonneg (fun α _ =>
    perAlphaGradConstant_intrinsic_nonneg (I := I) (M := M) g r s α)

omit [CompleteSpace E] in
private lemma perAlphaGradConstant_le_totalActiveGradConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {α : M}
    (hα : α ∈ chartAtlasPOUActiveFinset I M) :
    perAlphaGradConstant (I := I) (M := M) g r s α ≤
      totalActiveGradConstant (I := I) (M := M) g r s := by
  classical
  unfold totalActiveGradConstant
  have h_split :
      ∑ β ∈ chartAtlasPOUActiveFinset I M,
        perAlphaGradConstant (I := I) (M := M) g r s β =
        perAlphaGradConstant (I := I) (M := M) g r s α +
        ∑ β ∈ (chartAtlasPOUActiveFinset I M).erase α,
          perAlphaGradConstant (I := I) (M := M) g r s β := by
    rw [← Finset.sum_erase_add _ _ hα, add_comm]
  rw [h_split]
  have h_rest_nn :
      0 ≤ ∑ β ∈ (chartAtlasPOUActiveFinset I M).erase α,
            perAlphaGradConstant (I := I) (M := M) g r s β :=
    Finset.sum_nonneg (fun β _ =>
      perAlphaGradConstant_intrinsic_nonneg (I := I) (M := M) g r s β)
  linarith

omit [CompleteSpace E] in
theorem tensorChartComponentScalar_grad_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C_grad : ℝ, 0 ≤ C_grad ∧
      ∀ (S : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s) (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (fun b : M => Real.sqrt
            (g.inner b
              (gradFun (I := I) g
                (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b)
              (gradFun (I := I) g
                (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C_grad * (‖S‖₊ : ℝ≥0∞) := by
  classical
  refine ⟨totalActiveGradConstant (I := I) (M := M) g r s,
    totalActiveGradConstant_intrinsic_nonneg (I := I) (M := M) g r s, ?_⟩
  intro S α Idx Jdx
  by_cases hα : α ∈ chartAtlasPOUActiveFinset I M
  · have h_per :
        eLpNorm (fun b : M => Real.sqrt
            (g.inner b
              (gradFun (I := I) g
                (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b)
              (gradFun (I := I) g
                (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal
              (perAlphaGradConstant (I := I) (M := M) g r s α) *
            (‖S‖₊ : ℝ≥0∞) :=
      perAlphaGradConstant_intrinsic_bound (I := I) (M := M) g r s α S Idx Jdx
    have h_const_le :
        ENNReal.ofReal
            (perAlphaGradConstant (I := I) (M := M) g r s α) ≤
          ENNReal.ofReal
            (totalActiveGradConstant (I := I) (M := M) g r s) :=
      ENNReal.ofReal_le_ofReal
        (perAlphaGradConstant_le_totalActiveGradConstant
          (I := I) (M := M) g r s hα)
    have h_envelope_le :
        ENNReal.ofReal
              (perAlphaGradConstant (I := I) (M := M) g r s α) *
              (‖S‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal
              (totalActiveGradConstant (I := I) (M := M) g r s) *
              (‖S‖₊ : ℝ≥0∞) :=
      mul_le_mul_of_nonneg_right h_const_le (by exact zero_le)
    exact h_per.trans h_envelope_le
  · rw [eLpNorm_grad_tensorChartComponentScalar_eq_zero_of_notMem_activeFinset
      (I := I) (M := M) g r s hα S.toCcTensor Idx Jdx]
    exact zero_le

end HebeyBlock
end Sobolev
end Analysis
end DifferentialGeometry

end
end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace HebeyBlock

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
private lemma exists_perAlphaSobolevConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        wkpNormChart (I := I) (M := M) 1 2
            (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C_grad, hC_grad_nn, hC_grad_bound⟩ :=
    tensorChartComponentScalar_grad_eLpNorm_le
      (I := I) (M := M) g r s
  exact Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_wkpNormChart_le_const_mul_h1Norm
    (I := I) (M := M) g r s α hC_grad_nn
    (fun S Idx Jdx => hC_grad_bound S α Idx Jdx)

private noncomputable def perAlphaSobolevConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) : ℝ :=
  Classical.choose
    (exists_perAlphaSobolevConstant (I := I) (M := M) g r s α)

omit [CompleteSpace E] in
private lemma perAlphaSobolevConstant_intrinsic_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    0 ≤ perAlphaSobolevConstant (I := I) (M := M) g r s α :=
  (Classical.choose_spec
    (exists_perAlphaSobolevConstant
      (I := I) (M := M) g r s α)).1

omit [CompleteSpace E] in
private lemma perAlphaSobolevConstant_intrinsic_bound
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    wkpNormChart (I := I) (M := M) 1 2
        (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s S.toCcTensor α Idx Jdx) ≤
      ENNReal.ofReal
          (perAlphaSobolevConstant (I := I) (M := M) g r s α) *
        (‖S‖₊ : ℝ≥0∞) :=
  (Classical.choose_spec
    (exists_perAlphaSobolevConstant
      (I := I) (M := M) g r s α)).2 S Idx Jdx

private noncomputable def totalActiveSobolevConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) : ℝ :=
  ∑ α ∈ chartAtlasPOUActiveFinset I M,
    perAlphaSobolevConstant (I := I) (M := M) g r s α

omit [CompleteSpace E] in
private lemma totalActiveSobolevConstant_intrinsic_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    0 ≤ totalActiveSobolevConstant (I := I) (M := M) g r s := by
  classical
  unfold totalActiveSobolevConstant
  exact Finset.sum_nonneg (fun α _ =>
    perAlphaSobolevConstant_intrinsic_nonneg (I := I) (M := M) g r s α)

omit [CompleteSpace E] in
private lemma perAlphaSobolevConstant_le_totalActiveSobolevConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {α : M}
    (hα : α ∈ chartAtlasPOUActiveFinset I M) :
    perAlphaSobolevConstant (I := I) (M := M) g r s α ≤
      totalActiveSobolevConstant (I := I) (M := M) g r s := by
  classical
  unfold totalActiveSobolevConstant
  have h_split :
      ∑ β ∈ chartAtlasPOUActiveFinset I M,
        perAlphaSobolevConstant (I := I) (M := M) g r s β =
        perAlphaSobolevConstant (I := I) (M := M) g r s α +
        ∑ β ∈ (chartAtlasPOUActiveFinset I M).erase α,
          perAlphaSobolevConstant (I := I) (M := M) g r s β := by
    rw [← Finset.sum_erase_add _ _ hα, add_comm]
  rw [h_split]
  have h_rest_nn :
      0 ≤ ∑ β ∈ (chartAtlasPOUActiveFinset I M).erase α,
            perAlphaSobolevConstant (I := I) (M := M) g r s β :=
    Finset.sum_nonneg (fun β _ =>
      perAlphaSobolevConstant_intrinsic_nonneg (I := I) (M := M) g r s β)
  linarith

omit [CompleteSpace E] in
theorem tensorChartComponent_wkpNormChart_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s) (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        wkpNormChart (I := I) (M := M) 1 2
            (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  refine ⟨totalActiveSobolevConstant (I := I) (M := M) g r s,
    totalActiveSobolevConstant_intrinsic_nonneg (I := I) (M := M) g r s, ?_⟩
  intro S α Idx Jdx
  by_cases hα : α ∈ chartAtlasPOUActiveFinset I M
  · have h_per :
        wkpNormChart (I := I) (M := M) 1 2
            (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal
              (perAlphaSobolevConstant (I := I) (M := M) g r s α) *
            (‖S‖₊ : ℝ≥0∞) :=
      perAlphaSobolevConstant_intrinsic_bound
        (I := I) (M := M) g r s α S Idx Jdx
    have h_const_le :
        ENNReal.ofReal
            (perAlphaSobolevConstant (I := I) (M := M) g r s α) ≤
          ENNReal.ofReal
            (totalActiveSobolevConstant (I := I) (M := M) g r s) :=
      ENNReal.ofReal_le_ofReal
        (perAlphaSobolevConstant_le_totalActiveSobolevConstant
          (I := I) (M := M) g r s hα)
    have h_envelope_le :
        ENNReal.ofReal
              (perAlphaSobolevConstant (I := I) (M := M) g r s α) *
              (‖S‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal
              (totalActiveSobolevConstant (I := I) (M := M) g r s) *
              (‖S‖₊ : ℝ≥0∞) :=
      mul_le_mul_of_nonneg_right h_const_le (by exact zero_le)
    exact h_per.trans h_envelope_le
  · rw [wkpNormChart_tensorChartComponentScalar_eq_zero_of_notMem_activeFinset
      (I := I) (M := M) g r s hα S.toCcTensor Idx Jdx]
    exact zero_le

end HebeyBlock
end Sobolev
end Analysis
end DifferentialGeometry

end
