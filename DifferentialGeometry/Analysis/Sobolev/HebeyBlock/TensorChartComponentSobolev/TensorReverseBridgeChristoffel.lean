module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentWkpNormBoundFromH1
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.SobolevBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientLpNormPerIndex

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace HebeyBlock

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponentScalar_eLpNorm_le_h1Norm_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s) (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (tensorChartComponentScalar (I := I) (M := M)
            g r s T.toCcTensor α Idx Jdx) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖T‖ := by
  classical
  obtain ⟨C₀, hC₀_nn, hC₀_bound⟩ :=
    DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.tensorChartComponentScalar_eLpNorm_le
      (I := I) (M := M) g r s
  refine ⟨C₀, hC₀_nn, ?_⟩
  intro T α Idx Jdx
  have h_bound :=
    hC₀_bound T α Idx Jdx
  have h_coe : (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ :=
    (show (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ from (by rw [show (‖T‖₊ : ℝ≥0∞) = ‖T‖ₑ from (eNorm_eq_nnNorm T).symm, ← ofReal_norm]))
  rw [h_coe] at h_bound
  exact h_bound

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponentScalar_wkpNormChart_le_h1Norm_of_grad_l2
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (hGrad : ∃ C_grad : ℝ, 0 ≤ C_grad ∧
      ∀ (T : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s) (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (fun b : M => Real.sqrt
            (g.inner b
              (gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s T.toCcTensor α Idx Jdx) b)
              (gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s T.toCcTensor α Idx Jdx) b))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C_grad * ENNReal.ofReal ‖T‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : Spectral.Tensor.Variational.SmoothCcTensorH1 g r s) (α : M)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        wkpNormChart (I := I) (M := M) 1 2
            (tensorChartComponentScalar (I := I) (M := M)
              g r s T.toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖T‖ := by
  classical
  obtain ⟨C_grad, hC_grad_nn, hGrad_le⟩ := hGrad
  have hper_α := fun α : M =>
    tensorChartComponentScalar_wkpNormChart_le_const_mul_h1Norm
      (I := I) (M := M) g r s α hC_grad_nn
      (fun T Idx Jdx => by
        rw [(show (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ from (by rw [show (‖T‖₊ : ℝ≥0∞) = ‖T‖ₑ from (eNorm_eq_nnNorm T).symm, ← ofReal_norm]))]
        exact hGrad_le T α Idx Jdx)
  set S : Finset M := Spectral.Tensor.NormEstimates.TensorComponent.chartAtlasPOUActiveFinset (I := I) (M := M)
    with hS_def
  set Cα : M → ℝ := fun α => Classical.choose (hper_α α) with hCα_def
  have hCα_nn : ∀ α : M, 0 ≤ Cα α :=
    fun α => (Classical.choose_spec (hper_α α)).1
  refine ⟨∑ α ∈ S, Cα α, Finset.sum_nonneg (fun α _ => hCα_nn α), ?_⟩
  intro T α Idx Jdx
  by_cases hα : α ∈ S
  · have h_per := (Classical.choose_spec (hper_α α)).2 T Idx Jdx
    have hCα_le_total : Cα α ≤ ∑ β ∈ S, Cα β := by
      have h_split :
          ∑ β ∈ S, Cα β =
            Cα α + ∑ β ∈ S.erase α, Cα β := by
        rw [← Finset.sum_erase_add _ _ hα, add_comm]
      rw [h_split]
      have h_rest_nn : 0 ≤ ∑ β ∈ S.erase α, Cα β :=
        Finset.sum_nonneg (fun β _ => hCα_nn β)
      linarith
    have h_const_le :
        ENNReal.ofReal (Cα α) ≤ ENNReal.ofReal (∑ α ∈ S, Cα α) :=
      ENNReal.ofReal_le_ofReal hCα_le_total
    have h_envelope :
        ENNReal.ofReal (Cα α) * (‖T‖₊ : ℝ≥0∞) ≤
          ENNReal.ofReal (∑ α ∈ S, Cα α) * (‖T‖₊ : ℝ≥0∞) :=
      mul_le_mul_of_nonneg_right h_const_le (zero_le)
    rw [← (show (‖T‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖T‖ from (by rw [show (‖T‖₊ : ℝ≥0∞) = ‖T‖ₑ from (eNorm_eq_nnNorm T).symm, ← ofReal_norm]))]
    exact h_per.trans h_envelope
  · have h_zero :=
      Spectral.Tensor.NormEstimates.TensorComponent.chartAtlasPOU_eq_zero_of_notMem_activeFinset
        (I := I) (M := M) hα
    have h_scalar_zero :
        tensorChartComponentScalar (I := I) (M := M)
            g r s T.toCcTensor α Idx Jdx = 0 :=
      Spectral.Tensor.NormEstimates.TensorComponent.tensorChartComponentScalar_eq_zero_of_pou_zero
        (I := I) (M := M) g r s α h_zero T.toCcTensor Idx Jdx
    rw [h_scalar_zero]
    have h_wkp_zero :
        wkpNormChart (I := I) (M := M) 1 2
            (fun _ : M => (0 : ℝ)) = 0 :=
      wkpNormChart_zero_fun (I := I) (M := M) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_zero_fun_eq :
        (0 : M → ℝ) = (fun _ : M => (0 : ℝ)) := by rfl
    rw [h_zero_fun_eq, h_wkp_zero]
    exact zero_le

end HebeyBlock
end Sobolev
end Analysis
end DifferentialGeometry

end
