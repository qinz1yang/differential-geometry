module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.Defs
public import DifferentialGeometry.Analysis.Calculus.ContinuousQuadraticForm

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Tensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


section JointCont

variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartTensorInnerPointwise_rs_model_quadratic_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ContinuousOn
      (fun bT : M × TensorRSModel r s ℝ E =>
          chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α bT.1 bT.2 bT.2)
      ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) := by
  classical
  let ι := Fin (Module.finrank ℝ (TensorRSModel r s ℝ E))
  let basis : Module.Basis ι ℝ (TensorRSModel r s ℝ E) :=
    Module.finBasis ℝ (TensorRSModel r s ℝ E)
  set baseSet : Set M := (trivializationAt E (TangentSpace I) α).baseSet with hbaseSet_def
  let B : M → TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E →L[ℝ] ℝ := fun b =>
    LinearMap.toContinuousLinearMap
      { toFun := fun T₀ =>
          LinearMap.toContinuousLinearMap
            { toFun := fun T₁ =>
                chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T₀ T₁
              map_add' := fun T₁ T₁' =>
                chartTensorInnerPointwise_rs_model_add_right
                  (I := I) (M := M) g r s α b T₀ T₁ T₁'
              map_smul' := fun c T₁ =>
                chartTensorInnerPointwise_rs_model_smul_right
                  (I := I) (M := M) g r s α b c T₀ T₁ }
        map_add' := fun T₀ T₀' => by
          ext T₁
          exact chartTensorInnerPointwise_rs_model_add_left
            (I := I) (M := M) g r s α b T₀ T₀' T₁
        map_smul' := fun c T₀ => by
          ext T₁
          exact chartTensorInnerPointwise_rs_model_smul_left
            (I := I) (M := M) g r s α b c T₀ T₁ }
  have hB : ∀ i j : ι, ContinuousOn (fun x : M => B x (basis i) (basis j)) baseSet := by
    intro i j
    exact (chartTensorInnerPointwise_rs_model_contMDiffOn
      (I := I) (M := M) g r s α (basis i) (basis j)).continuousOn
  have h := DifferentialGeometry.Analysis.Calculus.continuousOn_quadratic_form_of_coefficients
    basis B (S := baseSet) hB
  simpa [B, baseSet] using h

end JointCont

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
