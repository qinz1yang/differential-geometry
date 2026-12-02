module

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SCovariantDerivative
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.CoordinateTensorInner
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Finset
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartLeviCivitaParallelCLM_norm_le
    (g : SmoothRiemannianMetric I M) (α b : M)
    (X : Π b' : M, TangentSpace I b')
    (C_J C_Jinv C_χ : ℝ)
    (hCJ : ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤ C_J)
    (hCJinv : ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ≤ C_Jinv)
      (hCJinv_nn : 0 ≤ C_Jinv)
    (hCχ : ∀ Y : E, ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * ‖Y‖)
    (hCχ_nn : 0 ≤ C_χ) :
    ‖chartLeviCivitaParallelCLM (I := I) g α b X‖ ≤
      C_Jinv * C_χ * C_J * ‖X b‖ := by
  classical
  unfold chartLeviCivitaParallelCLM
  set Y : E := trivToE (I := I) α b (X b) with hY_def
  have h_comp_le :
      ‖(trivFromE (I := I) α b).comp
          (christoffelCorrection (I := I) g α b Y)‖ ≤
        ‖trivFromE (I := I) α b‖ *
          ‖christoffelCorrection (I := I) g α b Y‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h_trivFromE_norm :
      ‖trivFromE (I := I) α b‖ = ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ := rfl
  have h_trivFromE_le : ‖trivFromE (I := I) α b‖ ≤ C_Jinv := by
    rw [h_trivFromE_norm]; exact hCJinv
  have h_trivFromE_nn : 0 ≤ ‖trivFromE (I := I) α b‖ := norm_nonneg _
  have h_Y_le_triv :
      ‖Y‖ ≤ ‖trivToE (I := I) α b‖ * ‖X b‖ := by
    rw [hY_def]
    exact (trivToE (I := I) α b).le_opNorm (X b)
  have h_triv_J : ‖trivToE (I := I) α b‖ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ :=
    rfl
  have h_Xb_nn : 0 ≤ ‖X b‖ := norm_nonneg _
  have h_Y_le : ‖Y‖ ≤ C_J * ‖X b‖ := by
    refine h_Y_le_triv.trans ?_
    rw [h_triv_J]
    exact mul_le_mul_of_nonneg_right hCJ h_Xb_nn
  have h_χ_Y : ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * ‖Y‖ := hCχ Y
  have h_Y_nn : 0 ≤ ‖Y‖ := norm_nonneg _
  have h_χ_le : ‖christoffelCorrection (I := I) g α b Y‖ ≤ C_χ * (C_J * ‖X b‖) :=
    h_χ_Y.trans (mul_le_mul_of_nonneg_left h_Y_le hCχ_nn)
  have h_χ_nn : 0 ≤ ‖christoffelCorrection (I := I) g α b Y‖ := norm_nonneg _
  have h_step1 :
      ‖trivFromE (I := I) α b‖ *
          ‖christoffelCorrection (I := I) g α b Y‖ ≤
        C_Jinv * ‖christoffelCorrection (I := I) g α b Y‖ :=
    mul_le_mul_of_nonneg_right h_trivFromE_le h_χ_nn
  have h_step2 :
      C_Jinv * ‖christoffelCorrection (I := I) g α b Y‖ ≤
        C_Jinv * (C_χ * (C_J * ‖X b‖)) :=
    mul_le_mul_of_nonneg_left h_χ_le hCJinv_nn
  have h_rearrange :
      C_Jinv * (C_χ * (C_J * ‖X b‖)) = C_Jinv * C_χ * C_J * ‖X b‖ := by ring
  linarith

end Connection
end Geometry
end DifferentialGeometry

end
end

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma tensorRSIntrinsicChartCLM_apply_norm_le
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b') (b : M)
    {C_fib C_J : ℝ}
    (hC_fib : ∀ D : TensorRSModel r s ℝ E,
      ‖tensorRSChartFiberFromModel (I := I) r s α b D‖ ≤ C_fib * ‖D‖)
    (hC_fib_nn : 0 ≤ C_fib)
    (hC_J : ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ≤ C_J)
    (X : TangentSpace I b) :
    ‖tensorRSIntrinsicChartCLM (I := I) r s α T b X‖ ≤
      C_fib * C_J *
        ‖fderiv ℝ (tensorRSChartESectionRepr (I := I) r s α T ∘
          (extChartAt I α).symm) (extChartAt I α b)‖ * ‖X‖ := by
  classical
  set F : E → TensorRSModel r s ℝ E :=
    tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm with hF_def
  set p : E := extChartAt I α b with hp_def
  set D : TensorRSModel r s ℝ E := fderiv ℝ F p (trivToE (I := I) α b X) with hD_def
  have h_apply :
      tensorRSIntrinsicChartCLM (I := I) r s α T b X =
        tensorRSChartFiberFromModel (I := I) r s α b D := by
    rw [tensorRSIntrinsicChartCLM_apply (I := I) r s α T b X]
  rw [h_apply]
  have h_fib_le : ‖tensorRSChartFiberFromModel (I := I) r s α b D‖ ≤ C_fib * ‖D‖ :=
    hC_fib D
  have h_D_le_fderiv :
      ‖D‖ ≤ ‖fderiv ℝ F p‖ * ‖trivToE (I := I) α b X‖ := by
    rw [hD_def]
    exact (fderiv ℝ F p).le_opNorm (trivToE (I := I) α b X)
  have h_trivToE_le :
      ‖trivToE (I := I) α b X‖ ≤ ‖trivToE (I := I) α b‖ * ‖X‖ :=
    (trivToE (I := I) α b).le_opNorm X
  have h_triv_J :
      ‖trivToE (I := I) α b‖ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ := rfl
  have h_X_nn : 0 ≤ ‖X‖ := norm_nonneg _
  have h_trivToE_le_CJ : ‖trivToE (I := I) α b X‖ ≤ C_J * ‖X‖ := by
    refine h_trivToE_le.trans ?_
    rw [h_triv_J]
    exact mul_le_mul_of_nonneg_right hC_J h_X_nn
  set N : ℝ := ‖fderiv ℝ F p‖ with hN_def
  have hN_nn : 0 ≤ N := norm_nonneg _
  have h_trivToE_nn : 0 ≤ ‖trivToE (I := I) α b X‖ := norm_nonneg _
  have h_D_le :
      ‖D‖ ≤ N * (C_J * ‖X‖) :=
    h_D_le_fderiv.trans (mul_le_mul_of_nonneg_left h_trivToE_le_CJ hN_nn)
  have h_D_nn : 0 ≤ ‖D‖ := norm_nonneg _
  have h_main_step :
      ‖tensorRSChartFiberFromModel (I := I) r s α b D‖ ≤ C_fib * (N * (C_J * ‖X‖)) :=
    h_fib_le.trans (mul_le_mul_of_nonneg_left h_D_le hC_fib_nn)
  have h_rearrange :
      C_fib * (N * (C_J * ‖X‖)) = C_fib * C_J * N * ‖X‖ := by ring
  rw [h_rearrange] at h_main_step
  exact h_main_step

end Connection
end Geometry
end DifferentialGeometry

end
end

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap ContinuousMultilinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [T2Space M] in
lemma chartRSTwist_opNorm_le
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    ‖chartRSTwist (I := I) (M := M) α b r s T‖ ≤
      ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
        ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r * ‖T‖ := by
  unfold chartRSTwist
  set A := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b) with hA_def
  set B := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b) with hB_def
  have hA : ‖A‖ ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s := by
    rw [hA_def]
    simpa [Finset.prod_const, Fintype.card_fin] using
      (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
        (G := ℝ) (f := fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b))
  have hB : ‖B‖ ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r := by
    rw [hB_def]
    simpa [Finset.prod_const, Fintype.card_fin] using
      (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
        (G := ℝ) (f := fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
  calc
    ‖A.comp (T.comp B)‖ ≤ ‖A‖ * ‖T.comp B‖ :=
      ContinuousLinearMap.opNorm_comp_le (h := A) (T.comp B)
    _ ≤ ‖A‖ * (‖T‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le (h := T) B) (norm_nonneg A)
    _ ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
          (‖T‖ * ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r) :=
      mul_le_mul hA (mul_le_mul_of_nonneg_left hB (norm_nonneg T))
        (mul_nonneg (norm_nonneg T) (norm_nonneg B))
        (pow_nonneg (norm_nonneg _) s)
    _ = ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ s *
          ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ r * ‖T‖ := by ring

omit [T2Space M] in
lemma chartRSTwistInv_opNorm_le
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    ‖chartRSTwistInv (I := I) (M := M) α b r s T‖ ≤
      ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
        ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r * ‖T‖ := by
  unfold chartRSTwistInv
  set A := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) with hA_def
  set B := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b) with hB_def
  have hA : ‖A‖ ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s := by
    rw [hA_def]
    simpa [Finset.prod_const, Fintype.card_fin] using
      (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
        (G := ℝ) (f := fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
  have hB : ‖B‖ ≤ ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r := by
    rw [hB_def]
    simpa [Finset.prod_const, Fintype.card_fin] using
      (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
        (G := ℝ) (f := fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))
  calc
    ‖A.comp (T.comp B)‖ ≤ ‖A‖ * ‖T.comp B‖ :=
      ContinuousLinearMap.opNorm_comp_le (h := A) (T.comp B)
    _ ≤ ‖A‖ * (‖T‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le (h := T) B) (norm_nonneg A)
    _ ≤ ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
          (‖T‖ * ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r) :=
      mul_le_mul hA (mul_le_mul_of_nonneg_left hB (norm_nonneg T))
        (mul_nonneg (norm_nonneg T) (norm_nonneg B))
        (pow_nonneg (norm_nonneg _) s)
    _ = ‖chartTrivializationLinearMapSymm (I := I) (M := M) α b‖ ^ s *
          ‖chartTrivializationLinearMap (I := I) (M := M) α b‖ ^ r * ‖T‖ := by ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
