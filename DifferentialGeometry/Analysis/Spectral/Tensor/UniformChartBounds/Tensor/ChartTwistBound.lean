module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound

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
