import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacian
import DifferentialGeometry.Analysis.Sobolev.AddCircle.SupNorm

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
theorem exists_norm_ccTensorToHs_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 σ S‖ ≤ C * B := by
  exact exists_norm_sobolev_le_iteratedDeriv_sup g σ

theorem exists_norm_sub_ccTensorToHs_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (σ : ℝ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 σ S - ccTensorToHs g 0 σ T‖ ≤ C * B := by
  exact exists_norm_sub_sobolev_le_iteratedDeriv_sup g σ

theorem exists_norm_ccTensorToHs_three_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 4, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 3 S‖ ≤ C * B := by
  simpa only [show 2 * (2 : ℕ) = 4 by norm_num] using
    exists_norm_sobolev_le_iteratedDeriv_sup_of_le_even g 2
      (by norm_num : (3 : ℝ) ≤ 4)

theorem exists_norm_sub_ccTensorToHs_three_le_iteratedDeriv
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S T : SmoothCcTensor g 0 0) (B : ℝ),
      0 ≤ B →
      (∀ j ≤ 4, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 S.toSection
          (y : AddCircle (1 : ℝ))) x -
          iteratedDeriv j (fun y : ℝ => TensorRSField.scalar0 T.toSection
            (y : AddCircle (1 : ℝ))) x| ≤ B) →
      ‖ccTensorToHs g 0 3 S - ccTensorToHs g 0 3 T‖ ≤ C * B := by
  simpa only [show 2 * (2 : ℕ) = 4 by norm_num] using
    exists_norm_sub_sobolev_le_iteratedDeriv_sup_of_le_even g 2
      (by norm_num : (3 : ℝ) ≤ 4)

end AddCircle

end
