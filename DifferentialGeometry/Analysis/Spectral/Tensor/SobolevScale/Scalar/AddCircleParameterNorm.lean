module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Analysis.Sobolev.AddCircle.SupNorm
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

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

local instance AddCircleParameterNorm.instNeZeroNatFinrankReal_differentialGeometry : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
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
