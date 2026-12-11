module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

omit [BoundarylessManifold I M] in
theorem ccTensorToHs_add_two_norm_eq_oneMinusConnLap (g : SmoothRiemannianMetric I M)
    (s : ℕ) (σ : ℝ) (S : SmoothCcTensor g 0 s) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g s (σ + 2) S‖ =
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g s σ (oneMinusConnLapSmooth g 0 s S)‖ := by
  have hsq : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g s (σ + 2) S‖ ^ 2 =
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g s σ (oneMinusConnLapSmooth g 0 s S)‖ ^ 2 := by
    rw [Sobolev.TensorHilbert.CovariantJet.ccToHs_norm_sq, Sobolev.TensorHilbert.CovariantJet.ccToHs_norm_sq]
    apply tsum_congr
    intro i
    rw [oneMinus_coeff]
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one (Tensor.SobolevScale.one_le_one_add_lambda i)), Real.rpow_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end DifferentialGeometry.Analysis.Spectral
