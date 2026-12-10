module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.ConnectionLaplacian
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma tensorSobolevWeight_eq_one_add_lambda_pow (g₀ : SmoothRiemannianMetric I M)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g₀ 0 2) (n : ℕ) :
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i ((n : ℕ) : ℝ) =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ n := by
  unfold Tensor.SobolevScale.tensorSobolevWeight
  rw [Real.rpow_natCast]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensorL2Inner_self_eq_norm_toL2_sq (g₀ : SmoothRiemannianMetric I M)
    (r s : ℕ) (X : SmoothCcTensor g₀ r s) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ r s X.toFun X.toFun =
      ‖SmoothCcTensor.toL2 X‖ ^ 2 := by
  have h1 : (⟪SmoothCcTensor.toL2 X, SmoothCcTensor.toL2 X⟫_ℝ : ℝ) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ r s X.toFun X.toFun := by
    rw [SmoothCcTensor.inner_toL2]
    exact SmoothCcTensor.inner_def X X
  rw [← h1, real_inner_self_eq_norm_sq]

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma oneMinusConnLapSmoothIter_comp
    (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (w : SmoothCcTensor g₀ 0 2) :
    oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p
        (oneMinusConnLapSmooth (I := I) g₀ 0 2 w) =
      oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1) w := by
  induction p with
  | zero => rfl
  | succ p ih =>
      have h1 : oneMinusConnLapSmoothIter (I := I) g₀ 0 2 (p + 1)
            (oneMinusConnLapSmooth (I := I) g₀ 0 2 w) =
          oneMinusConnLapSmooth (I := I) g₀ 0 2
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p
              (oneMinusConnLapSmooth (I := I) g₀ 0 2 w)) := by
        rw [oneMinusConnLapSmoothIter_succ]
      rw [h1, ih]
      rfl

omit [BoundarylessManifold I M] in
private lemma norm_ccTensorToHs_zero_eq_toL2
    (g₀ : SmoothRiemannianMetric I M) (w : SmoothCcTensor g₀ 0 2) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 0 w‖ =
      ‖SmoothCcTensor.toL2 w‖ := by
  have hsq : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 0 w‖ ^ 2 =
      ‖SmoothCcTensor.toL2 w‖ ^ 2 := by
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum,
      ← tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
        (SmoothCcTensor.toL2 w)]
    refine tsum_congr (fun i => ?_)
    rw [Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_zero, one_mul]
  have h1 : 0 ≤ ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 0 w‖ := norm_nonneg _
  have h2 : 0 ≤ ‖SmoothCcTensor.toL2 w‖ := norm_nonneg _
  nlinarith [hsq, h1, h2,
    sq_nonneg (‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 0 w‖ -
      ‖SmoothCcTensor.toL2 w‖)]

omit [BoundarylessManifold I M] in
private lemma norm_ccTensorToHs_even_iter
    (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (w : SmoothCcTensor g₀ 0 2) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 ((2 : ℝ) * p) w‖ =
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 0
        (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w)‖ := by
  induction p generalizing w with
  | zero =>
      have h : (2 : ℝ) * ((0 : ℕ) : ℝ) = 0 := by norm_num
      rw [h]
      rfl
  | succ p ih =>
      have harg : (2 : ℝ) * ((p + 1 : ℕ) : ℝ) = (2 : ℝ) * p + 2 := by
        push_cast
        ring
      rw [harg,
        ccTensorToHs_add_two_norm_eq_oneMinusConnLap (I := I) (M := M) g₀ 2
          ((2 : ℝ) * p) w,
        ih (oneMinusConnLapSmooth (I := I) g₀ 0 2 w),
        oneMinusConnLapSmoothIter_comp]

omit [BoundarylessManifold I M] in
private lemma norm_ccTensorToHs_odd_iter
    (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (w : SmoothCcTensor g₀ 0 2) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 ((2 : ℝ) * p + 1) w‖ =
      ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 1
        (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w)‖ := by
  induction p generalizing w with
  | zero =>
      have h : (2 : ℝ) * ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
      rw [h]
      rfl
  | succ p ih =>
      have harg : (2 : ℝ) * ((p + 1 : ℕ) : ℝ) + 1 = ((2 : ℝ) * p + 1) + 2 := by
        push_cast
        ring
      rw [harg,
        ccTensorToHs_add_two_norm_eq_oneMinusConnLap (I := I) (M := M) g₀ 2
          ((2 : ℝ) * p + 1) w,
        ih (oneMinusConnLapSmooth (I := I) g₀ 0 2 w),
        oneMinusConnLapSmoothIter_comp]

omit [BoundarylessManifold I M] in
private lemma norm_sq_ccTensorToHs_one_eq_toL2_add_covGrad
    (g₀ : SmoothRiemannianMetric I M) (w : SmoothCcTensor g₀ 0 2) :
    ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 1 w‖ ^ 2 =
      ‖SmoothCcTensor.toL2 w‖ ^ 2 +
        ‖SmoothCcTensor.toL2 (covGrad (I := I) (M := M) g₀ 0 2 w)‖ ^ 2 := by
  classical
  have hterm : ∀ i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g₀ 0 2,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 1 *
          ((Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 1 w).coeff i) ^ 2 =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
            (SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g₀ 0 2 w)) i *
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2)
            (SmoothCcTensor.toL2 w) i := by
    intro i
    rw [Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff,
      tensorL2Coeff_ofCompact_oneMinusConnLapSmooth (I := I) (M := M) g₀
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2) w i]
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_one]
    ring
  have hcross := tensorL2Inner_eq_tsum_l2Coeff_cross
    (I := I) (M := M) (g₀ := g₀)
    (A := oneMinusConnLapSmooth (I := I) g₀ 0 2 w) (B := w)
  have hadd := oneMinusConnLapSmooth_l2Inner_eq_add_covGrad (I := I) (M := M) g₀ 0 2 w w
  have heq : ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 1 w‖ ^ 2 =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2
        (oneMinusConnLapSmooth (I := I) g₀ 0 2 w).toFun w.toFun := by
    rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum, hcross]
    exact tsum_congr hterm
  rw [heq, hadd,
    tensorL2Inner_self_eq_norm_toL2_sq (I := I) (M := M) g₀ 0 2 w,
    tensorL2Inner_self_eq_norm_toL2_sq (I := I) (M := M) g₀ 0 (2 + 1)
      (covGrad (I := I) (M := M) g₀ 0 2 w)]

omit [BoundarylessManifold I M] in
theorem smoothCcToTensorHs_even_norm_eq_toL2_iter (g₀ : SmoothRiemannianMetric I M)
    (p : ℕ) (w : SmoothCcTensor g₀ 0 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 * p : ℕ) : ℝ) w‖ =
      ‖SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w)‖ := by
  classical
  have hEq : smoothCcToTensorHs (I := I) (M := M) g₀ ((2 * p : ℕ) : ℝ) w =
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 ((2 * p : ℕ) : ℝ) w :=
    Tensor.SobolevScale.TensorHs.ext (funext fun _ => rfl)
  rw [hEq]
  have hcast : ((2 * p : ℕ) : ℝ) = (2 : ℝ) * p := by push_cast; ring
  rw [hcast, norm_ccTensorToHs_even_iter (I := I) (M := M) g₀ p w]
  exact norm_ccTensorToHs_zero_eq_toL2 (I := I) (M := M) g₀
    (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w)

omit [BoundarylessManifold I M] in
theorem smoothCcToTensorHs_odd_norm_sq_eq_toL2_iter_add_covGrad
    (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (w : SmoothCcTensor g₀ 0 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((2 * p + 1 : ℕ) : ℝ) w‖ ^ 2 =
      ‖SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w)‖ ^ 2 +
        ‖SmoothCcTensor.toL2 (covGrad (I := I) (M := M) g₀ 0 2
            (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w))‖ ^ 2 := by
  classical
  have hEq : smoothCcToTensorHs (I := I) (M := M) g₀ ((2 * p + 1 : ℕ) : ℝ) w =
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 ((2 * p + 1 : ℕ) : ℝ) w :=
    Tensor.SobolevScale.TensorHs.ext (funext fun _ => rfl)
  rw [hEq]
  have hcast : ((2 * p + 1 : ℕ) : ℝ) = (2 : ℝ) * p + 1 := by push_cast; ring
  rw [hcast, norm_ccTensorToHs_odd_iter (I := I) (M := M) g₀ p w]
  exact norm_sq_ccTensorToHs_one_eq_toL2_add_covGrad (I := I) (M := M) g₀
    (oneMinusConnLapSmoothIter (I := I) g₀ 0 2 p w)

omit [BoundarylessManifold I M] in
theorem smoothCcToTensorHs_add_two_norm_eq_oneMinusConnLap
    (g₀ : SmoothRiemannianMetric I M) (j : ℕ) (w : SmoothCcTensor g₀ 0 2) :
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 2 : ℕ) : ℝ) w‖ =
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
          (oneMinusConnLapSmooth (I := I) g₀ 0 2 w)‖ := by
  classical
  have hEq₁ : smoothCcToTensorHs (I := I) (M := M) g₀ ((j + 2 : ℕ) : ℝ) w =
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 ((j + 2 : ℕ) : ℝ) w :=
    Tensor.SobolevScale.TensorHs.ext (funext fun _ => rfl)
  have hEq₂ : smoothCcToTensorHs (I := I) (M := M) g₀ ((j : ℕ) : ℝ)
        (oneMinusConnLapSmooth (I := I) g₀ 0 2 w) =
      Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 ((j : ℕ) : ℝ)
        (oneMinusConnLapSmooth (I := I) g₀ 0 2 w) :=
    Tensor.SobolevScale.TensorHs.ext (funext fun _ => rfl)
  rw [hEq₁, hEq₂]
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  exact ccTensorToHs_add_two_norm_eq_oneMinusConnLap (I := I) (M := M) g₀ 2 (j : ℝ) w

end Spectral
end Analysis
end DifferentialGeometry

end
