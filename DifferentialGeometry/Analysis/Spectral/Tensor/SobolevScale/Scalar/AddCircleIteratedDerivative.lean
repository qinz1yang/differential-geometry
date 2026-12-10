module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleFiniteRegularity
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

def iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) : (k : ℕ) →
      Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (iteratedParameterDerivativeHs g n k).comp
      ((parameterDerivativeHs g (n + k)).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by push_cast; linarith :
            ((n + k : ℕ) : ℝ) + 1 ≤ ((n + (k + 1) : ℕ) : ℝ))))

@[simp] theorem iteratedParameterDerivativeHs_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    iteratedParameterDerivativeHs g n 0 = ContinuousLinearMap.id ℝ _ := rfl

theorem iteratedParameterDerivativeHs_succ_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 ((n + (k + 1) : ℕ) : ℝ)) :
    iteratedParameterDerivativeHs g n (k + 1) u =
      iteratedParameterDerivativeHs g n k
        (parameterDerivativeHs g (n + k)
          (tensorHsInclusion (by push_cast; linarith :
            ((n + k : ℕ) : ℝ) + 1 ≤ ((n + (k + 1) : ℕ) : ℝ)) u)) := rfl

theorem iteratedParameterDerivativeHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (S : SmoothCcTensor g 0 0) :
    iteratedParameterDerivativeHs g n k (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n + k : ℕ) : ℝ) S) =
      Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) ((parameterDerivativeCcTensor g)^[k] S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
      simp only [iteratedParameterDerivativeHs_succ_apply,
        tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
        ih, Function.iterate_succ_apply]

theorem iteratedParameterDerivativeHs_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (k : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 ((m + k : ℕ) : ℝ)) :
    iteratedParameterDerivativeHs g n k
        (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right h k :
          ((n + k : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ)) u) =
      tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
        (iteratedParameterDerivativeHs g m k u) := by
  let L := (iteratedParameterDerivativeHs g n k).comp
    (tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by exact_mod_cast Nat.add_le_add_right h k :
        ((n + k : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ)))
  let R := (tensorHsInclusion (g := g) (r := 0) (s := 0)
    (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))).comp
      (iteratedParameterDerivativeHs g m k)
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ ((m + k : ℕ) : ℝ))).equalizer
      L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs])
  exact congrFun heq u

theorem parameterDerivativeHs_iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 ((n + (k + 1) : ℕ) : ℝ)) :
    parameterDerivativeHs g n
        (tensorHsInclusion (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))
          (iteratedParameterDerivativeHs g (n + 1) k
            (tensorHsInclusion (by push_cast; linarith :
              ((n + 1 + k : ℕ) : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ)) u))) =
      iteratedParameterDerivativeHs g n (k + 1) u := by
  let L := (parameterDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))).comp
        ((iteratedParameterDerivativeHs g (n + 1) k).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 1 + k : ℕ) : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ)))))
  let R := iteratedParameterDerivativeHs g n (k + 1)
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ))).equalizer L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs,
          parameterDerivativeHs_apply_ccTensorToHs, Function.iterate_succ_apply'])
  exact congrFun heq u

theorem parameterSecondDerivativeHs_iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 ((n + (k + 2) : ℕ) : ℝ)) :
    parameterSecondDerivativeHs g n
        (tensorHsInclusion (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
          (iteratedParameterDerivativeHs g (n + 2) k
            (tensorHsInclusion (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + (k + 2) : ℕ) : ℝ)) u))) =
      iteratedParameterDerivativeHs g n (k + 2) u := by
  let L := (parameterSecondDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
        ((iteratedParameterDerivativeHs g (n + 2) k).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + (k + 2) : ℕ) : ℝ)))))
  let R := iteratedParameterDerivativeHs g n (k + 2)
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + (k + 2) : ℕ) : ℝ))).equalizer L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs,
          parameterSecondDerivativeHs_apply_ccTensorToHs, Function.iterate_succ_apply'])
  exact congrFun heq u

theorem scalarH1ToContinuous_iteratedParameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 ((n + k : ℕ) : ℝ)) :
    (fun x : ℝ => scalarH1ToContinuous g
      (tensorHsInclusion (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
        (iteratedParameterDerivativeHs g n k u)) (x : AddCircle (1 : ℝ))) =
      iteratedDeriv k (fun x : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast (show 1 ≤ n + k by omega) :
          (1 : ℝ) ≤ ((n + k : ℕ) : ℝ)) u) (x : AddCircle (1 : ℝ))) := by
  induction k with
  | zero =>
      simp only [iteratedDeriv_zero, iteratedParameterDerivativeHs_zero,
        ContinuousLinearMap.id_apply]
  | succ k ih =>
      let U := tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by push_cast; linarith :
          ((n + k : ℕ) : ℝ) + 1 ≤ ((n + (k + 1) : ℕ) : ℝ)) u
      let v := parameterDerivativeHs g (n + k) U
      have hder := deriv_scalarH1ToContinuous g (show 1 ≤ n + k by omega) U
      have hrec := ih v
      rw [iteratedDeriv_succ']
      rw [show (fun x : ℝ => scalarH1ToContinuous g
          (tensorHsInclusion (by exact_mod_cast (show 1 ≤ n + (k + 1) by omega) :
            (1 : ℝ) ≤ ((n + (k + 1) : ℕ) : ℝ)) u) (x : AddCircle (1 : ℝ))) =
          (fun x : ℝ => scalarH1ToContinuous g
            (tensorHsInclusion (by
              have hn0 : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_nonneg _
              linarith : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) + 1) U)
              (x : AddCircle (1 : ℝ))) by
            simp only [U, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply]]
      rw [hder]
      exact hrec

end AddCircle

end

noncomputable section
open scoped Manifold ContDiff
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

theorem iteratedParameterDerivativeHs_parameterSecondDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n k : ℕ)
    (u : Tensor.SobolevScale.TensorHs g 0 0 (((n + k : ℕ) : ℝ) + 2)) :
    iteratedParameterDerivativeHs g n k (parameterSecondDerivativeHs g (n + k) u) =
      parameterSecondDerivativeHs g n
        (tensorHsInclusion (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
          (iteratedParameterDerivativeHs g (n + 2) k
            (tensorHsInclusion (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) + 2) u))) := by
  let L := (iteratedParameterDerivativeHs g n k).comp
    (parameterSecondDerivativeHs g (n + k))
  let R := (parameterSecondDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (by push_cast; rfl : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))).comp
        ((iteratedParameterDerivativeHs g (n + 2) k).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by push_cast; linarith :
              ((n + 2 + k : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) + 2))))
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) + 2)).equalizer L.continuous R.continuous (by
        funext S
        simp only [L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ccToHsLin_apply, tensorHsInclusion_ccTensorToHs,
          iteratedParameterDerivativeHs_apply_ccTensorToHs,
          parameterSecondDerivativeHs_apply_ccTensorToHs]
        apply congrArg (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ))
        calc
          _ = (parameterDerivativeCcTensor g)^[k + 2] S := by
            simp only [Function.iterate_succ_apply]
          _ = _ := by simp only [Function.iterate_succ_apply']
    )
  exact congrFun heq u

end AddCircle
end
