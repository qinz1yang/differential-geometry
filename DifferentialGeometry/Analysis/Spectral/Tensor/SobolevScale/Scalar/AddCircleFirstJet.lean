module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {ι : Type*}

def firstJetHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι ⊕ ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ⊕ ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => match j with
      | .inl i =>
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).comp
              (PiLp.proj 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) i)
      | .inr i =>
          (parameterDerivativeHs g n).comp
            (PiLp.proj 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) i))

@[simp] theorem firstJetHs_inl
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) (i : ι) :
    firstJetHs g n u (.inl i) =
      tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) (u i) := rfl

@[simp] theorem firstJetHs_inr
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) (i : ι) :
    firstJetHs g n u (.inr i) = parameterDerivativeHs g n (u i) := rfl

theorem firstJetHs_injective
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Function.Injective (firstJetHs (ι := ι) g n) := by
  intro u v huv
  apply PiLp.ext
  intro i
  exact tensorHsInclusion_injective (show (n : ℝ) ≤ (n : ℝ) + 1 by exact le_add_of_nonneg_right zero_le_one)
    (congrArg (fun w => w (.inl i)) huv)

theorem firstJetHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (S : ι → SmoothCcTensor g 0 0) :
    firstJetHs g n (WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (S i))) =
      WithLp.toLp 2 (fun j => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (Sum.elim S (fun i => parameterDerivativeCcTensor g (S i)) j)) := by
  apply PiLp.ext
  intro j
  cases j with
  | inl i =>
    change tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by exact le_add_of_nonneg_right zero_le_one)
      (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (S i)) = Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (S i)
    rw [tensorHsInclusion_ccTensorToHs]
  | inr i => exact parameterDerivativeHs_apply_ccTensorToHs g n (S i)

theorem firstJetHs_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) {n m : ℕ} (h : n ≤ m) :
    (firstJetHs (ι := ι) g n).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1))) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι ⊕ ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h))).comp
            (firstJetHs g m) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro j
  cases j with
  | inl i =>
    apply Tensor.SobolevScale.TensorHs.ext
    rfl
  | inr i => exact parameterDerivativeHs_tensorHsInclusion g h (u i)

end AddCircle
