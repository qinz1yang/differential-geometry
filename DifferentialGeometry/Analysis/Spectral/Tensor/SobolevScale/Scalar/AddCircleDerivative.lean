module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.FunctionalAnalysis.PiLpMap
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative.Defs
public import DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative
public import Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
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

public section

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

theorem parameterTangentSection_apply (z : AddCircle (1 : ℝ)) :
    parameterTangentSection z = parameterTangent z := rfl

theorem parameterTangentCcTensor_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) (α : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 𝓘(ℝ, ℝ) z)
    (w : Fin 0 → TangentSpace 𝓘(ℝ, ℝ) z) :
    (parameterTangentCcTensor g).toSection z α w = α (fun _ => parameterTangent z) := by
  change DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct 0 z (parameterTangent z) α w = _
  rw [DifferentialGeometry.Geometry.TensorField.Algebra.interior_product_apply]
  congr 1
  funext i
  fin_cases i
  rfl

end AddCircle

end

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

theorem scalar0_parameterDerivativeCcTensor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (z : AddCircle (1 : ℝ)) :
    TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection z =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (TensorRSField.scalar0 S.toSection) z (parameterTangent z) := by
  exact scalar0_covectorEvaluationCcTensor_covGrad g parameterTangentSection S z

theorem scalar0_parameterDerivativeCcTensor_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (x : ℝ) :
    TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection (x : AddCircle (1 : ℝ)) =
      deriv (fun t : ℝ => TensorRSField.scalar0 S.toSection (t : AddCircle (1 : ℝ))) x := by
  rw [scalar0_parameterDerivativeCcTensor]
  exact (deriv_comp_coe (TensorRSField.scalar0_smooth S.toSection |>.mdifferentiableAt (by decide))).symm

end AddCircle

end

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

theorem scalar0_parameterDerivativeCcTensor_twice_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) (x : ℝ) :
    TensorRSField.scalar0
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)).toSection
        (x : AddCircle (1 : ℝ)) =
      deriv (deriv (fun t : ℝ => TensorRSField.scalar0 S.toSection (t : AddCircle (1 : ℝ)))) x := by
  rw [scalar0_parameterDerivativeCcTensor_coe]
  congr 1
  funext t
  exact scalar0_parameterDerivativeCcTensor_coe g S t

end AddCircle

end

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale (TensorHs)

theorem parameterDerivativeHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : SmoothCcTensor g 0 0) :
    parameterDerivativeHs g n (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) W) =
      Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g W) := by
  have hcast :
      (TensorHs.castEquiv (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 = (n : ℝ) + ((1 : ℕ) : ℝ)))
        (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) W) =
      Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + ((1 : ℕ) : ℝ)) W := by
    apply TensorHs.ext
    funext i
    simp only [TensorHs.castEquiv_coeff, Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_coeff]
  change (appHs g 1 0 n (parameterTangentCcTensor g))
    ((iterCovGradHs g 0 1 n)
      ((TensorHs.castEquiv (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 = (n : ℝ) + ((1 : ℕ) : ℝ)))
        (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) W))) = _
  rw [hcast, iterCovGradHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs]
  rfl

end AddCircle

end

end

section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral

theorem parameterDerivativeHs_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterDerivativeHs g n).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1)) =
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)).comp
          (parameterDerivativeHs g m) := by
  apply DFunLike.coe_injective
  refine (ccToHsLin_dense g 0 (by positivity :
    (0 : ℝ) ≤ (m : ℝ) + 1)).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_
  funext S
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ccToHsLin_apply]
  rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
    parameterDerivativeHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs]

theorem parameterDerivativeHs_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (u : Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 1)) :
    parameterDerivativeHs g n
        (tensorHsInclusion (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by
          exact_mod_cast Nat.add_le_add_right h 1) u) =
      tensorHsInclusion (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)
        (parameterDerivativeHs g m u) :=
  DFunLike.congr_fun (parameterDerivativeHs_comp_tensorHsInclusion g h) u

end AddCircle

end

section

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

variable {ι : Type*}

@[simp] theorem parameterDerivativeHsPi_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) (i : ι) :
    parameterDerivativeHsPi g n u i = parameterDerivativeHs g n (u i) := rfl

theorem parameterDerivativeHsPi_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : ι → SmoothCcTensor g 0 0) :
    parameterDerivativeHsPi g n
        (WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (W i))) =
      WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (W i))) := by
  apply PiLp.ext
  intro i
  exact parameterDerivativeHs_apply_ccTensorToHs g n (W i)

theorem norm_parameterDerivativeHsPi_le [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ‖parameterDerivativeHsPi (ι := ι) g n‖ ≤ ‖parameterDerivativeHs g n‖ := by
  exact ContinuousLinearMap.norm_piLpMap_le (fun _ : ι => parameterDerivativeHs g n)
    (norm_nonneg _) (fun _ => le_rfl)

theorem parameterSecondDerivativeHsPi_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : ι → SmoothCcTensor g 0 0) :
    parameterSecondDerivativeHsPi g n
        (WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 2) (W i))) =
      WithLp.toLp 2 (fun i => Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g (W i)))) := by
  apply PiLp.ext
  intro i
  simp only [parameterSecondDerivativeHsPi, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.piLpMap_apply, parameterDerivativeHsPi_apply]
  rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs]

theorem parameterDerivativeHsPi_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterDerivativeHsPi (ι := ι) g n).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (m : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right h 1))) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h))).comp
            (parameterDerivativeHsPi g m) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact parameterDerivativeHs_tensorHsInclusion g h (u i)

end AddCircle

end

end

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

theorem parameterSecondDerivativeHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (W : SmoothCcTensor g 0 0) :
    parameterSecondDerivativeHs g n (Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 2) W) =
      Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g W)) := by
  simp only [parameterSecondDerivativeHs, ContinuousLinearMap.comp_apply]
  rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs]

@[simp] theorem parameterSecondDerivativeHsPi_apply {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2))) (i : ι) :
    parameterSecondDerivativeHsPi g n u i = parameterSecondDerivativeHs g n (u i) := rfl

theorem parameterSecondDerivativeHs_comp_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterSecondDerivativeHs g n).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right h 2)) =
      (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)).comp
          (parameterSecondDerivativeHs g m) := by
  apply DFunLike.coe_injective
  refine (ccToHsLin_dense g 0 (by positivity :
    (0 : ℝ) ≤ (m : ℝ) + 2)).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_
  funext S
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ccToHsLin_apply]
  rw [tensorHsInclusion_ccTensorToHs, parameterSecondDerivativeHs_apply_ccTensorToHs,
    parameterSecondDerivativeHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs]

theorem parameterSecondDerivativeHs_tensorHsInclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) (u : Tensor.SobolevScale.TensorHs g 0 0 ((m : ℝ) + 2)) :
    parameterSecondDerivativeHs g n
        (tensorHsInclusion (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by
          exact_mod_cast Nat.add_le_add_right h 2) u) =
      tensorHsInclusion (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h)
        (parameterSecondDerivativeHs g m u) :=
  DFunLike.congr_fun (parameterSecondDerivativeHs_comp_tensorHsInclusion g h) u

theorem parameterSecondDerivativeHsPi_comp_tensorHsInclusion
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n m : ℕ} (h : n ≤ m) :
    (parameterSecondDerivativeHsPi (ι := ι) g n).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 2 ≤ (m : ℝ) + 2 by exact_mod_cast Nat.add_le_add_right h 2))) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast h))).comp
            (parameterSecondDerivativeHsPi g m) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact parameterSecondDerivativeHs_tensorHsInclusion g h (u i)

end AddCircle
