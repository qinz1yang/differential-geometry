module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.AddCircle
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Operator.Scaling
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianNorm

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
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs

@[expose] public section

section
section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

private theorem scalar0_rawTensorConnLapSmooth_flatMetric
    (S : SmoothCcTensor flatMetric 0 0) (x : ℝ) :
    TensorRSField.scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth flatMetric 0 0 S).toSection
        (x : AddCircle (1 : ℝ)) =
      TensorRSField.scalar0
        (parameterDerivativeCcTensor flatMetric
          (parameterDerivativeCcTensor flatMetric S)).toSection
        (x : AddCircle (1 : ℝ)) := by
  rw [rawLap_cc_scalar, scalar0_parameterDerivativeCcTensor_twice_coe]
  rw [← laplacian_levi_eq flatMetric (TensorRSField.scalar0_smooth S.toSection)]
  exact laplacian_flatMetric_coe
    ((TensorRSField.scalar0_smooth S.toSection).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) x

theorem rawTensorConnLapSmooth_flatMetric
    (S : SmoothCcTensor flatMetric 0 0) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth flatMetric 0 0 S =
      parameterDerivativeCcTensor flatMetric (parameterDerivativeCcTensor flatMetric S) := by
  apply SmoothCcTensor.ext
  have h : TensorRSField.scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth flatMetric 0 0 S).toSection =
      TensorRSField.scalar0
        (parameterDerivativeCcTensor flatMetric
          (parameterDerivativeCcTensor flatMetric S)).toSection := by
    funext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact scalar0_rawTensorConnLapSmooth_flatMetric S x
  rw [← TensorRSField.lift_scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth flatMetric 0 0 S).toSection,
    ← TensorRSField.lift_scalar0
      (parameterDerivativeCcTensor flatMetric
        (parameterDerivativeCcTensor flatMetric S)).toSection]
  congr 2

end AddCircle

end

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private theorem parameterSecondDerivativeHsPi_eq_of_core
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hcore : ∀ S : SmoothCcTensor g 0 0,
      parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S) =
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S) :
    parameterSecondDerivativeHsPi (ι := ι) g n =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
          (g := g) (r := 0) (s := 0) (n : ℝ)) := by
  let L := (parameterDerivativeHs g n).comp
    ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)).comp
      ((parameterDerivativeHs g (n + 1)).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2 by push_cast; linarith))))
  let R := tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
    (g := g) (r := 0) (s := 0) (n : ℝ)
  have heq : (L : _ → _) = R := (ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ (n : ℝ) + 2)).equalizer L.continuous R.continuous (by
    funext S
    simp only [Function.comp_apply, L, R, ContinuousLinearMap.comp_apply, ccToHsLin_apply]
    rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
      tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
      hcore, tensorScaleLaplacian_apply_ccTensorToHs])
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact congrFun heq (u i)

theorem parameterSecondDerivativeHsPi_flatMetric {ι : Type*} (n : ℕ) :
    parameterSecondDerivativeHsPi (ι := ι) flatMetric n =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
          (g := flatMetric) (r := 0) (s := 0) (n : ℝ)) :=
  parameterSecondDerivativeHsPi_eq_of_core flatMetric n
    (fun S => (rawTensorConnLapSmooth_flatMetric S).symm)

end AddCircle

end

end

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

theorem rawTensorConnLapSmooth_eq_principal_add_drift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S =
      scalarSmul g 0 0 (laplacianPrincipalCoefficient g)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
      scalarSmul g 0 0 (laplacianDriftCoefficient g)
        (parameterDerivativeCcTensor g S) := by
  apply SmoothCcTensor.ext
  have h : TensorRSField.scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection =
      TensorRSField.scalar0
        (scalarSmul g 0 0 (laplacianPrincipalCoefficient g)
          (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
        scalarSmul g 0 0 (laplacianDriftCoefficient g)
          (parameterDerivativeCcTensor g S)).toSection := by
    funext z
    rw [SmoothCcTensor.toSection_add, TensorRSField.scalar0_add, Pi.add_apply,
      scalar0_smul_cc, scalar0_smul_cc]
    rw [rawLap_cc_scalar,
      ← laplacian_levi_eq g (TensorRSField.scalar0_smooth S.toSection)]
    rw [laplacian_eq_principal_add_drift g
      ((TensorRSField.scalar0_smooth S.toSection).contMDiffAt.of_le (by decide : (2 : ℕ∞ω) ≤ ∞))]
    rw [scalar0_parameterDerivativeCcTensor, scalar0_parameterDerivativeCcTensor]
    have hD : TensorRSField.scalar0 (parameterDerivativeCcTensor g S).toSection =
        fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (TensorRSField.scalar0 S.toSection) y
          (parameterTangent y) := funext (scalar0_parameterDerivativeCcTensor g S)
    rw [hD]
    rfl
  rw [← TensorRSField.lift_scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection,
    ← TensorRSField.lift_scalar0
      (scalarSmul g 0 0 (laplacianPrincipalCoefficient g)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
      scalarSmul g 0 0 (laplacianDriftCoefficient g)
        (parameterDerivativeCcTensor g S)).toSection]
  congr 2

end AddCircle

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private theorem tensorScaleLaplacian_eq_of_scalar_core
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (a b : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hcore : ∀ S : SmoothCcTensor g 0 0,
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S =
        scalarSmul g 0 0 a (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
          scalarSmul g 0 0 b (parameterDerivativeCcTensor g S)) :
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) =
      (appHs g 0 0 n (scalarCc g a)).comp
        (parameterSecondDerivativeHs g n) +
      (appHs g 0 0 n (scalarCc g b)).comp
        ((parameterDerivativeHs g n).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))) := by
  let codomainMetric : MetricSpace (Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) := inferInstance
  have codomainT2 : T2Space (Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
    @instT2SpaceOfR1SpaceOfT0Space _ _
      (@instR1Space _ _
        (@UniformSpace.to_regularSpace _ codomainMetric.toPseudoMetricSpace.toUniformSpace))
      (@MetricSpace.instT0Space _ codomainMetric)
  let : T2Space (Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) := codomainT2
  refine ContinuousLinearMap.coeFn_injective
    ((ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)).equalizer
      (γ := Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_)
  funext S
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ccToHsLin_apply]
  have hLap := tensorScaleLaplacian_apply_ccTensorToHs g (n : ℝ) S
  rw [hLap, hcore, TensorHilbert.CovariantJet.ccTensorToHs_add]
  refine congrArg₂ (fun u v : Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ) => u + v) ?_ ?_
  · rw [parameterSecondDerivativeHs_apply_ccTensorToHs,
      appHs_apply_ccTensorToHs, app_scalarCc]
  · rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
      appHs_apply_ccTensorToHs, app_scalarCc]

local instance piLp_continuousAdd {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ContinuousAdd (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))) where
  continuous_add := by
    change Continuous (fun z : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) ×
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) =>
        WithLp.toLp 2 (fun i => z.1 i + z.2 i))
    apply (PiLp.continuous_toLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ))).comp
    apply continuous_pi
    intro i
    exact ((PiLp.continuous_apply 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) i).comp
      continuous_fst).add
      ((PiLp.continuous_apply 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) i).comp continuous_snd)

private theorem piLpMap_tensorScaleLaplacian_eq_of_scalar_core
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (a b : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hcore : ∀ S : SmoothCcTensor g 0 0,
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S =
        scalarSmul g 0 0 a (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
          scalarSmul g 0 0 b (parameterDerivativeCcTensor g S)) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => appHs g 0 0 n (scalarCc g a))).comp
        (parameterSecondDerivativeHsPi g n) +
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => appHs g 0 0 n (scalarCc g b))).comp
        ((parameterDerivativeHsPi g n).comp
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
              (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  have h := congrArg (fun L => L (u i)) (tensorScaleLaplacian_eq_of_scalar_core g n a b hcore)
  exact h

theorem tensorScaleLaplacian_eq_principal_add_drift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) =
      (appHs g 0 0 n (scalarCc g (laplacianPrincipalCoefficient g))).comp
        (parameterSecondDerivativeHs g n) +
      (appHs g 0 0 n (scalarCc g (laplacianDriftCoefficient g))).comp
        ((parameterDerivativeHs g n).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))) :=
  tensorScaleLaplacian_eq_of_scalar_core g n _ _
    (rawTensorConnLapSmooth_eq_principal_add_drift g)

theorem piLpMap_tensorScaleLaplacian_eq_principal_add_drift
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        appHs g 0 0 n (scalarCc g (laplacianPrincipalCoefficient g)))).comp
        (parameterSecondDerivativeHsPi g n) +
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        appHs g 0 0 n (scalarCc g (laplacianDriftCoefficient g)))).comp
        ((parameterDerivativeHsPi g n).comp
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
              (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)))) :=
  piLpMap_tensorScaleLaplacian_eq_of_scalar_core g n _ _
    (rawTensorConnLapSmooth_eq_principal_add_drift g)

end AddCircle

end
end

section
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace AddCircle

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private theorem laplacian_scaleMetric_flatMetric_eq_deriv
    (a : ℝ) (ha : 0 < a) {f : AddCircle (1 : ℝ) → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f) (x : ℝ) :
    laplacian (leviCivitaConnection (scaleMetric a ha flatMetric))
      (scaleMetric a ha flatMetric) f (x : AddCircle (1 : ℝ)) =
      a⁻¹ * deriv (deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) x := by
  have hconn : leviCivitaConnection (scaleMetric a ha flatMetric) = leviCivitaConnection flatMetric := by
    simpa using lcConn_scaleMetric a ha flatMetric
  have hgrad : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      (fun y : AddCircle (1 : ℝ) =>
        Bundle.TotalSpace.mk' ℝ y (gradientFun flatMetric f y))
      (x : AddCircle (1 : ℝ)) :=
    gradientFun_mdiffAt flatMetric hf _
  calc
    laplacian (leviCivitaConnection (scaleMetric a ha flatMetric))
        (scaleMetric a ha flatMetric) f (x : AddCircle (1 : ℝ)) =
        laplacian (leviCivitaConnection flatMetric) (scaleMetric a ha flatMetric)
          f (x : AddCircle (1 : ℝ)) := by rw [hconn]
    _ = a⁻¹ * laplacian (leviCivitaConnection flatMetric) flatMetric f
          (x : AddCircle (1 : ℝ)) :=
        laplacian_scaleMetric a ha (leviCivitaConnection flatMetric) flatMetric hgrad
    _ = a⁻¹ * deriv (deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) x := by
        rw [laplacian_flatMetric_coe (f := f)
          (hf.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) x]

theorem rawTensorConnLapSmooth_scaleMetric_flatMetric
    (a : ℝ) (ha : 0 < a)
    (S : SmoothCcTensor (scaleMetric a ha flatMetric) 0 0) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (scaleMetric a ha flatMetric) 0 0 S =
      a⁻¹ • parameterDerivativeCcTensor (scaleMetric a ha flatMetric)
        (parameterDerivativeCcTensor (scaleMetric a ha flatMetric) S) := by
  apply SmoothCcTensor.ext
  rw [← TensorRSField.lift_scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (scaleMetric a ha flatMetric) 0 0 S).toSection,
    ← TensorRSField.lift_scalar0
      (a⁻¹ • parameterDerivativeCcTensor (scaleMetric a ha flatMetric)
        (parameterDerivativeCcTensor (scaleMetric a ha flatMetric) S)).toSection]
  congr 2
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul]
  change TensorRSField.scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth _ 0 0 S).toSection
    (x : AddCircle (1 : ℝ)) = a⁻¹ * _
  let hf := TensorRSField.scalar0_smooth S.toSection
  rw [rawLap_cc_scalar, scalar0_parameterDerivativeCcTensor_twice_coe]
  rw [← laplacian_levi_eq _ hf]
  exact laplacian_scaleMetric_flatMetric_eq_deriv a ha hf x

theorem tensorScaleLaplacian_scaleMetric_flatMetric
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    tensorScaleLaplacian (g := scaleMetric a ha flatMetric) (r := 0) (s := 0) (n : ℝ) =
      a⁻¹ • parameterSecondDerivativeHs (scaleMetric a ha flatMetric) n := by
  let g := scaleMetric a ha flatMetric
  let L := tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)
  let R := a⁻¹ • parameterSecondDerivativeHs g n
  have heq : (L : _ → _) = R :=
    (ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)).equalizer
      L.continuous R.continuous (by
        funext S
        simp only [Function.comp_apply, L, R, smul_apply, ccToHsLin_apply]
        rw [tensorScaleLaplacian_apply_ccTensorToHs,
          parameterSecondDerivativeHs_apply_ccTensorToHs,
          rawTensorConnLapSmooth_scaleMetric_flatMetric, Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs_smul])
  exact ContinuousLinearMap.coeFn_injective heq

theorem piLpMap_tensorScaleLaplacian_scaleMetric_flatMetric
    {ι : Type*} (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := scaleMetric a ha flatMetric) (r := 0) (s := 0) (n : ℝ)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        a⁻¹ • parameterSecondDerivativeHs (scaleMetric a ha flatMetric) n) := by
  rw [tensorScaleLaplacian_scaleMetric_flatMetric]

end AddCircle

end
end

section
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem rawTensorConnLapSmooth_scalarCc_const (g : SmoothRiemannianMetric I M) (c : ℝ) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 (scalarCc g ⟨fun _ => c, contMDiff_const⟩) = 0 := by
  let zeta : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => c, contMDiff_const⟩
  let S := scalarCc g zeta
  change DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S = 0
  have h : TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (0 : SmoothCcTensor g 0 0).toSection := by
    funext x
    rw [rawLap_cc_scalar,
      ← laplacian_levi_eq g (TensorRSField.scalar0_smooth S.toSection)]
    rw [show TensorRSField.scalar0 S.toSection = (fun _ => c) from scalar0_scalarCc g zeta]
    rw [laplacian_const, SmoothCcTensor.toSection_zero, TensorRSField.scalar0_zero]
    rfl
  apply SmoothCcTensor.ext
  rw [← TensorRSField.lift_scalar0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection,
    ← TensorRSField.lift_scalar0 (0 : SmoothCcTensor g 0 0).toSection]
  simp only [h]

omit [BoundarylessManifold I M] in
theorem tensorScaleLaplacian_ccTensorToHs_scalarCc_const
    (g : SmoothRiemannianMetric I M) (m c : ℝ) :
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) m
      (TensorHilbert.CovariantJet.ccTensorToHs g 0 (m + 2) (scalarCc g ⟨fun _ => c, contMDiff_const⟩)) = 0 := by
  rw [tensorScaleLaplacian_apply_ccTensorToHs, rawTensorConnLapSmooth_scalarCc_const,
    ← ccToHsLin_apply]
  exact map_zero _

end DifferentialGeometry.Analysis.Spectral
end
end

section
noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product

theorem exists_norm_ccTensorToHs_add_two_le_add_parameterDerivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 0,
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 2) S‖ ≤
        C * (‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S)‖) := by
  let A := appHs g 0 0 n (scalarCc g (laplacianPrincipalCoefficient g))
  let B := appHs g 0 0 n (scalarCc g (laplacianDriftCoefficient g))
  let D := parameterDerivativeHs g n
  refine ⟨1 + ‖A‖ * ‖D‖ + ‖B‖, by positivity, ?_⟩
  intro S
  have hD : ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S))‖ ≤
      ‖D‖ * ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S)‖ := by
    have hh := (parameterDerivativeHs g n).le_opNorm
      (TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S))
    rw [parameterDerivativeHs_apply_ccTensorToHs] at hh
    exact hh
  have hB : ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (parameterDerivativeCcTensor g S)‖ ≤
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S)‖ :=
    TensorHilbert.CovariantJet.ccToHs_norm_mono g 0 (by linarith) _
  have hmul (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (W : SmoothCcTensor g 0 0) :
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (scalarSmul g 0 0 a W)‖ ≤
        ‖appHs g 0 0 n (scalarCc g a)‖ * ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) W‖ := by
    have hh := (appHs g 0 0 n (scalarCc g a)).le_opNorm
      (TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) W)
    rw [appHs_apply_ccTensorToHs, app_scalarCc] at hh
    exact hh
  have hsub (U V : SmoothCcTensor g 0 0) :
      TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (U - V) = TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) U - TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) V :=
    (ccToHsLin g 0 (n : ℝ)).map_sub U V
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 2) S‖ =
        ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (oneMinusConnLapSmooth g 0 0 S)‖ := by
      exact ccTensorToHs_add_two_norm_eq_oneMinusConnLap g 0 (n : ℝ) S
    _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S‖ +
        ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S)‖ := by
      rw [oneMinusConnLapSmooth, hsub]
      exact norm_sub_le _ _
    _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S‖ +
        (‖A‖ * (‖D‖ * ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S)‖) +
          ‖B‖ * ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S)‖) := by
      rw [add_le_add_iff_left]
      rw [rawTensorConnLapSmooth_eq_principal_add_drift, TensorHilbert.CovariantJet.ccTensorToHs_add]
      exact (norm_add_le _ _).trans (add_le_add
        ((hmul _ _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg A)))
        ((hmul _ _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg B))))
    _ ≤ _ := by
      nlinarith [norm_nonneg (TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S),
        norm_nonneg (TensorHilbert.CovariantJet.ccTensorToHs g 0 ((n : ℝ) + 1) (parameterDerivativeCcTensor g S)),
        mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg D))
          (norm_nonneg (TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S)),
        mul_nonneg (norm_nonneg B) (norm_nonneg (TensorHilbert.CovariantJet.ccTensorToHs g 0 (n : ℝ) S))]

theorem exists_norm_ccTensorToHs_two_le_add_parameterDerivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 0,
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 2 S‖ ≤
        C * (‖TensorHilbert.CovariantJet.ccTensorToHs g 0 0 S‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (parameterDerivativeCcTensor g S)‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_ccTensorToHs_add_two_le_add_parameterDerivative g 0
  refine ⟨C, hC, fun S => ?_⟩
  have hn {a b : ℝ} (h : a = b) (W : SmoothCcTensor g 0 0) :
      ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 a W‖ = ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 b W‖ :=
    congrArg (fun t : ℝ => ‖TensorHilbert.CovariantJet.ccTensorToHs g 0 t W‖) h
  have h := hbound S
  rw [hn (show ((0 : ℕ) : ℝ) + 2 = 2 by norm_num),
    hn (show ((0 : ℕ) : ℝ) = 0 by norm_num),
    hn (show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num)] at h
  exact h

end AddCircle

end
end
