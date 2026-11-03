module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.AddCircle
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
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

@[expose] public section

section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

local instance AddCircleLaplacian.instNeZeroNatFinrankReal_differentialGeometry : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem scalar0_rawTensorConnLapSmooth_flatMetric
    (S : SmoothCcTensor flatMetric 0 0) (x : ℝ) :
    TensorRSField.scalar0 (rawTensorConnLapSmooth flatMetric 0 0 S).toSection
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
    rawTensorConnLapSmooth flatMetric 0 0 S =
      parameterDerivativeCcTensor flatMetric (parameterDerivativeCcTensor flatMetric S) := by
  apply SmoothCcTensor.ext
  have h : TensorRSField.scalar0 (rawTensorConnLapSmooth flatMetric 0 0 S).toSection =
      TensorRSField.scalar0
        (parameterDerivativeCcTensor flatMetric
          (parameterDerivativeCcTensor flatMetric S)).toSection := by
    funext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact scalar0_rawTensorConnLapSmooth_flatMetric S x
  rw [← TensorRSField.lift_scalar0 (rawTensorConnLapSmooth flatMetric 0 0 S).toSection,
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
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem parameterSecondDerivativeHsPi_eq_of_core
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (hcore : ∀ S : SmoothCcTensor g 0 0,
      parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S) =
        rawTensorConnLapSmooth g 0 0 S) :
    parameterSecondDerivativeHsPi (ι := ι) g n =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorScaleLaplacian (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
          (g := g) (r := 0) (s := 0) (n : ℝ)) := by
  let L := (parameterDerivativeHs g n).comp
    ((tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)).comp
      ((parameterDerivativeHs g (n + 1)).comp
        (tensorHsInclusion (g := g) (r := 0) (s := 0)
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
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

local instance AddCircleLaplacian.instNeZeroNatFinrankReal_differentialGeometry_2 : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem rawTensorConnLapSmooth_eq_principal_add_drift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) :
    rawTensorConnLapSmooth g 0 0 S =
      scalarSmul g 0 0 (laplacianPrincipalCoefficient g)
        (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
      scalarSmul g 0 0 (laplacianDriftCoefficient g)
        (parameterDerivativeCcTensor g S) := by
  apply SmoothCcTensor.ext
  have h : TensorRSField.scalar0 (rawTensorConnLapSmooth g 0 0 S).toSection =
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
  rw [← TensorRSField.lift_scalar0 (rawTensorConnLapSmooth g 0 0 S).toSection,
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
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

local instance AddCircleLaplacian.instNeZeroNatFinrankReal_differentialGeometry_3 : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

private theorem tensorScaleLaplacian_eq_of_scalar_core
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (a b : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hcore : ∀ S : SmoothCcTensor g 0 0,
      rawTensorConnLapSmooth g 0 0 S =
        scalarSmul g 0 0 a (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
          scalarSmul g 0 0 b (parameterDerivativeCcTensor g S)) :
    tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ) =
      (appHs g 0 0 n (scalarCc g a)).comp
        (parameterSecondDerivativeHs g n) +
      (appHs g 0 0 n (scalarCc g b)).comp
        ((parameterDerivativeHs g n).comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))) := by
  let codomainMetric : MetricSpace (TensorHs g 0 0 (n : ℝ)) := inferInstance
  have codomainT2 : T2Space (TensorHs g 0 0 (n : ℝ)) :=
    @instT2SpaceOfR1SpaceOfT0Space _ _
      (@instR1Space _ _
        (@UniformSpace.to_regularSpace _ codomainMetric.toPseudoMetricSpace.toUniformSpace))
      (@MetricSpace.instT0Space _ codomainMetric)
  letI : T2Space (TensorHs g 0 0 (n : ℝ)) := codomainT2
  refine ContinuousLinearMap.coeFn_injective
    ((ccToHsLin_dense g 0 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)).equalizer
      (γ := TensorHs g 0 0 (n : ℝ))
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_)
  funext S
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ccToHsLin_apply]
  have hLap := tensorScaleLaplacian_apply_ccTensorToHs g (n : ℝ) S
  rw [hLap, hcore, ccTensorToHs_add]
  refine congrArg₂ (fun u v : TensorHs g 0 0 (n : ℝ) => u + v) ?_ ?_
  · rw [parameterSecondDerivativeHs_apply_ccTensorToHs,
      appHs_apply_ccTensorToHs, app_scalarCc]
  · rw [tensorHsInclusion_ccTensorToHs, parameterDerivativeHs_apply_ccTensorToHs,
      appHs_apply_ccTensorToHs, app_scalarCc]

local instance piLp_continuousAdd {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    ContinuousAdd (PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ))) where
  continuous_add := by
    change Continuous (fun z : PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) ×
      PiLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) =>
        WithLp.toLp 2 (fun i => z.1 i + z.2 i))
    apply (PiLp.continuous_toLp 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ))).comp
    apply continuous_pi
    intro i
    exact ((PiLp.continuous_apply 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) i).comp
      continuous_fst).add
      ((PiLp.continuous_apply 2 (fun _ : ι => TensorHs g 0 0 (n : ℝ)) i).comp continuous_snd)

private theorem piLpMap_tensorScaleLaplacian_eq_of_scalar_core
    {ι : Type*}
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (a b : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯)
    (hcore : ∀ S : SmoothCcTensor g 0 0,
      rawTensorConnLapSmooth g 0 0 S =
        scalarSmul g 0 0 a (parameterDerivativeCcTensor g (parameterDerivativeCcTensor g S)) +
          scalarSmul g 0 0 b (parameterDerivativeCcTensor g S)) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := g) (r := 0) (s := 0) (n : ℝ)) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => appHs g 0 0 n (scalarCc g a))).comp
        (parameterSecondDerivativeHsPi g n) +
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => appHs g 0 0 n (scalarCc g b))).comp
        ((parameterDerivativeHsPi g n).comp
          (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
            tensorHsInclusion (g := g) (r := 0) (s := 0)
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
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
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
            tensorHsInclusion (g := g) (r := 0) (s := 0)
              (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)))) :=
  piLpMap_tensorScaleLaplacian_eq_of_scalar_core g n _ _
    (rawTensorConnLapSmooth_eq_principal_add_drift g)

end AddCircle
