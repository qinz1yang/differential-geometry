module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.AddCircle
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Operator.Scaling
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace AddCircle

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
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
        rw [← LeviCivita_eq_leviCivitaConnection flatMetric,
          laplacian_flatMetric_coe (f := f)
          (hf.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) x]

theorem rawTensorConnLapSmooth_scaleMetric_flatMetric
    (a : ℝ) (ha : 0 < a)
    (S : SmoothCcTensor (scaleMetric a ha flatMetric) 0 0) :
    rawTensorConnLapSmooth (scaleMetric a ha flatMetric) 0 0 S =
      a⁻¹ • parameterDerivativeCcTensor (scaleMetric a ha flatMetric)
        (parameterDerivativeCcTensor (scaleMetric a ha flatMetric) S) := by
  apply SmoothCcTensor.ext
  rw [← TensorRSField.lift_scalar0 (rawTensorConnLapSmooth (scaleMetric a ha flatMetric) 0 0 S).toSection,
    ← TensorRSField.lift_scalar0
      (a⁻¹ • parameterDerivativeCcTensor (scaleMetric a ha flatMetric)
        (parameterDerivativeCcTensor (scaleMetric a ha flatMetric) S)).toSection]
  congr 2
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul]
  change TensorRSField.scalar0 (rawTensorConnLapSmooth _ 0 0 S).toSection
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
          rawTensorConnLapSmooth_scaleMetric_flatMetric, ccTensorToHs_smul])
  exact ContinuousLinearMap.coeFn_injective heq

theorem piLpMap_tensorScaleLaplacian_scaleMetric_flatMetric
    {ι : Type*} (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorScaleLaplacian (g := scaleMetric a ha flatMetric) (r := 0) (s := 0) (n : ℝ)) =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        a⁻¹ • parameterSecondDerivativeHs (scaleMetric a ha flatMetric) n) := by
  rw [tensorScaleLaplacian_scaleMetric_flatMetric]

end AddCircle
