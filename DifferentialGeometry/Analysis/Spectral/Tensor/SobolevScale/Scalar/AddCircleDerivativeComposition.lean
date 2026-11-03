module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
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

@[expose] public section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem parameterDerivativeHs_comp_parameterSecondDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    (parameterDerivativeHs g n).comp
        ((tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)).comp
            (parameterSecondDerivativeHs g (n + 1))) =
      (parameterSecondDerivativeHs g n).comp
        ((tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) by norm_num)).comp
            ((parameterDerivativeHs g (n + 2)).comp
              (tensorHsInclusion (g := g) (r := 0) (s := 0)
                (show ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by
                  push_cast
                  linarith)))) := by
  refine ContinuousLinearMap.coeFn_injective
    ((ccToHsLin_dense g 0 (by positivity :
      (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 2)).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_)
  funext S
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ccToHsLin_apply,
    parameterSecondDerivativeHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs,
    parameterDerivativeHs_apply_ccTensorToHs]

theorem parameterDerivativeHs_parameterSecondDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ)
    (u : TensorHs g 0 0 (((n + 1 : ℕ) : ℝ) + 2)) :
    parameterDerivativeHs g n
        (tensorHsInclusion (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)
          (parameterSecondDerivativeHs g (n + 1) u)) =
      parameterSecondDerivativeHs g n
        (tensorHsInclusion (show (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) by norm_num)
          (parameterDerivativeHs g (n + 2)
            (tensorHsInclusion
              (show ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by
                push_cast
                linarith) u))) :=
  DFunLike.congr_fun (parameterDerivativeHs_comp_parameterSecondDerivativeHs g n) u

theorem parameterDerivativeHsPi_comp_parameterSecondDerivativeHsPi
    {ι : Type*} (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    (parameterDerivativeHsPi (ι := ι) g n).comp
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num))).comp
              (parameterSecondDerivativeHsPi g (n + 1))) =
      (parameterSecondDerivativeHsPi g n).comp
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) by norm_num))).comp
              ((parameterDerivativeHsPi g (n + 2)).comp
                (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
                  tensorHsInclusion (g := g) (r := 0) (s := 0)
                    (show ((n + 2 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by
                      push_cast
                      linarith))))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  exact parameterDerivativeHs_parameterSecondDerivativeHs g n (u i)

end AddCircle
