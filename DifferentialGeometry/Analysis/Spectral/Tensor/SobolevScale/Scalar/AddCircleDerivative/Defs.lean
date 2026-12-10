module

public import DifferentialGeometry.Analysis.FunctionalAnalysis.PiLpMap
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
public import DifferentialGeometry.Topology.Manifold.AddCircle.ParameterDerivative
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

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

@[expose] public section

section

noncomputable section
open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

def parameterTangentSection :
    ContMDiffSection 𝓘(ℝ, ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ, ℝ) : AddCircle (1 : ℝ) → Type _) where
  toFun := parameterTangent
  contMDiff_toFun := contMDiff_parameterTangent

def parameterTangentCcTensor (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    SmoothCcTensor g 1 0 :=
  covectorEvaluationCcTensor g parameterTangentSection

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
open DifferentialGeometry.Geometry.Connection.CovariantGradient

def parameterDerivativeCcTensor
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (S : SmoothCcTensor g 0 0) : SmoothCcTensor g 0 0 :=
  DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply g 1 0 (parameterTangentCcTensor g) (covGrad g 0 0 S)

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

def parameterDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    TensorHs g 0 0 ((n : ℝ) + 1) →L[ℝ] TensorHs g 0 0 (n : ℝ) :=
  (appHs g 1 0 n (parameterTangentCcTensor g)).comp
    ((iterCovGradHs g 0 1 n).comp
      (TensorHs.castEquiv (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 = (n : ℝ) + ((1 : ℕ) : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap)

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

variable {ι : Type*}

def parameterDerivativeHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
  ContinuousLinearMap.piLpMap 2 (fun _ => parameterDerivativeHs g n)

def parameterSecondDerivativeHsPi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2)) →L[ℝ]
      PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ)) :=
  (parameterDerivativeHsPi g n).comp
    ((ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
        (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num))).comp
      ((parameterDerivativeHsPi g (n + 1)).comp
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
            (show ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2 by push_cast; linarith)))))

end AddCircle

end

end

noncomputable section

open scoped Manifold ContDiff

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

def parameterSecondDerivativeHs
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 2) →L[ℝ] Tensor.SobolevScale.TensorHs g 0 0 (n : ℝ) :=
  (parameterDerivativeHs g n).comp
    ((Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
      (show (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) by norm_num)).comp
      ((parameterDerivativeHs g (n + 1)).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (g := g) (r := 0) (s := 0)
          (show ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 2 by push_cast; linarith))))

end AddCircle

end

end
