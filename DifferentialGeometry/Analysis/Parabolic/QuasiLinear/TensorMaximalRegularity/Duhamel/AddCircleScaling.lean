module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleLaplacianScaling
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem maximalRegularityDuhamelVectorMap_timeDeriv_eq_scaled_parameterSecondDerivative
    {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 < c) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (u₀ : PiLp 2 (fun _ : ι =>
      TensorHs (scaleMetric c⁻¹ (inv_pos.mpr hc) AddCircle.flatMetric) 0 0 ((n : ℝ) + 2)))
    (F : timeL2 (PiLp 2 (fun _ : ι =>
      TensorHs (scaleMetric c⁻¹ (inv_pos.mpr hc) AddCircle.flatMetric) 0 0 (n : ℝ))) T) :
    timeH1.timeDeriv _ T (maximalRegularityDuhamelVectorMap hT u₀ F) =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        c • AddCircle.parameterSecondDerivativeHs
          (scaleMetric c⁻¹ (inv_pos.mpr hc) AddCircle.flatMetric) n)).compLpL 2
        (timeMeasure T) (maximalRegularityDuhamelVectorField hT u₀ F) + F := by
  simpa only [AddCircle.piLpMap_tensorScaleLaplacian_scaleMetric_flatMetric, inv_inv]
    using maximalRegularityDuhamelVectorMap_timeDeriv_eq hT
      (tensorResolventL2_isCompactOperator
        (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ))
        (scaleMetric c⁻¹ (inv_pos.mpr hc) AddCircle.flatMetric) 0 0) u₀ F

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
