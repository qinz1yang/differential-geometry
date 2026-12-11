module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Exponential.FiniteMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ContinuousDualEquiv E]

local instance gaussBilinNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance gaussBilinNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

end DifferentialGeometry.Geometry.Exponential.FiniteMetric
