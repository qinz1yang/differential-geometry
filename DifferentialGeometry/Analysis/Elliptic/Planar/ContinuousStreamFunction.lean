module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Analysis.Integration.Convolution.Estimates
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

end DifferentialGeometry.Analysis
