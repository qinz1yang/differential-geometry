module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersionInputs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis
