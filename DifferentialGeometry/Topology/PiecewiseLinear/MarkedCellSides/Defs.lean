module

public import Mathlib.Analysis.Convex.Segment
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderSplice
public import DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.PLFourSpokeTopology

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def markedRibbon (i : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1

def markedRibbonCore (i : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) \ {0}) ×ˢ Icc (0 : ℝ) 1

def markedAxis : Set ((ℝ × ℝ) × ℝ) := {0} ×ˢ Icc (0 : ℝ) 1

end DifferentialGeometry.Topology.PiecewiseLinear
