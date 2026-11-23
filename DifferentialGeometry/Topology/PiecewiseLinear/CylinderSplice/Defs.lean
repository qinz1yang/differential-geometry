module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def spliceSquare : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

def spliceCylinder : Set ((ℝ × ℝ) × ℝ) := spliceSquare ×ˢ Icc (0 : ℝ) 1

def spliceSquareBoundary : Set (ℝ × ℝ) :=
  {p ∈ spliceSquare | p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1}

def SpliceRel (p q : (ℝ × ℝ) × ℝ) : Prop :=
  p = q ∨ (p.2 = 0 ∧ q.2 = 1 ∧ q.1 = p.1.swap) ∨ (p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1.swap)

def crossingArcX : Set (ℝ × ℝ) := {p ∈ spliceSquare | p.1 = 0}

def crossingArcY : Set (ℝ × ℝ) := {p ∈ spliceSquare | p.2 = 0}

def spliceArcPos : Set (ℝ × ℝ) := {p ∈ spliceSquare | p.1 - p.2 = 1}

def spliceArcNeg : Set (ℝ × ℝ) := {p ∈ spliceSquare | p.1 - p.2 = -1}

def crossingSheetX : Set ((ℝ × ℝ) × ℝ) := crossingArcX ×ˢ Icc (0 : ℝ) 1

def crossingSheetY : Set ((ℝ × ℝ) × ℝ) := crossingArcY ×ˢ Icc (0 : ℝ) 1

def crossingFigure : Set ((ℝ × ℝ) × ℝ) := (crossingArcX ∪ crossingArcY) ×ˢ Icc (0 : ℝ) 1

def spliceSheetPos : Set ((ℝ × ℝ) × ℝ) := spliceArcPos ×ˢ Icc (0 : ℝ) 1

def spliceSheetNeg : Set ((ℝ × ℝ) × ℝ) := spliceArcNeg ×ˢ Icc (0 : ℝ) 1

def spliceFigure : Set ((ℝ × ℝ) × ℝ) := (spliceArcPos ∪ spliceArcNeg) ×ˢ Icc (0 : ℝ) 1

def spliceCore : Set ((ℝ × ℝ) × ℝ) := ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1

def spliceEnds : Set (ℝ × ℝ) := {(0, 1), (0, -1), (1, 0), (-1, 0)}

end DifferentialGeometry.Topology.PiecewiseLinear
