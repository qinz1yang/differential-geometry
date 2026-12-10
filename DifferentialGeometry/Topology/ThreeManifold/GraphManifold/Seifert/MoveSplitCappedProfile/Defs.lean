module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Blocks
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PlanarModels
public import DifferentialGeometry.Topology.Manifold.ChartDisk.Construction
public import DifferentialGeometry.Analysis.Calculus.SmoothSign
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Topology.Manifold
  (isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv)

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedProfile

def smoothSign (x : ℝ) : ℝ := 2 * Real.smoothTransition (x + 1 / 2) - 1

def latRadius (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

def seamHeight (x : ℝ) : ℝ := 4 * latRadius x - 2

def hostRadius (l : ℕ) (r : ℝ) : ℝ := if l = 0 then 3 - r / 4 else 4 / (2 + r)

def hostRadiusDeriv (l : ℕ) (r : ℝ) : ℝ := if l = 0 then -(1 / 4) else -4 / (2 + r) ^ 2

def bandHeight (l : ℕ) (x : ℝ) : ℝ := smoothSign x * hostRadius l (seamHeight x)

def bandHeightDeriv (l : ℕ) (x : ℝ) : ℝ :=
  2 * deriv Real.smoothTransition (x + 1 / 2) * hostRadius l (seamHeight x) +
    smoothSign x * (hostRadiusDeriv l (seamHeight x) * (4 * (-x / latRadius x)))

def tubeSlope : ℝ := 1 / 1000

def angleScale (h : ℝ) : ℝ := Real.sqrt (1 + (tubeSlope * h) ^ 2)

def hostTheta (h : ℝ) : ℝ := Real.pi / 2 + Real.arctan (tubeSlope * h)

def stripBump (Y : ℝ) : ℝ := 1 - Real.smoothTransition ((4 * Y ^ 2 - 1) / 3)

def stripWidth (Y : ℝ) : ℝ := Real.sqrt (Y ^ 2 + stripBump Y)

def stripCenter (l : Fin 3) : ℝ := if l.val = 1 then -(1 / 4) else if l.val = 2 then 1 / 4 else 0

def strip (l : Fin 3) (q : ℝ × ℝ) : ℂ :=
  ⟨-(tubeSlope * q.2) * stripWidth q.1 + stripCenter l * stripBump q.1, q.1⟩

def hostChart (l : Fin 3) (w : ℂ) : ℂ :=
  if l.val = 0 then w else (planarCenter 3 l : ℂ) + w⁻¹

def pantsInterior : Set ℂ :=
  {z | ‖z‖ < 3 ∧ 1 / 2 < ‖z - ((3 / 2 : ℝ) : ℂ)‖ ∧ 1 / 2 < ‖z + ((3 / 2 : ℝ) : ℂ)‖}

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedProfile
