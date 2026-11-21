module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Manifold ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

def closedHalfSpace : Set E := {y : E | 0 ≤ y 0}

def openHalfSpace : Set E := {y : E | 0 < y 0}

def boundaryHyperplane : Set E := {y : E | y 0 = 0}

def interiorHalfSpace (Ω : Set E) : Set E := Ω ∩ openHalfSpace

def IsHalfSpaceRelOpen (Ω : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ Ω = U ∩ closedHalfSpace

def MemWkpHalfSpace (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) : Prop :=
  MemWkp (d := d) k p u (interiorHalfSpace Ω)

def wkpNormHalfSpace (k : ℕ) (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) : ℝ≥0∞ :=
  iteratedWeakSobolevNorm (d := d) k p u (interiorHalfSpace Ω)

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
