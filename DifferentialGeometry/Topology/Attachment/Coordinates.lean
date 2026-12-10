module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Simplex.NormedBall

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric
open Convexity.StdSimplex

namespace DifferentialGeometry.Topology.Attachment

def stdSimplexClosedCellHomeomorph (n : ℕ) : coordinateSet ℝ (Fin (n + 1)) ≃ₜ ClosedCell n :=
  (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).symm).trans
    (Homeomorph.setCongr (t := {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1})
      (by ext x; change dist x 0 ≤ 1 ↔ ‖x‖ ≤ 1; rw [dist_zero_right]))

def stdSimplexCellBoundaryHomeomorph (n : ℕ) :
    DifferentialGeometry.Simplex.boundary (Fin (n + 1)) ≃ₜ CellBoundary n :=
  (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).symm).trans
    (Homeomorph.setCongr (t := {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1})
      (by ext x; change dist x 0 = 1 ↔ ‖x‖ = 1; rw [dist_zero_right]))

@[simp]
theorem stdSimplexCellBoundaryHomeomorph_inclusion (n : ℕ)
    (x : DifferentialGeometry.Simplex.boundary (Fin (n + 1))) :
    cellBoundaryInclusion n (stdSimplexCellBoundaryHomeomorph n x) =
      stdSimplexClosedCellHomeomorph n x.val := rfl

end DifferentialGeometry.Topology.Attachment
