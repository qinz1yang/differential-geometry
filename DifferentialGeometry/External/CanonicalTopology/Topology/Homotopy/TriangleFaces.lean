/- Modified 2026-12 by the DifferentialGeometry project (Apache-2.0 §4(b) change notice): adapted to Lean 4.36.0 and Mathlib v4.36.0;
statements unchanged unless listed; see this package's MODIFICATIONS.md. -/
module

public import DifferentialGeometry.External.CanonicalTopology.Topology.Homotopy.TriangleEdges
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Convex.ConvexSpace.Defs
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

/-! # Exact ordered barycentric faces of the original planar triangle -/

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

/-- The ordered face maps have the same interval parameter as the original
three planar edges, including all their endpoints. -/
theorem simplexTriangleHomeomorph_face (i : Fin 3) (t : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexTriangleHomeomorph (Convexity.StdSimplex.map i.succAbove t)).val =
      planeTriangleEdgeValue i (Convexity.StdSimplex.homeomorphI t) := by
  have ht := t.total_fin_two
  change (⟨(t.weights.mapDomain i.succAbove) 1,
    (t.weights.mapDomain i.succAbove) 2⟩ : ℂ) =
      planeTriangleEdgeValue i ⟨t.weights 1, _⟩
  simp only [Finsupp.mapDomain_fintype, Fin.sum_univ_two,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  fin_cases i <;> apply Complex.ext <;>
    simp [planeTriangleEdgeValue, Fin.succAbove]
  linarith

end DifferentialGeometry.Topology
