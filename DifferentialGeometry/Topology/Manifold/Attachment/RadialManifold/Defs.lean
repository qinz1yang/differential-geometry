module

public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialCap
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold IsManifold TopologicalSpace Function
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold.Attachment

abbrev RadialManifold.E3 := EuclideanSpace ℝ (Fin 3)
def RadialManifold.radialBall (L B : ℝ) : Opens RadialManifold.E3 :=
  ⟨{x | ‖x‖ < L + B}, isOpen_lt continuous_norm continuous_const⟩
abbrev RadialManifold.CapAdjunction {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :=
  AdjunctionSpace (radialCapBoundary hL) (retainedBoundary hB)

@[reducible] def radialCapAttachmentChartedSpace {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    ChartedSpace RadialManifold.E3 (RadialManifold.CapAdjunction hL hB) :=
  chartedSpaceOfHomeomorph (M := RadialManifold.radialBall L B) (radialCapAttachmentHomeomorph hL hB : RadialManifold.CapAdjunction hL hB ≃ₜ RadialManifold.radialBall L B)

def radialCapAttachmentDiffeomorph {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    letI := radialCapAttachmentChartedSpace hL hB
    RadialManifold.CapAdjunction hL hB ≃ₘ⟮𝓡 3, 𝓡 3⟯ RadialManifold.radialBall L B := by
  let := radialCapAttachmentChartedSpace hL hB
  let e : RadialManifold.CapAdjunction hL hB ≃ₜ RadialManifold.radialBall L B := radialCapAttachmentHomeomorph hL hB
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e (𝓡 3) ∞
      contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph e (𝓡 3) ∞ }

end DifferentialGeometry.Topology.Manifold.Attachment
