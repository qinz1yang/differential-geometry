module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransitionInstance
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.CategoryTheory.FinCategory.Basic
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Connected.Separation
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NoetherianSpace
import all Mathlib.Topology.Separation.CompletelyRegular
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.Manifold.ClosedOriented
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

open DifferentialGeometry.Topology

theorem nonempty_connectedComponents_sphereStage :
    Nonempty (ConnectedComponents sphereThreeStage.toClosedOrientedManifold.Carrier) :=
  ⟨ConnectedComponents.mk (⟨EuclideanSpace.single 0 1, by simp⟩ : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3)⟩

end DifferentialGeometry.Topology.ThreeManifold.Surgery

namespace DifferentialGeometry.Topology

universe u

variable {M Q : ClosedOrientedManifold.{u} 3}

end DifferentialGeometry.Topology
