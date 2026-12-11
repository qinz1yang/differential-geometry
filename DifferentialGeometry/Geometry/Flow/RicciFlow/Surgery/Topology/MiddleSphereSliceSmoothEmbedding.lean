module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceEmbedding.Defs
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Manifold.Embedding.Smoothness
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

public section

set_option autoImplicit false

noncomputable section

open Set Topology Manifold Function Filter
open scoped Manifold ContDiff

namespace Manifold

end Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem isSmoothEmbedding_middleSphereSlice :
    IsSmoothEmbedding (𝓡 2) ((𝓡 2).prod (𝓡∂ 1)) ∞ middleSphereSlice := by
  exact DifferentialGeometry.Geometry.Manifold.isSmoothEmbedding_prodMk_of_isInteriorPoint (n := 2) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
    (a := -2) (b := 2) (c := middleLevel)
    (Icc_isInteriorPoint_interior ⟨by norm_num [middleLevel], by norm_num [middleLevel]⟩)

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : DifferentialGeometry.Topology.ThreeManifold.TubeSystem M)

variable [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.TubeSystem.isSmoothEmbedding_tube_middleSphereSlice_of_isSmoothEmbedding_tube (a : T.Index)
    (hsm : IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (T.tube a)) :
    IsSmoothEmbedding (𝓡 2) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => T.tube a (middleSphereSlice y)) :=
  IsSmoothEmbedding.comp (I := 𝓡 2) (J := (𝓡 2).prod (𝓡∂ 1)) (J' := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (f := middleSphereSlice) (g := fun z => T.tube a z) hsm isSmoothEmbedding_middleSphereSlice
    (by decide)

end TubeSystem

end DifferentialGeometry.RicciFlow.Surgery.Topology
