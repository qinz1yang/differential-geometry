module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] uliftChartedSpace isManifold_ulift

theorem rawGraphPresentation_of_sphericalSpaceForm_cyclic (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] :
    Nonempty (RawGraphPresentation (NoCuts.carrier G.manifold.ulift.{0, u})) := by
  obtain ⟨R, hR⟩ := exists_rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G
  exact ⟨R⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
