module

public import Mathlib.Topology.Bases
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismHopfInvariance
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismQuotientAction
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm.QuaternionCircleBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Quaternion
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceForm
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

attribute [local instance] uliftChartedSpace isManifold_ulift finrank_real_complex_fact'

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

namespace DifferentialGeometry.Geometry.Thurston

noncomputable def prismHopfRawPresentation (n : ℕ) [NeZero n] :
    Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (spaceForm n).manifold) :=
  Geometrization.GraphPresentation.RawGraphPresentation.ofClosedCircleFibration (spaceForm n).manifold
    (prismHopfCircleFibration n)

universe u

theorem prismHopfRawPresentation_ulift (n : ℕ) [NeZero n] :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
      ((spaceForm n).manifold.ulift.{0, u}))) :=
  nonempty_rawGraphPresentation_transport_universe
    (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      (spaceForm n).manifold.toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation.{0, u}
      (spaceForm n).manifold.toClosedOrientedManifold)
    ⟨prismHopfRawPresentation n⟩

end DifferentialGeometry.Geometry.Thurston
