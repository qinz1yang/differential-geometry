module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.FundamentalGroup.CirclePowerDegree
public import DifferentialGeometry.Topology.FundamentalGroup.TorusHomeomorphMatrixCoherence
public import DifferentialGeometry.Topology.FundamentalGroup.TorusSlope
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

noncomputable section
open Multiplicative
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Torus

open Multiplicative
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

end DifferentialGeometry.Geometry.Torus

namespace DifferentialGeometry.Geometry.Torus

open Multiplicative
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

end DifferentialGeometry.Geometry.Torus

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Torus

open Multiplicative
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

end DifferentialGeometry.Geometry.Torus

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ElementaryPresentation

end ElementaryPresentation

namespace PrimitiveSlope

end PrimitiveSlope

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry

open Multiplicative
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology

theorem circlePowerMap_eq_zpow (k : ℤ) : circlePowerMap k = ContinuousMap.id Circle ^ k := by
  ext z
  simp [circlePowerMap]

end DifferentialGeometry.Topology
