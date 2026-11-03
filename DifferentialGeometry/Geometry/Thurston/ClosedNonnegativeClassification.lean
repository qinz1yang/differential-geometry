module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedralProfile
public import DifferentialGeometry.Topology.Covering.Basic
public import DifferentialGeometry.Topology.Morse.NormalForm.Local

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.SphericalProduct
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]







end DifferentialGeometry.Geometry
