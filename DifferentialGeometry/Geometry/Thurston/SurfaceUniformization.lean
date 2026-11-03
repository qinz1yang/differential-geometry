module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Defs
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "E2" => EuclideanSpace ℝ (Fin 2)

end DifferentialGeometry.Geometry
