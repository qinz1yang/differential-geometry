module

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.DiscCoreSurfaceSoulTypes
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.DiscCoreTypes
public import DifferentialGeometry.Geometry.Collapse.ZeroModel.TwistedZeroModels
@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped ContDiff Topology Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

open DifferentialGeometry.Topology DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

universe u uEB uHB uB uF uV uEN uHN uN

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T2" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

local instance ballChartsBd : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothBd : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

end DifferentialGeometry.Geometry.Collapse.ZeroModel
