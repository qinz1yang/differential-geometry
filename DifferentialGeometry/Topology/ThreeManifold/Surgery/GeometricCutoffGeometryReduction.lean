module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CapPersistence
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCapInstance
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

end MetricCutCapEvent

namespace GeometricCutoffRecord

end GeometricCutoffRecord

theorem standardNeckCutCap_one_retained_side :
    (∀ z : Sphere 2, standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∈
        standardNeckCutCap.retainedCore) ↔
      ¬ (∀ z : Sphere 2,
        standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈
          standardNeckCutCap.retainedCore) := by
  constructor
  · intro h
    exact absurd (h Topology.SphericalCapping.sphereNorth)
      (standardNeckCutCap_coreBoundarySphere_true_not_mem_retainedCore Topology.SphericalCapping.sphereNorth)
  · intro h
    exact absurd (fun z =>
      standardNeckCutCap_coreBoundarySphere_false_mem_retainedCore z) h

namespace GeometricCutoffGeometryFrontier

end GeometricCutoffGeometryFrontier

end DifferentialGeometry.RicciFlow.Surgery.Topology
