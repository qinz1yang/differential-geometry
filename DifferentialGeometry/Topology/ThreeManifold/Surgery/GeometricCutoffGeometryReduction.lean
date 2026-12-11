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
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

namespace MetricCutCapEvent

end MetricCutCapEvent

namespace GeometricCutoffRecord

end GeometricCutoffRecord

theorem standardNeckCutCap_one_retained_side :
    (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, StandardNeckCutCapInstance.standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∈
        StandardNeckCutCapInstance.standardNeckCutCap.retainedCore) ↔
      ¬ (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
        StandardNeckCutCapInstance.standardNeckCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈
          StandardNeckCutCapInstance.standardNeckCutCap.retainedCore) := by
  constructor
  · intro h
    exact absurd (h Topology.SphericalCapping.sphereNorth)
      (StandardNeckCutCapInstance.standardNeckCutCap_coreBoundarySphere_true_not_mem_retainedCore Topology.SphericalCapping.sphereNorth)
  · intro h
    exact absurd (fun z =>
      StandardNeckCutCapInstance.standardNeckCutCap_coreBoundarySphere_false_mem_retainedCore z) h

namespace GeometricCutoffGeometryFrontier

end GeometricCutoffGeometryFrontier

end DifferentialGeometry.Topology.ThreeManifold.Surgery
