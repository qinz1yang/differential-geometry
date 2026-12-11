module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CapPersistence
public import DifferentialGeometry.Geometry.Neck.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Neck.PrecisionMonotonicity
public import DifferentialGeometry.Analysis.ParameterSelection.ReciprocalScale
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

theorem twoBallCutCap_retainedBoundary_true (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    twoBallCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∉ twoBallCutCap.retainedCore :=
  twoBallCutCap.capDiscarded_coreBoundarySphere_not_mem_retainedCore (PUnit.unit, true)
    twoBallCutCap_capDiscarded z

theorem twoBallCutCap_retainedBoundary_false (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    twoBallCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈ twoBallCutCap.retainedCore :=
  twoBallCutCap.capRetained_coreBoundarySphere_mem_retainedCore (PUnit.unit, false)
    twoBallCutCap_capRetained z

theorem twoBallCutCap_one_retained_side :
    (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, twoBallCutCap.tubes.coreBoundarySphere (PUnit.unit, true) z ∈
        twoBallCutCap.retainedCore) ↔
      ¬ (∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, twoBallCutCap.tubes.coreBoundarySphere (PUnit.unit, false) z ∈
        twoBallCutCap.retainedCore) :=
  ⟨fun h => absurd h (fun h' => twoBallCutCap_retainedBoundary_true Topology.SphericalCapping.sphereNorth (h' Topology.SphericalCapping.sphereNorth)),
    fun h => absurd (fun z => twoBallCutCap_retainedBoundary_false z) h⟩

namespace GeometricCutoffScaleFrontier

end GeometricCutoffScaleFrontier

end DifferentialGeometry.Topology.ThreeManifold.Surgery
