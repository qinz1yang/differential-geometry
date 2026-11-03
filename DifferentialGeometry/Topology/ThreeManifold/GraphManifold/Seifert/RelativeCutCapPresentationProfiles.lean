module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationModels
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem relativeCapHyperbolicProfile {C D : CompactCarrier.{u}}
    {U : TopologicalSpace.Opens C.Carrier} {V : TopologicalSpace.Opens D.Carrier}
    (e : C.pieceInterior U ≃ₘ⟮C.model, D.model⟯ D.pieceInterior V)
    (g : D.InteriorGeometry V)
    (hg : letI := Manifold.interiorChartedSpace D.model ∞ (M := D.pieceInterior V)
      letI := Manifold.interiorIsManifold D.model ∞ (M := D.pieceInterior V)
      g.model = .hyperbolic) :
    ∃ h : C.InteriorGeometry U,
      letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior U)
      letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior U)
      h.model = .hyperbolic :=
  ⟨transportInteriorGeometry e g, (relativeCapTransportInteriorGeometry_model e g).trans hg⟩

end DifferentialGeometry.Topology.ThreeManifold.Seifert
