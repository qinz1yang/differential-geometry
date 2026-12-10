module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksUnfilled
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.TerminalUnionPrime

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedStage

variable {Q : ConnectedClosedOrientedManifold.{u} 3} (σ : MixedStage Q)

theorem without_solid_isPrime
    (hInc : ∀ k : σ.ProtSeam, ∀ t₀,
      Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t₀))
    (hn : 0 < σ.toTorus.pairing.count) (hns : ∀ i, i ∉ σ.frozen → σ.kind i ≠ 1) :
    IsPrime Q :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.isPrime_of_torusPresentation σ.toTorus (σ.without_solid_ports_incompressible hInc hns)
    (σ.without_solid_indecomposableNoncyclic hInc hn hns)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedStage
