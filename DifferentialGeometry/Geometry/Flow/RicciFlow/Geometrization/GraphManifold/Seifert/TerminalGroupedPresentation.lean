module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TerminalGroupedPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert.TerminalUnionPrime

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology (componentCarrier)
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

namespace RelativeGroupedPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3} {σ : Seifert.MixedStage Q}
  (B : Seifert.RelativeGroupedPresentation σ)
  (hInc : ∀ k : σ.ProtSeam, ∀ t,
    Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t))
  (hp : σ.prot.Nonempty)

include B hInc hp in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeGroupedPresentation.isPrime : IsPrime Q :=
  isPrime_of_torusPresentation B.base (B.ports_incompressible hInc)
    (B.vertex_indecomposableNoncyclic hInc hp)

end RelativeGroupedPresentation

theorem relativeTerminal_isPrime
    (Q : ConnectedClosedOrientedManifold.{u} 3) (σ : Seifert.MixedStage Q) (ht : σ.IsTerminal)
    (hp : σ.prot.Nonempty)
    (hInc : ∀ k : σ.ProtSeam, ∀ t,
      Function.Injective (FundamentalGroup.map (σ.toTorus.seamTorus k.val) t)) : IsPrime Q := by
  obtain ⟨B⟩ := σ.relativeTerminal_exists_groupedPresentation hInc ht hp
  exact B.isPrime hInc hp

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
