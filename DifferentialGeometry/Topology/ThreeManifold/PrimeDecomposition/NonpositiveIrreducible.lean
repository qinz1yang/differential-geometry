module

public import DifferentialGeometry.Geometry.Comparison.Hadamard.CoveringMap
public import DifferentialGeometry.Topology.ThreeManifold.PrimeCovering

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem isIrreducible_of_nonpos_curvature (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier)
    (hc : DifferentialGeometry.RiemannianMetricComplete g)
    (hR : ∀ (x : P.Carrier) (v Y : TangentSpace (𝓡 3) x),
      g.inner x (riemannOp (leviCivitaConnection (I := 𝓡 3) g)
        (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := 𝓡 3) g) x v Y Y) v ≤ 0) :
    ThreeManifold.IsIrreducible P := by
  obtain ⟨p, hp, hsurj, hlocal⟩ :=
    DifferentialGeometry.Geometry.exists_isCoveringMap_of_nonpos_curvature P g hc hR
  exact isIrreducible_of_isCoveringMap P hp hsurj hlocal

end DifferentialGeometry.Topology.ThreeManifold
