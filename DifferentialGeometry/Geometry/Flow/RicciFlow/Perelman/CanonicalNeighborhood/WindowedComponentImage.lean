module

public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalDomain
public import DifferentialGeometry.Topology.Connected.OpenPartialHomeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.image_canonical_domain_eq_connectedComponent_of_isOpen
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hopenU : IsOpen K.domain.carrier) :
    W.embedding '' K.domain.carrier = connectedComponent x := by
  have hh := W.embedding.toOpenPartialHomeomorph.image_eq_connectedComponent_of_isCompact
    K.domain.compact K.domain.connected.isPreconnected hopenU
    (W.canonical_domain_subset_source K hbuffer) (interior_subset K.center_inside)
  change W.embedding '' K.domain.carrier = connectedComponent (W.embedding W.model.basepoint) at hh
  rwa [W.base_map] at hh

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.image_canonical_domain_eq_connectedComponent
    {delta kappa eps C1 C2 : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness delta kappa S x t)
    (K : CanonicalWitness W.model.S eps C1 C2 W.model.basepoint 0)
    (hbuffer : 2 * C1 ≤ modelRadius delta)
    (hwhole : K.domain.carrier = connectedComponent W.model.basepoint) :
    W.embedding '' K.domain.carrier = connectedComponent x := by
  let : LocallyConnectedSpace W.model.M :=
    ChartedSpace.locallyConnectedSpace ThreeSpace W.model.M
  exact W.image_canonical_domain_eq_connectedComponent_of_isOpen K hbuffer
    (hwhole ▸ isOpen_connectedComponent)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
