module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

namespace OrientedThreeStage.IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem spatiallyCanonicalBefore_mono_eps {ε ε' C1 C2 q t : ℝ} (hε : ε ≤ ε')
    (hε' : ε' < 1 / 11) : G.SpatiallyCanonicalBefore ε C1 C2 q t →
    G.SpatiallyCanonicalBefore ε' C1 C2 q t := by
  intro hG y t' ht hR
  obtain ⟨W, hW⟩ := hG y t' ht hR
  exact ⟨W.monoEps hε hε', hW.mono_eps hε hε' hε hε'⟩

theorem spatiallyCanonicalOn_mono_eps {ε ε' C1 C2 q t η : ℝ} (hε : ε ≤ ε')
    (hε' : ε' < 1 / 11) : G.SpatiallyCanonicalOn ε C1 C2 q t η →
    G.SpatiallyCanonicalOn ε' C1 C2 q t η := by
  intro hG y t' ha ht hη hs hR
  obtain ⟨W, hW⟩ := hG y t' ha ht hη hs hR
  exact ⟨W.monoEps hε hε', hW.mono_eps hε hε' hε hε'⟩

end OrientedThreeStage.IncomingSlab

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem eventSlabsSpatiallyCanonical_mono_eps {ε ε' C1 C2 q : ℝ}
    {k : Fin (H.eventCount + 1)} (hε : ε ≤ ε') (hε' : ε' < 1 / 11) :
    H.EventSlabsSpatiallyCanonical ε C1 C2 q k → H.EventSlabsSpatiallyCanonical ε' C1 C2 q k :=
  fun hH j hj => (H.toHistory.event j).incoming.spatiallyCanonicalBefore_mono_eps hε hε' (hH j hj)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
