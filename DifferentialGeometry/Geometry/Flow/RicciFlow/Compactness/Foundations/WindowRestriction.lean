module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.MetricSlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Restriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals

@[expose] public section

section

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def FlowSequence.timeRestrict (X : FlowSequence.{u}) (D : RealTimeInterval)
    (hcarrier : ∀ i, D.carrier ⊆ (X.interval i).carrier)
    (hregular : ∀ i, D.regular ⊆ (X.interval i).regular) : PointedFlowSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel where
  D := D
  term i := (X.term i).timeRestrict D (hcarrier i) (hregular i)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FlowSequence
open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted

variable (X : FlowSequence.{u})

def reindex (k : ℕ → ℕ) : FlowSequence.{u} where
  interval i := X.interval (k i)
  term i := X.term (k i)

def singletonTime (t : ℝ) (ht : ∀ i, t ∈ (X.interval i).carrier) : PointedFlowSeq Topology.Manifold.ThreeSpaceModel :=
  X.timeRestrict (RealTimeInterval.closed t t le_rfl)
    (fun i s hs => by
      have hst : s = t := le_antisymm hs.2 hs.1
      simpa only [hst] using ht i)
    (fun _ s hs => False.elim (lt_irrefl t (hs.1.trans hs.2)))

variable {X}

def timeRestrictMaps {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (D : RealTimeInterval)
    (hcarrier : ∀ i, D.carrier ⊆ (X.interval i).carrier)
    (hregular : ∀ i, D.regular ⊆ (X.interval i).regular) :
    PointedCGHMaps (X.timeRestrict D hcarrier hregular) P f where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

def singletonTimeMaps {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (t : ℝ) (ht : ∀ i, t ∈ (X.interval i).carrier) :
    PointedCGHMaps (X.singletonTime t ht) P f where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

def reindexMaps {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (X.atTime 0) P f)
    (k : ℕ → ℕ) (hk : StrictMono k) :
    PointedRiemannianConvergenceMaps ((X.reindex (f ∘ k)).atTime 0) P id where
  partialDiffeomorph i := F.partialDiffeomorph (k i)
  source_exhausts := F.source_exhausts.comp_subseq hk
  base_mem i := F.base_mem (k i)
  basepoint_map i := F.basepoint_map (k i)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FlowSequence

end

end
