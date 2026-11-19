module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NearlyCuspidalBoundary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutFamilyOfNearlyCuspidalComponents

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_lateCutFamily_of_bufferedCores {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    Nonempty (LateCutFamily F K slices) :=
  exists_lateCutFamily_of_bufferedPersistentCores_and_nearlyCuspidalBoundary F K slices htimes B base
    (eventually_nearlyCuspidalBoundary_of_bufferedPersistentCores slices htimes B base)

end DifferentialGeometry.RicciFlow.LongTime
