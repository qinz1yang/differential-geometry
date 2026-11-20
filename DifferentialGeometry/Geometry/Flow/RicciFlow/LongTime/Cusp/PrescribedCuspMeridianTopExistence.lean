module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.LoopTheoremExterior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PrescribedCuspMeridianTopOfCompressibleSeam
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortMeridianMain

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_primitive_meridian_top
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count) (x : Torus)
    (hcomp : ¬ Function.Injective (FundamentalGroup.map
      ((L.decomposition j C).reconstructionAtlas.torusInPrime (L.decomposition j C).reconstruction s) x)) :
    Nonempty (PrescribedCuspMeridianTop L.cores) :=
  exists_prescribedCuspMeridianTop_of_loop_and_short_geodesic K L j hj C s x hcomp
    (hloop L j hj) (hshort L j hj) hpersist

end DifferentialGeometry.RicciFlow.LongTime
