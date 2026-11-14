module

public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.PeripheralInjective
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PeripheralReduction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem peripheral_injective_ambient (H : FiniteVolumeHyperbolicModel.{u})
    (T : HyperbolicTruncation H) (q : Fin T.count) (y : Topology.Torus) :
    Function.Injective (FundamentalGroup.map
      (T.inclusion.comp (T.boundary.boundaryMap q)) y) :=
  torus_injective (T.cusp q) (T.cuspMap q) (T.cuspEmbedding q).contMDiff
    (T.cuspEmbedding q).isEmbedding.injective (T.cuspIsometry q)
    (T.inclusion.comp (T.boundary.boundaryMap q))
    (fun x => (T.cusp_zero q x).symm) y

theorem hperi {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (j : ℕ) :
    ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Topology.Torus),
      Function.Injective (FundamentalGroup.map ((L.truncation j i).boundary.boundaryMap q) y) :=
  hperi_of_ambient L j fun _ q y => peripheral_injective_ambient _ _ q y

end DifferentialGeometry.RicciFlow.LongTime
