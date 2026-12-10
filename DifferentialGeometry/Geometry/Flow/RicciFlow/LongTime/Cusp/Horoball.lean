module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.PeripheralInjective
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hperi_of_ambient {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (j : ℕ)
    (hamb : ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      Function.Injective (FundamentalGroup.map
        ((L.truncation j i).inclusion.comp ((L.truncation j i).boundary.boundaryMap q)) y)) :
    ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      Function.Injective (FundamentalGroup.map ((L.truncation j i).boundary.boundaryMap q) y) :=
  fun i q y => injective_inner_of_composite _ _ _ (hamb i q y)

theorem hperi {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (j : ℕ) :
    ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Topology.Torus),
      Function.Injective (FundamentalGroup.map ((L.truncation j i).boundary.boundaryMap q) y) :=
  hperi_of_ambient L j fun _ q y => HyperbolicTruncation.injective_fundamentalGroup_map_inclusion_comp_boundaryMap _ _ q y

end DifferentialGeometry.RicciFlow.LongTime
