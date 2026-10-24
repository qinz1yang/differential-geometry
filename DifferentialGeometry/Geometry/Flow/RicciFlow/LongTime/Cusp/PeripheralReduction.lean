import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem peripheral_injective_of_ambient {H : FiniteVolumeHyperbolicModel.{u}}
    (T : HyperbolicTruncation H) (q : Fin T.count) (y : Torus)
    (h : Function.Injective (FundamentalGroup.map
      (T.inclusion.comp (T.boundary.boundaryMap q)) y)) :
    Function.Injective (FundamentalGroup.map (T.boundary.boundaryMap q) y) := by
  intro a b hab
  apply h
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp, Function.comp_apply, Function.comp_apply, hab]

theorem hperi_of_ambient {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : LateCutFamily F K slices) (j : ℕ)
    (hamb : ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      Function.Injective (FundamentalGroup.map
        ((L.truncation j i).inclusion.comp ((L.truncation j i).boundary.boundaryMap q)) y)) :
    ∀ (i : Fin L.cores.count) (q : Fin (L.truncation j i).count) (y : Torus),
      Function.Injective (FundamentalGroup.map ((L.truncation j i).boundary.boundaryMap q) y) :=
  fun i q y => peripheral_injective_of_ambient _ q y (hamb i q y)

end DifferentialGeometry.RicciFlow.LongTime
