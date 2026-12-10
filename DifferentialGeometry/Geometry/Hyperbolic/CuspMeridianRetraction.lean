module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortMeridianRetractH
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCarrier
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepHeight
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel.Defs
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation

@[expose] public section
section x_descaf_design_110_28

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_28

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime

section Retr

theorem rho_of_not_mem_ext {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)
    (b : ℝ) {x : H.Carrier} (hx : x ∉ extSet T) : rho T b x = x := by
  classical
  rw [rho, dite_eq_right]
  rintro ⟨q, c, h⟩
  exact hx (mem_iUnion.mpr ⟨q, c, h⟩)

end Retr

end DifferentialGeometry.RicciFlow.LongTime
