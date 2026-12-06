module

public import DifferentialGeometry.Geometry.Exponential.Flat.TorusClosedGeodesic

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology Set Function DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ContinuousMap
namespace DifferentialGeometry.Geometry.FlatSurface

theorem cb_cast {X : Type*} [TopologicalSpace X] {p m z : X} (hz : z = p) (β₀ : Path p m)
    (g : FundamentalGroup X m) (y : FundamentalGroup X z)
    (hy : FundamentalGroup.mapOfEq (ContinuousMap.id X) hz.symm
      (fundamentalGroupChangeBasepoint β₀ g) = y) :
    fundamentalGroupChangeBasepoint (β₀.cast hz rfl) g = y := by
  subst hz
  rw [← hy]
  change fundamentalGroupChangeBasepoint β₀ g =
    FundamentalGroup.mapOfEq (ContinuousMap.id X) (rfl : (ContinuousMap.id X) z = z)
      (fundamentalGroupChangeBasepoint β₀ g)
  generalize fundamentalGroupChangeBasepoint β₀ g = c
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  obtain ⟨c⟩ := c
  induction c using Path.Homotopic.Quotient.ind with
  | mk p => rfl

end DifferentialGeometry.Geometry.FlatSurface
