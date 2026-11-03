module

public import DifferentialGeometry.Geometry.Coordinates.SphereEquator
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

def discToClosedHemisphere (b : Bool) (z : UnitDisc.{0}) : SphereTwo :=
  let w := if b then z.down.val else star z.down.val
  let h := if b then ‖z.down.val‖ ^ 2 - 1 else 1 - ‖z.down.val‖ ^ 2
  sphereOfPlaneHeight (Real.sqrt (2 - ‖z.down.val‖ ^ 2) • w) h (by
    have hb : ‖z.down.val‖ ^ 2 ≤ 1 := z.down.property
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith : 0 ≤ 2 - ‖z.down.val‖ ^ 2)]
    dsimp only [w, h]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, norm_star] <;> ring)

theorem discToClosedHemisphere_plane (b : Bool) (z : UnitDisc.{0}) :
    spherePlane (discToClosedHemisphere b z) =
      Real.sqrt (2 - ‖z.down.val‖ ^ 2) • (if b then z.down.val else star z.down.val) := by
  unfold discToClosedHemisphere
  exact spherePlane_ofPlaneHeight _ _ _

theorem discToClosedHemisphere_height (b : Bool) (z : UnitDisc.{0}) :
    sphereHeight (discToClosedHemisphere b z) =
      if b then ‖z.down.val‖ ^ 2 - 1 else 1 - ‖z.down.val‖ ^ 2 := by
  unfold discToClosedHemisphere
  exact sphereHeight_ofPlaneHeight _ _ _

end DifferentialGeometry.Geometry
