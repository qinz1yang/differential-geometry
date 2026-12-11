module

public import DifferentialGeometry.Geometry.Comparison.Ends.EventuallyEqual
public import DifferentialGeometry.Geometry.Comparison.RayAngle
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u
variable {W : Type u} [MetricSpace W]

namespace EndRay

def _root_.DifferentialGeometry.Geometry.EndRay.restrict {E : UniformSpace.Completion W} (a : EndRay E)
    (d : ℝ) (hd : 0 < d) (hda : d ≤ a.length) : EndRay E where
  length := d
  length_pos := hd
  point := a.point
  radial s hs := a.radial s ⟨hs.1, hs.2.trans hda⟩
  minimizing s hs t ht := a.minimizing s ⟨hs.1, hs.2.trans hda⟩
    t ⟨ht.1, ht.2.trans hda⟩

theorem _root_.DifferentialGeometry.Geometry.EndRay.restrict_eventuallyEqual {E : UniformSpace.Completion W} (a : EndRay E)
    (d : ℝ) (hd : 0 < d) (hda : d ≤ a.length) :
    (a.restrict d hd hda).EventuallyEqual a :=
  ⟨d, hd, le_min le_rfl hda, fun _ _ => rfl⟩

end EndRay

variable [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

theorem angle_eq_zero_iff_eventuallyEqual
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} (A : FiniteHorn.EndAngles H)
    (a b : EndRay H.endpoint) : A.angle a b = 0 ↔ a.EventuallyEqual b :=
  DifferentialGeometry.Geometry.Comparison.angle_eq_zero_iff_eventuallyEqual a b (A.limit a b)
    (A.monotone a b)

theorem classOf_eq_iff_eventuallyEqual
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : FiniteHorn g} (A : FiniteHorn.EndAngles H)
    (a b : EndRay H.endpoint) : A.classOf a = A.classOf b ↔ a.EventuallyEqual b := by
  let := A.metric
  rw [← dist_eq_zero, A.distance, A.angle_eq_zero_iff_eventuallyEqual]

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles
