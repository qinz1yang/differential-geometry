module

public import DifferentialGeometry.Geometry.Comparison.RayAngle
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure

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

theorem _root_.DifferentialGeometry.Geometry.EndRay.eventuallyEqual_refl {E : UniformSpace.Completion W} (a : EndRay E) :
    a.EventuallyEqual a :=
  ⟨a.length, a.length_pos, le_min le_rfl le_rfl, fun _ _ => rfl⟩

protected theorem _root_.DifferentialGeometry.Geometry.EndRay.EventuallyEqual.symm {E : UniformSpace.Completion W} {a b : EndRay E}
    (h : a.EventuallyEqual b) : b.EventuallyEqual a := by
  obtain ⟨d, hd, hlen, heq⟩ := h
  exact ⟨d, hd, by simpa [min_comm] using hlen, fun s hs => (heq s hs).symm⟩

protected theorem _root_.DifferentialGeometry.Geometry.EndRay.EventuallyEqual.trans {E : UniformSpace.Completion W} {a b c : EndRay E}
    (hab : a.EventuallyEqual b) (hbc : b.EventuallyEqual c) : a.EventuallyEqual c := by
  obtain ⟨d, hd, hlen, heq⟩ := hab
  obtain ⟨e, he, helen, heeq⟩ := hbc
  refine ⟨min d e, lt_min hd he,
    le_min ((min_le_left _ _).trans (hlen.trans (min_le_left _ _)))
      ((min_le_right _ _).trans (helen.trans (min_le_right _ _))), ?_⟩
  intro s hs
  exact (heq s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).trans
    (heeq s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)

end EndRay

variable [ChartedSpace RicciFlow.Surgery.Topology.ThreeSpace W] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem FiniteHorn.EndAngles.angle_eq_zero_iff_eventuallyEqual
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} {H : FiniteHorn g} (A : FiniteHorn.EndAngles H)
    (a b : EndRay H.endpoint) : A.angle a b = 0 ↔ a.EventuallyEqual b :=
  Geometry.Comparison.EndAngles.angle_eq_zero_iff_eventuallyEqual a b (A.limit a b)
    (A.monotone a b)

theorem FiniteHorn.EndAngles.classOf_eq_iff_eventuallyEqual
    {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W} {H : FiniteHorn g} (A : FiniteHorn.EndAngles H)
    (a b : EndRay H.endpoint) : A.classOf a = A.classOf b ↔ a.EventuallyEqual b := by
  let := A.metric
  rw [← dist_eq_zero, A.distance, A.angle_eq_zero_iff_eventuallyEqual]

end DifferentialGeometry.Geometry.Neck
