module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Geometry

universe u
variable {W : Type u} [MetricSpace W]

namespace EndRay

variable {E : UniformSpace.Completion W}

theorem eventuallyEqual_refl (a : EndRay E) :
    a.EventuallyEqual a :=
  ⟨a.length, a.length_pos, le_min le_rfl le_rfl, fun _ _ => rfl⟩

protected theorem EventuallyEqual.symm {a b : EndRay E}
    (h : a.EventuallyEqual b) : b.EventuallyEqual a := by
  obtain ⟨d, hd, hlen, heq⟩ := h
  exact ⟨d, hd, by simpa [min_comm] using hlen, fun s hs => (heq s hs).symm⟩

protected theorem EventuallyEqual.trans {a b c : EndRay E}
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

end DifferentialGeometry.Geometry
