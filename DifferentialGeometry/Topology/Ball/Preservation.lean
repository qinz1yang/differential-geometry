module

public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

set_option autoImplicit false

open Metric Set

namespace MapsTo

theorem ball_of_eqOn_sphere {E : Type*} [SeminormedAddCommGroup E] {D : E → E}
    (hinj : Function.Injective D) (hfix : EqOn D id (sphere 0 1))
    (hball : D '' closedBall 0 1 = closedBall 0 1) :
    Set.MapsTo D (ball 0 1) (ball 0 1) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx ⊢
  have hle : ‖D x‖ ≤ 1 := by
    have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx.le
    have hmem : D x ∈ D '' closedBall (0 : E) 1 := ⟨x, hx', rfl⟩
    rw [hball] at hmem
    exact mem_closedBall_zero_iff.mp hmem
  refine lt_of_le_of_ne hle fun h1 => ?_
  have hs : D x ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr h1
  have h2 : D (D x) = D x := hfix hs
  have h3 : D x = x := hinj h2
  rw [h3] at h1
  exact (ne_of_lt hx) h1

end MapsTo
