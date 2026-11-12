module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

set_option autoImplicit false

open Set Function Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem notMem_tsupport_of_invariant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : H →L[ℝ] H) (hP : ∀ y, P (P y) = P y) (f : H → ℝ) (hf : ∀ y, f (P y) = f y) {z : H}
    (hz : z ∉ tsupport f) : P z ∉ tsupport f := by
  rw [notMem_tsupport_iff_eventuallyEq] at hz ⊢
  have hcont : Continuous fun w : H => w + (z - P z) := continuous_id.add continuous_const
  have hmap : Tendsto (fun w : H => w + (z - P z)) (𝓝 (P z)) (𝓝 z) := by
    have h := hcont.tendsto (P z)
    simp only [add_sub_cancel] at h
    exact h
  filter_upwards [hmap.eventually hz] with w hw
  have hd : P (z - P z) = 0 := by rw [map_sub, hP, sub_self]
  have h1 : f w = f (w + (z - P z)) := by
    rw [← hf w, ← hf (w + (z - P z)), map_add, hd, add_zero]
  rw [h1]
  exact hw

end DifferentialGeometry.Topology
