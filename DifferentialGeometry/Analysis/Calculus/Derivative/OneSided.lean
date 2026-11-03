module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace HasDerivAt

theorem nonneg_of_eventually_le_left {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ y in 𝓝 x, y ≤ x → f y ≤ f x) : 0 ≤ f' := by
  have hloc : IsLocalMaxOn f (Iic x) x := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyI
    exact hy hyI
  have hcone : (-1 : ℝ) ∈ posTangentConeAt (Iic x) x := by
    apply mem_posTangentConeAt_of_segment_subset
    intro r hr
    have h := segment_subset_uIcc x (x + -1) hr
    rw [Set.mem_uIcc] at h
    rw [mem_Iic]
    rcases h with h | h <;> linarith [h.1, h.2]
  have h' := hloc.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt hcone
  have h'' : -f' ≤ 0 := by simpa using h'
  linarith

end HasDerivAt
