module

public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open Set Filter
open scoped Topology ENNReal

namespace ENNReal

theorem le_liminf_of_eventually_le_mul {α : Type*} {l : Filter α} [l.NeBot]
    {a : ℝ≥0∞} {v m : α → ℝ≥0∞} (hm : Tendsto m l (𝓝 1))
    (h : ∀ᶠ s in l, a ≤ m s * v s) : a ≤ liminf v l := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc => ?_
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul]
    exact bot_le
  have hcinv : (1 : ℝ≥0∞) < c⁻¹ := ENNReal.one_lt_inv.mpr hc
  have hctop : c ≠ ⊤ := (hc.trans_le le_top).ne
  have hm' : ∀ᶠ s in l, m s ≤ c⁻¹ :=
    (hm.eventually (Iio_mem_nhds (show (1 : ℝ≥0∞) < c⁻¹ from hcinv))).mono
      fun _ hs => le_of_lt hs
  have h' : ∀ᶠ s in l, a ≤ c⁻¹ * v s :=
    (h.and hm').mono fun _ hs => hs.1.trans (mul_le_mul' hs.2 le_rfl)
  have hlim := Filter.le_liminf_of_le (f := l) (by isBoundedDefault) h'
  rw [ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.mpr hc0)] at hlim
  calc c * a ≤ c * (c⁻¹ * liminf v l) := mul_le_mul' le_rfl hlim
    _ = (c * c⁻¹) * liminf v l := (mul_assoc _ _ _).symm
    _ = 1 * liminf v l := by rw [ENNReal.mul_inv_cancel hc0 hctop]
    _ = liminf v l := one_mul _

end ENNReal
