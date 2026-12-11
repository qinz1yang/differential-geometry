module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.LeftRight

public section

set_option autoImplicit false

open Set Filter

open scoped Topology

namespace DifferentialGeometry.Topology.Continuous

theorem continuousOn_of_cube_and_sqrt_bounds
    {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hf : ∀ a, 0 < a → 0 ≤ f a)
    (hk : ∀ a, 0 < a → ContinuousAt (Function.uncurry k) (a, a))
    (hkdiag : ∀ a, 0 < a → k a a = 1)
    (hlower : ∀ a b, 0 < a → a ≤ b → f a ≤ (k a b) ^ 2 * f b)
    (hupper : ∀ a b, 0 < a → a ≤ b → a ^ 3 * f b ≤ b ^ 3 * f a) :
    ContinuousOn f (Ioi 0) := by
  intro a ha
  change 0 < a at ha
  by_cases hfa0 : f a = 0
  · have hzero : ∀ t, 0 < t → f t = 0 := by
      intro t ht
      rcases le_total a t with hat | hta
      · have hu := hupper a t ha hat
        rw [hfa0] at hu
        exact le_antisymm (by nlinarith [hu, pow_pos ha 3]) (hf t ht)
      · have hl := hlower t a ht hta
        exact le_antisymm (by simpa [hfa0] using hl) (hf t ht)
    exact continuousWithinAt_const.congr (fun t ht => hzero t ht) hfa0
  · have hfapos : 0 < f a := lt_of_le_of_ne (hf a ha) (Ne.symm hfa0)
    have hk_at := hk a ha
    have hleftK : ContinuousAt (fun t : ℝ => k t a) a := by
      have hpair : ContinuousAt (fun t : ℝ => (t, a)) a :=
        continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun t : ℝ => (t, a)) hk_at hpair
    have hrightK : ContinuousAt (fun t : ℝ => k a t) a := by
      have hpair : ContinuousAt (fun t : ℝ => (a, t)) a :=
        continuousAt_const.prodMk continuousAt_id
      exact ContinuousAt.comp (f := fun t : ℝ => (a, t)) hk_at hpair
    have hk_sq_pos : ∀ t, 0 < t → a ≤ t → 0 < (k a t) ^ 2 := by
      intro t ht hat
      have hle := hlower a t ha hat
      have hne : k a t ≠ 0 := by
        intro hzero
        have hle0 : f a ≤ 0 := by simpa [hzero] using hle
        exact (not_le.mpr hfapos) hle0
      exact sq_pos_of_ne_zero hne
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_iff_continuous_left_right.mpr
    constructor
    · have hlo : ContinuousAt (fun t : ℝ => t ^ 3 * f a / a ^ 3) a := by
        fun_prop
      have hhi : ContinuousAt (fun t : ℝ => (k t a) ^ 2 * f a) a :=
        (hleftK.pow 2).mul continuousAt_const
      have hloValue : a ^ 3 * f a / a ^ 3 = f a := by
        field_simp [ha.ne']
      have hhiValue : (k a a) ^ 2 * f a = f a := by
        rw [hkdiag a ha]
        norm_num
      have hloLim : Tendsto (fun t : ℝ => t ^ 3 * f a / a ^ 3)
          (𝓝[≤] a) (𝓝 (f a)) := by
        simpa only [ContinuousWithinAt, hloValue] using
          (hlo.continuousWithinAt : ContinuousWithinAt
            (fun t : ℝ => t ^ 3 * f a / a ^ 3) (Iic a) a)
      have hhiLim : Tendsto (fun t : ℝ => (k t a) ^ 2 * f a)
          (𝓝[≤] a) (𝓝 (f a)) := by
        simpa only [ContinuousWithinAt, hhiValue] using
          (hhi.continuousWithinAt : ContinuousWithinAt
            (fun t : ℝ => (k t a) ^ 2 * f a) (Iic a) a)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hloLim hhiLim
      · filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with t hta ht
        apply (div_le_iff₀ (pow_pos ha 3)).mpr
        simpa only [mul_comm] using hupper t a ht hta
      · filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds ha)] with t hta ht
        exact hlower t a ht hta
    · have hlo : ContinuousAt (fun t : ℝ => f a / (k a t) ^ 2) a := by
        apply continuousAt_const.div (hrightK.pow 2)
        simp [hkdiag a ha]
      have hhi : ContinuousAt (fun t : ℝ => t ^ 3 * f a / a ^ 3) a := by
        fun_prop
      have hloValue : f a / (k a a) ^ 2 = f a := by
        rw [hkdiag a ha]
        norm_num
      have hhiValue : a ^ 3 * f a / a ^ 3 = f a := by
        field_simp [ha.ne']
      have hloLim : Tendsto (fun t : ℝ => f a / (k a t) ^ 2)
          (𝓝[≥] a) (𝓝 (f a)) := by
        simpa only [ContinuousWithinAt, hloValue] using
          (hlo.continuousWithinAt : ContinuousWithinAt
            (fun t : ℝ => f a / (k a t) ^ 2) (Ici a) a)
      have hhiLim : Tendsto (fun t : ℝ => t ^ 3 * f a / a ^ 3)
          (𝓝[≥] a) (𝓝 (f a)) := by
        simpa only [ContinuousWithinAt, hhiValue] using
          (hhi.continuousWithinAt : ContinuousWithinAt
            (fun t : ℝ => t ^ 3 * f a / a ^ 3) (Ici a) a)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hloLim hhiLim
      · filter_upwards [self_mem_nhdsWithin] with t hat
        apply (div_le_iff₀ (hk_sq_pos t (ha.trans_le hat) hat)).mpr
        simpa only [mul_comm] using hlower a t ha hat
      · filter_upwards [self_mem_nhdsWithin] with t hat
        apply (le_div_iff₀ (pow_pos ha 3)).mpr
        simpa only [mul_comm] using hupper a t ha hat

end DifferentialGeometry.Topology.Continuous
