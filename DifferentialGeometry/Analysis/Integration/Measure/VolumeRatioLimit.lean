module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

theorem tendsto_volume_zero_of_small_rescaled_balls
    {ι : Type*} {l : Filter ι}
    (V : ι → ℝ → ℝ) (Q : ι → ℝ) {n : ℕ}
    (hV : ∀ i r, 0 ≤ V i r)
    (hratio : ∀ i R r, 0 < r → r ≤ R →
      V i R / R ^ n ≤ V i r / r ^ n)
    (hsmall : ∀ eps : ℝ, 0 < eps → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ i in l,
        V i (A / Real.sqrt (Q i)) ≤
          eps * (A / Real.sqrt (Q i)) ^ n)
    (hQ : Tendsto Q l atTop) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun i => V i D) l (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [Eventually.of_forall (fun i => hV i D)] with i hi
    exact hb.trans_le hi
  · intro b hb
    have hDpow : 0 < D ^ n := pow_pos hD n
    obtain ⟨A, hA, hsmallA⟩ := hsmall (b / (2 * D ^ n))
      (div_pos hb (mul_pos two_pos hDpow))
    have hrzero : Tendsto (fun i => A / Real.sqrt (Q i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hQ)
    filter_upwards [hsmallA, hQ.eventually_gt_atTop 0,
      hrzero.eventually_lt_const hD] with i hi hQpos hrD
    have hr : 0 < A / Real.sqrt (Q i) := div_pos hA (Real.sqrt_pos.mpr hQpos)
    have hrpow : 0 < (A / Real.sqrt (Q i)) ^ n := pow_pos hr n
    have hratio_i := hratio i D (A / Real.sqrt (Q i)) hr hrD.le
    have hsmall_div :
        V i (A / Real.sqrt (Q i)) / (A / Real.sqrt (Q i)) ^ n ≤
          b / (2 * D ^ n) :=
      (div_le_iff₀ hrpow).mpr hi
    calc
      V i D ≤ (V i (A / Real.sqrt (Q i)) /
          (A / Real.sqrt (Q i)) ^ n) * D ^ n :=
        (div_le_iff₀ hDpow).mp hratio_i
      _ ≤ (b / (2 * D ^ n)) * D ^ n :=
        mul_le_mul_of_nonneg_right hsmall_div hDpow.le
      _ = b / 2 := by
        field_simp [hDpow.ne']
      _ < b := by linarith

end
