import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SeedTimeArithmeticCXSP

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem seed_endpoint_ratio_tendsto_CXSP {H : ℝ} (hH : 0 < H) {R r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n)
    (hhigh : Tendsto (fun n => R n * r n ^ 2) atTop atTop) :
    Tendsto (fun n => R n / (H * (r n ^ 2)⁻¹)) atTop atTop := by
  have heq : (fun n => R n / (H * (r n ^ 2)⁻¹)) =
      (fun n => (R n * r n ^ 2) / H) := by
    funext n
    field_simp [hH.ne', (hr n).ne']
  rw [heq]
  exact hhigh.atTop_div_const hH

theorem seed_guard_eventually_late_CXSP {nr : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < nr s) (hanti : AntitoneOn nr (Ici 0))
    {t r : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) (B : ℝ) :
    ∀ᶠ n in atTop, nr (t n) ≤ r n → B ≤ t n := by
  let T := max B 0
  have hT : 0 ≤ T := le_max_right _ _
  have hnr : 0 < nr T := hpos T hT
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop (Real.sqrt T / nr T)] with n hn
  intro hguard
  by_contra hnot
  have htB : t n < B := lt_of_not_ge hnot
  have htT : t n ≤ T := htB.le.trans (le_max_left _ _)
  have hrad : nr T ≤ r n := (hanti (ht n) hT htT).trans hguard
  have hlow := mul_le_mul_of_nonneg_right hrad (by positivity : 0 ≤ (n : ℝ) + 1)
  have hu : r n * ((n : ℝ) + 1) ≤ Real.sqrt T :=
    ((le_div_iff₀ (by positivity)).mp (hsmall n)).trans (Real.sqrt_le_sqrt htT)
  have hbig := (div_lt_iff₀ hnr).mp hn
  nlinarith

theorem seed_guard_late_subsequence_or_native_CXSP {nr : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < nr s) (hanti : AntitoneOn nr (Ici 0))
    {t r : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, nr (t (φ n)) ≤ r (φ n)) ∧
      Tendsto (fun n => t (φ n)) atTop atTop) ∨
      ∀ᶠ n in atTop, r n < nr (t n) := by
  by_cases hfreq : ∃ᶠ n in atTop, nr (t n) ≤ r n
  · obtain ⟨φ, hφ, hguard⟩ := extraction_of_frequently_atTop hfreq
    refine Or.inl ⟨φ, hφ, hguard, tendsto_atTop.mpr ?_⟩
    intro B
    filter_upwards [hφ.tendsto_atTop.eventually
      (seed_guard_eventually_late_CXSP hpos hanti ht hsmall B)] with n hn
    exact hn (hguard n)
  · exact Or.inr (by simpa only [not_frequently, not_le] using hfreq)

end DifferentialGeometry.RicciFlow.LongTime
