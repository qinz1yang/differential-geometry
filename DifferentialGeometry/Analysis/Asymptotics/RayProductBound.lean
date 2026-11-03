module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_le_mul_of_product_bounds {q : ℝ → ℝ} {b a C : ℝ}
    (hq : ContinuousOn q (Set.Ico 0 b)) (ha : 0 < a) (hC : 0 < C)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Ico 0 b)
    (hQ : Tendsto (fun n => q (t n)) atTop atTop)
    {cutoff : ℝ} (hcut : cutoff ∈ Set.Ico 0 b)
    (hlower : ∀ n, a ≤ q (t n) * (b - t n) ^ 2)
    (hcone : ∀ s ∈ Set.Ico 0 b, cutoff ≤ s → q s * (b - s) ^ 2 ≤ 2 * C) :
    ∀ᶠ n in atTop, ∀ s ∈ Set.Ico 0 b, s ≤ t n → q s ≤ max 1 (2 * C / a) * q (t n) := by
  have hK0 : IsCompact (q '' {s : ℝ | s ∈ Set.Ico 0 b ∧ s ≤ cutoff}) := by
    have hset : {s : ℝ | s ∈ Set.Ico 0 b ∧ s ≤ cutoff} = Set.Icc 0 cutoff := by
      ext s
      constructor
      · rintro ⟨⟨h0, _⟩, hc⟩
        exact ⟨h0, hc⟩
      · rintro ⟨h0, hc⟩
        exact ⟨⟨h0, hc.trans_lt hcut.2⟩, hc⟩
    rw [hset]
    exact isCompact_Icc.image_of_continuousOn
      (hq.mono (fun s hs => ⟨hs.1, hs.2.trans_lt hcut.2⟩))
  obtain ⟨C₀, hC₀⟩ := hK0.bddAbove
  filter_upwards [hQ.eventually_ge_atTop (max C₀ 0)] with n hn
  intro s hs hst
  have hRpos : 0 ≤ q (t n) := (le_max_right _ _).trans hn
  rcases le_or_gt s cutoff with hsN | hsN
  · have h1 : q s ≤ C₀ := hC₀ ⟨s, ⟨hs, hsN⟩, rfl⟩
    have h2 : C₀ ≤ q (t n) := (le_max_left _ _).trans hn
    calc q s ≤ q (t n) := h1.trans h2
      _ ≤ max 1 (2 * C / a) * q (t n) :=
        le_mul_of_one_le_left hRpos (le_max_left _ _)
  · have hs1 := hcone s hs hsN.le
    have hbs : 0 < b - s := sub_pos.mpr hs.2
    have hbt : b - t n ≤ b - s := sub_le_sub_left hst b
    have hbt0 : 0 < b - t n := sub_pos.mpr (ht n).2
    have hlow := hlower n
    have hsq : (b - t n) ^ 2 ≤ (b - s) ^ 2 :=
      pow_le_pow_left₀ hbt0.le hbt 2
    have hA : q s * (b - t n) ^ 2 ≤ 2 * C := by
      rcases le_or_gt 0 (q s) with hR0 | hR0
      · exact (mul_le_mul_of_nonneg_left hsq hR0).trans hs1
      · exact (mul_nonpos_of_nonpos_of_nonneg hR0.le (sq_nonneg _)).trans
          (mul_nonneg (by norm_num) hC.le)
    have hB : 2 * C ≤ (2 * C / a) *
        (q (t n) * (b - t n) ^ 2) := by
      have hratio : 0 ≤ 2 * C / a :=
        div_nonneg (mul_nonneg (by norm_num) hC.le) ha.le
      calc 2 * C = (2 * C / a) * a :=
            (div_mul_cancel₀ _ (ne_of_gt ha)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow hratio
    have hpos : 0 < (b - t n) ^ 2 := pow_pos hbt0 2
    have hC' : q s ≤ 2 * C / a * q (t n) := by
      have := hA.trans hB
      rw [← mul_assoc] at this
      exact le_of_mul_le_mul_right this hpos
    exact hC'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRpos)

end DifferentialGeometry.Analysis
