module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace MeasureTheory

theorem measure_ball_lower_bound_of_le_radius {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (B : X → ℝ → Set X) (P : X → ℝ → Prop)
    (hB : ∀ p {r r'}, r ≤ r' → B p r ⊆ B p r')
    (hP : ∀ p {r r'}, 0 < r → r ≤ r' → P p r' → P p r)
    {κ ρ ρ' : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    (h : ∀ p r, 0 < r → r ≤ ρ → P p r →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤ μ (B p r)) :
    ∀ p r, 0 < r → r ≤ ρ' → P p r →
      ENNReal.ofReal (κ * (ρ / ρ') ^ 3) * ENNReal.ofReal r ^ 3 ≤ μ (B p r) := by
  intro p r hr hrρ' hPr
  have hρ' : 0 < ρ' := hρ.trans_le hρρ'
  have hratio_nonneg : 0 ≤ ρ / ρ' := (div_pos hρ hρ').le
  have hratio_le : ρ / ρ' ≤ 1 := (div_le_one hρ').2 hρρ'
  rcases le_or_gt r ρ with hrρ | hρr
  · have hsmall := h p r hr hrρ hPr
    have hpow : (ρ / ρ') ^ 3 ≤ 1 := pow_le_one₀ hratio_nonneg hratio_le
    have hcoef : κ * (ρ / ρ') ^ 3 ≤ κ := by
      simpa using mul_le_mul_of_nonneg_left hpow hκ
    have hcoef_nonneg : 0 ≤ κ * (ρ / ρ') ^ 3 :=
      mul_nonneg hκ (pow_nonneg hratio_nonneg 3)
    calc
      ENNReal.ofReal (κ * (ρ / ρ') ^ 3) * ENNReal.ofReal r ^ 3 =
          ENNReal.ofReal ((κ * (ρ / ρ') ^ 3) * r ^ 3) := by
        rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hcoef_nonneg]
      _ ≤ ENNReal.ofReal (κ * r ^ 3) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le 3))
      _ = ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 := by
        rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hr.le]
      _ ≤ μ (B p r) := hsmall
  · have hPρ : P p ρ := hP p hρ hρr.le hPr
    have hlarge := h p ρ hρ le_rfl hPρ
    have hcoef_mul : κ * (ρ / ρ') ^ 3 * r ^ 3 ≤ κ * ρ ^ 3 := by
      have hbase : ρ / ρ' * r ≤ ρ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hρ']
        nlinarith
      calc
        κ * (ρ / ρ') ^ 3 * r ^ 3 = κ * ((ρ / ρ') * r) ^ 3 := by ring
        _ ≤ κ * ρ ^ 3 := by gcongr
    have hcoef_nonneg : 0 ≤ κ * (ρ / ρ') ^ 3 :=
      mul_nonneg hκ (pow_nonneg hratio_nonneg 3)
    calc
      ENNReal.ofReal (κ * (ρ / ρ') ^ 3) * ENNReal.ofReal r ^ 3 =
          ENNReal.ofReal ((κ * (ρ / ρ') ^ 3) * r ^ 3) := by
        rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hcoef_nonneg]
      _ ≤ ENNReal.ofReal (κ * ρ ^ 3) := ENNReal.ofReal_le_ofReal hcoef_mul
      _ = ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 := by
        rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hρ.le]
      _ ≤ μ (B p ρ) := hlarge
      _ ≤ μ (B p r) := measure_mono (hB p hρr.le)

end MeasureTheory
