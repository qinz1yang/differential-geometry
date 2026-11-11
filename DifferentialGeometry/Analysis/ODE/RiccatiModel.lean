module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

noncomputable def parabolicScalarModel (Q c : Real) (r : Real) : Real := Q / (1 - c * r) ^ 2

theorem parabolicScalarModel_step_le {Q c r δ : Real} (hQ : 0 < Q) (hc : 0 < c)
    (hclt : c < Real.sqrt Q) (hr : c * r < 1)
    (hstep : δ ≤ 1 / Real.sqrt (parabolicScalarModel Q c r)) :
    parabolicScalarModel Q c (r + δ) ≤
      (1 - c / Real.sqrt Q)⁻¹ ^ 2 * parabolicScalarModel Q c r := by
  have ha : 0 < 1 - c * r := by linarith
  have hspos : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hs : 0 < 1 - c / Real.sqrt Q := by
    have h := (div_lt_one hspos).2 hclt
    linarith
  have hroot : 1 / Real.sqrt (parabolicScalarModel Q c r) = (1 - c * r) / Real.sqrt Q := by
    have hsq : Real.sqrt ((1 - c * r) ^ 2) = 1 - c * r := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos ha]
    rw [parabolicScalarModel, one_div, Real.sqrt_div hQ.le ((1 - c * r) ^ 2), hsq]
    rw [inv_div]
  have hδ : δ ≤ (1 - c * r) / Real.sqrt Q := by rw [← hroot]; exact hstep
  have hprod : 0 < (1 - c * r) * (1 - c / Real.sqrt Q) := mul_pos ha hs
  have hkey : (1 - c * r) * (1 - c / Real.sqrt Q) ≤ 1 - c * (r + δ) := by
    have h1 : (1 - c * r) * (c / Real.sqrt Q) = c * ((1 - c * r) / Real.sqrt Q) := by
      field_simp
    have h2 : c * δ ≤ c * ((1 - c * r) / Real.sqrt Q) :=
      mul_le_mul_of_nonneg_left hδ hc.le
    nlinarith [h1, h2]
  have hsq2 : ((1 - c * r) * (1 - c / Real.sqrt Q)) ^ 2 ≤ (1 - c * (r + δ)) ^ 2 :=
    pow_le_pow_left₀ hprod.le hkey 2
  calc parabolicScalarModel Q c (r + δ)
      = Q / (1 - c * (r + δ)) ^ 2 := rfl
    _ ≤ Q / ((1 - c * r) * (1 - c / Real.sqrt Q)) ^ 2 :=
        div_le_div_of_nonneg_left hQ.le (pow_pos hprod 2) hsq2
    _ = (1 - c / Real.sqrt Q)⁻¹ ^ 2 * parabolicScalarModel Q c r := by
        rw [parabolicScalarModel]
        field_simp

theorem parabolicScalarModel_unbounded {Q c B : Real} (hQ : 0 < Q) (hc : 0 < c)
    (hB : 0 < B) :
    ∃ δ : Real, 0 ≤ δ ∧ c * δ < 1 ∧ B < parabolicScalarModel Q c δ := by
  have hBQ : 0 < Q / B := div_pos hQ hB
  have htpos : 0 < min (1 / 2) (Real.sqrt (Q / B) / 2) :=
    lt_min (by norm_num) (by positivity)
  have ht1 : min (1 / 2) (Real.sqrt (Q / B) / 2) ≤ 1 / 2 := min_le_left _ _
  have ht3 : min (1 / 2) (Real.sqrt (Q / B) / 2) ≤ Real.sqrt (Q / B) / 2 := min_le_right _ _
  refine ⟨(1 - min (1 / 2) (Real.sqrt (Q / B) / 2)) / c, ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith [ht1]) hc.le
  · rw [mul_div_cancel₀ _ (ne_of_gt hc)]
    linarith
  · have hval : parabolicScalarModel Q c ((1 - min (1 / 2) (Real.sqrt (Q / B) / 2)) / c) =
        Q / (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 := by
      rw [parabolicScalarModel]
      congr 2
      field_simp
      ring
    rw [hval]
    have hsqt : (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 ≤ Q / (4 * B) := by
      have h4 : (Real.sqrt (Q / B)) ^ 2 = Q / B := Real.sq_sqrt hBQ.le
      have h : (Real.sqrt (Q / B) / 2) ^ 2 = Q / (4 * B) := by
        rw [div_pow, h4]
        ring
      calc (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2
          ≤ (Real.sqrt (Q / B) / 2) ^ 2 := pow_le_pow_left₀ htpos.le ht3 2
        _ = Q / (4 * B) := h
    have hpos2 : 0 < (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 := pow_pos htpos 2
    have hmul : (min (1 / 2) (Real.sqrt (Q / B) / 2)) ^ 2 * (4 * B) ≤ Q :=
      (le_div_iff₀ (by positivity : (0 : Real) < 4 * B)).mp hsqt
    rw [lt_div_iff₀ hpos2]
    nlinarith [hmul, hB, hQ, hpos2]

theorem parabolicScalarModel_reach {Q c : Real} (hQ : 0 < Q) (hclt : c < Real.sqrt Q) :
    (1 - (Real.sqrt ((1 - c / Real.sqrt Q)⁻¹ ^ 2))⁻¹)⁻¹ = Real.sqrt Q / c := by
  have hspos : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hs : 0 < 1 - c / Real.sqrt Q := by
    have h := (div_lt_one hspos).2 hclt
    linarith
  have hroot : Real.sqrt ((1 - c / Real.sqrt Q)⁻¹ ^ 2) = (1 - c / Real.sqrt Q)⁻¹ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.2 hs)]
  rw [hroot, inv_inv]
  have hsub : 1 - (1 - c / Real.sqrt Q) = c / Real.sqrt Q := by ring
  rw [hsub, inv_div]

theorem parabolicScalarModel_sharp {Q c : Real} (hQ : 0 < Q) (hc : 0 < c)
    (hclt : c < Real.sqrt Q) :
    (∀ r δ : Real, c * r < 1 → δ ≤ 1 / Real.sqrt (parabolicScalarModel Q c r) →
        parabolicScalarModel Q c (r + δ) ≤
          (1 - c / Real.sqrt Q)⁻¹ ^ 2 * parabolicScalarModel Q c r) ∧
      (1 - (Real.sqrt ((1 - c / Real.sqrt Q)⁻¹ ^ 2))⁻¹)⁻¹ = Real.sqrt Q / c ∧
        ∀ A : Real, Real.sqrt Q / c ≤ A →
          ¬ ∃ C : Real, ∀ δ : Real, 0 ≤ δ → δ < A / Real.sqrt Q →
            parabolicScalarModel Q c δ ≤ C := by
  refine ⟨fun r δ hr hstep => parabolicScalarModel_step_le hQ hc hclt hr hstep,
    parabolicScalarModel_reach hQ hclt, ?_⟩
  intro A hA ⟨C, hC⟩
  have hspos : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hAc : Real.sqrt Q ≤ A * c := (div_le_iff₀ hc).mp hA
  have hmul : A / Real.sqrt Q * c = A * c / Real.sqrt Q := by field_simp
  have h1c : 1 / c ≤ A / Real.sqrt Q := by
    rw [div_le_iff₀ hc, hmul]
    exact (le_div_iff₀ hspos).mpr (by simpa using hAc)
  obtain ⟨δ, hδ0, hδc, hδB⟩ :=
    parabolicScalarModel_unbounded (B := max C 0 + 1) hQ hc
      (by have h : (0 : Real) ≤ max C 0 := le_max_right C 0; linarith)
  have hδlt : δ < A / Real.sqrt Q := by
    have hlt : δ < 1 / c := by
      rw [lt_div_iff₀ hc]
      linarith
    linarith
  exact absurd (hC δ hδ0 hδlt)
    (not_le.2 (lt_of_le_of_lt (le_trans (le_max_left C 0) (by linarith)) hδB))

end DifferentialGeometry.Analysis.ODE
