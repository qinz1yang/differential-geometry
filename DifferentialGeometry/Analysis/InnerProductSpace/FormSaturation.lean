module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem abs_apply_le_of_form_saturation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v)
    (f : V →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hf : ∀ z, |f z| ≤ (1 + ε) * Real.sqrt (B z z)) (w : V) (hw : B w w = 1)
    (hfw : 1 - ε ≤ f w) (u : V) (hu : B w u = 0) :
    |f u| ≤ 6 * Real.sqrt ε * Real.sqrt (B u u) := by
  set c := f u with hc
  set n2 := B u u with hn2
  have hn2pos : 0 ≤ n2 := hpos u
  have key : ∀ k : ℝ, 0 < k → (1 - ε + k * c ^ 2) ^ 2 ≤ (1 + ε) ^ 2 * (1 + k ^ 2 * c ^ 2 * n2) := by
    intro k hk
    have hB : B (w + (k * c) • u) (w + (k * c) • u) = 1 + k ^ 2 * c ^ 2 * n2 := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      rw [hw, hu, hsymm u w, hu]
      ring
    have hfz : f (w + (k * c) • u) = f w + k * c ^ 2 := by
      rw [map_add, map_smul, smul_eq_mul, ← hc]
      ring
    have h1 := hf (w + (k * c) • u)
    rw [hB, hfz] at h1
    have h0 : 0 ≤ 1 - ε + k * c ^ 2 := by nlinarith [sq_nonneg c]
    have h2 : 1 - ε + k * c ^ 2 ≤ (1 + ε) * Real.sqrt (1 + k ^ 2 * c ^ 2 * n2) := by
      have := le_abs_self (f w + k * c ^ 2)
      linarith
    have hs := Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 * c ^ 2 * n2 by positivity)
    calc (1 - ε + k * c ^ 2) ^ 2 ≤ ((1 + ε) * Real.sqrt (1 + k ^ 2 * c ^ 2 * n2)) ^ 2 :=
          pow_le_pow_left₀ h0 h2 2
      _ = (1 + ε) ^ 2 * (1 + k ^ 2 * c ^ 2 * n2) := by rw [mul_pow, hs]
  have hsq : c ^ 2 ≤ 36 * ε * n2 := by
    rcases hn2pos.eq_or_lt with h0 | hpos'
    · rw [← h0]
      by_contra hne
      have hc2 : 0 < c ^ 2 := by simpa using not_le.mp hne
      have hk : 0 < (2 * ε + 1) / c ^ 2 := by positivity
      have h := key _ hk
      rw [← h0, mul_zero, add_zero, mul_one] at h
      have hkc : (2 * ε + 1) / c ^ 2 * c ^ 2 = 2 * ε + 1 := div_mul_cancel₀ _ hc2.ne'
      rw [hkc] at h
      nlinarith
    · set k := (1 - ε) / ((1 + ε) ^ 2 * n2) with hk
      have hden : 0 < (1 + ε) ^ 2 * n2 := by positivity
      have hkpos : 0 < k := div_pos (by linarith) hden
      have h := key k hkpos
      have hkn : (1 + ε) ^ 2 * k * n2 = 1 - ε := by
        rw [hk]; field_simp
      have h3 : (1 - ε) * k * c ^ 2 ≤ 4 * ε := by
        have e1 : (1 + ε) ^ 2 * (1 + k ^ 2 * c ^ 2 * n2) =
            (1 + ε) ^ 2 + ((1 + ε) ^ 2 * k * n2) * (k * c ^ 2) := by ring
        rw [e1, hkn] at h
        nlinarith [sq_nonneg (k * c ^ 2)]
      have h4 : (1 - ε) * k = (1 - ε) ^ 2 / ((1 + ε) ^ 2 * n2) := by
        rw [hk]; ring
      rw [h4, div_mul_eq_mul_div, div_le_iff₀ hden] at h3
      have h5 : (1 + ε) ^ 2 ≤ 9 * (1 - ε) ^ 2 := by nlinarith
      have h6 : 0 < (1 - ε) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * ε * n2 by positivity)]
  have hr : Real.sqrt (c ^ 2) ≤ Real.sqrt (36 * ε * n2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hr
  have he : Real.sqrt (36 * ε * n2) = 6 * Real.sqrt ε * Real.sqrt n2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

theorem abs_sub_le_of_form_saturation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v)
    (f h : V →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hf : ∀ z, |f z| ≤ (1 + ε) * Real.sqrt (B z z))
    (hh : ∀ z, |h z| ≤ (1 + ε) * Real.sqrt (B z z)) (w : V) (hw : B w w = 1)
    (hfw : 1 - ε ≤ f w) (hhw : 1 - ε ≤ h w) (z : V) :
    |f z - h z| ≤ (2 * ε + 12 * Real.sqrt ε) * Real.sqrt (B z z) := by
  set t := B w z with ht
  set u := z - t • w with hu
  have hwu : B w u = 0 := by
    rw [hu, map_sub, map_smul, smul_eq_mul, hw, mul_one, ← ht, sub_self]
  have huu : B u u = B z z - t ^ 2 := by
    simp only [hu, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    rw [hw, hsymm z w, ← ht]
    ring
  have hz : z = t • w + u := by rw [hu]; abel
  have hfu := abs_apply_le_of_form_saturation B hsymm hpos f hε hε1 hf w hw hfw u hwu
  have hhu := abs_apply_le_of_form_saturation B hsymm hpos h hε hε1 hh w hw hhw u hwu
  have hfw1 : f w ≤ 1 + ε := by
    have := hf w; rw [hw, Real.sqrt_one, mul_one] at this; linarith [le_abs_self (f w)]
  have hhw1 : h w ≤ 1 + ε := by
    have := hh w; rw [hw, Real.sqrt_one, mul_one] at this; linarith [le_abs_self (h w)]
  have hdiff : |f w - h w| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit : f z - h z = t * (f w - h w) + (f u - h u) := by
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hBz : 0 ≤ B z z := hpos z
  have ht2 : t ^ 2 ≤ B z z := by have := hpos u; linarith
  have hta : |t| ≤ Real.sqrt (B z z) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ht2
  have hua : Real.sqrt (B u u) ≤ Real.sqrt (B z z) :=
    Real.sqrt_le_sqrt (by rw [huu]; nlinarith [sq_nonneg t])
  have hsε := Real.sqrt_nonneg ε
  rw [hsplit]
  calc |t * (f w - h w) + (f u - h u)| ≤ |t| * |f w - h w| + (|f u| + |h u|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add le_rfl (abs_sub _ _)
    _ ≤ Real.sqrt (B z z) * (2 * ε) +
          (6 * Real.sqrt ε * Real.sqrt (B z z) + 6 * Real.sqrt ε * Real.sqrt (B z z)) := by
        gcongr
        · exact hfu.trans (by gcongr)
        · exact hhu.trans (by gcongr)
    _ = (2 * ε + 12 * Real.sqrt ε) * Real.sqrt (B z z) := by ring

end DifferentialGeometry.Analysis
