module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
section CanonicalScale

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem inv_rpow_le_mul_inv_rpow_of_antitone {ρ : ℝ → ℝ}
    (hanti : AntitoneOn ρ (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < ρ t)
    {p K T t r : ℝ} (hp : 0 < p) (hK : 0 < K) (hT : 0 < T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hr : 0 < r)
    (hrt : r ≤ (K / T) ^ (1 / p) * ρ T * t ^ (1 / p)) :
    Real.rpow (ρ t) (-p) ≤ K * Real.rpow r (-p) := by
  have hρt : 0 < ρ t := hpos t ht0
  have hρT : 0 < ρ T := hpos T hT.le
  have hmono : ρ T ≤ ρ t :=
    hanti (mem_Ici.mpr ht0) (mem_Ici.mpr hT.le) htT
  have hKT : 0 ≤ K / T := div_nonneg hK.le hT.le
  have hbase : r ^ p ≤ K / T * ρ T ^ p * t := by
    have hpow := Real.rpow_le_rpow hr.le hrt hp.le
    have hEq : ((K / T) ^ (1 / p) * ρ T * t ^ (1 / p)) ^ p =
        K / T * ρ T ^ p * t := by
      rw [Real.mul_rpow
            (mul_nonneg (Real.rpow_nonneg hKT (1 / p)) hρT.le)
            (Real.rpow_nonneg ht0 (1 / p))]
      rw [Real.mul_rpow (Real.rpow_nonneg hKT (1 / p)) hρT.le]
      rw [← Real.rpow_mul hKT (1 / p) p]
      rw [← Real.rpow_mul ht0 (1 / p) p]
      have hpp : (1 / p) * p = 1 := by field_simp
      rw [hpp]
      simp
    rwa [hEq] at hpow
  have hstep : K / T * ρ T ^ p * t ≤ K * ρ t ^ p := by
    have htT' : t / T ≤ 1 := (div_le_one hT).2 htT
    have hρpow : ρ T ^ p ≤ ρ t ^ p :=
      Real.rpow_le_rpow hρT.le hmono hp.le
    have hexp : K / T * ρ T ^ p * t = K * ρ T ^ p * (t / T) := by
      field_simp
    rw [hexp]
    calc
      K * ρ T ^ p * (t / T) ≤ K * ρ T ^ p * 1 :=
        mul_le_mul_of_nonneg_left htT'
          (mul_nonneg hK.le (Real.rpow_nonneg hρT.le p))
      _ = K * ρ T ^ p := mul_one _
      _ ≤ K * ρ t ^ p :=
        mul_le_mul_of_nonneg_left hρpow hK.le
  have hfin : r ^ p ≤ K * ρ t ^ p := hbase.trans hstep
  have hρtp : 0 < ρ t ^ p := Real.rpow_pos_of_pos hρt p
  have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  change (ρ t) ^ (-p) ≤ K * r ^ (-p)
  rw [Real.rpow_neg hρt.le, Real.rpow_neg hr.le,
    inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ hρtp hrp]
  simpa using hfin

theorem canonicalScale_of_small_radius {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {K₁ T t r : ℝ} (hK₁ : 0 < K₁) (hT : 0 < T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hr : 0 < r)
    (hrt : r ≤ (Real.sqrt (K₁ / T) * ρ T) * Real.sqrt t) :
    (ρ t ^ 2)⁻¹ ≤ K₁ * (r ^ 2)⁻¹ := by
  have hrt' : r ≤ (K₁ / T) ^ (1 / 2 : ℝ) * ρ T * t ^ (1 / 2 : ℝ) := by
    simpa only [Real.sqrt_eq_rpow, mul_assoc] using hrt
  have hgen := DifferentialGeometry.Analysis.inv_rpow_le_mul_inv_rpow_of_antitone
    (ρ := ρ) hanti hpos (p := 2) (K := K₁) (T := T) (t := t) (r := r)
    (by norm_num) hK₁ hT ht0 htT hr hrt'
  have hρt : 0 < ρ t := hpos t ht0
  have hρpow : Real.rpow (ρ t) (-2) = (ρ t ^ 2)⁻¹ := by
    simpa only [Real.rpow_eq_pow, Real.rpow_two] using
      (Real.rpow_neg (x := ρ t) (y := 2) hρt.le)
  have hrpow : Real.rpow r (-2) = (r ^ 2)⁻¹ := by
    simpa only [Real.rpow_eq_pow, Real.rpow_two] using
      (Real.rpow_neg (x := r) (y := 2) hr.le)
  rw [hρpow, hrpow] at hgen
  exact hgen

end DifferentialGeometry.Analysis
end
end CanonicalScale

noncomputable section

namespace DifferentialGeometry.Analysis

theorem le_mul_rpow_of_div_sq_le {q R r C ε : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (he0 : 0 < ε) (he1 : ε < 1)
    (h : q / r ^ 2 ≤ C * (R * r) ^ (-ε)) :
    q ≤ C * R ^ (-ε) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmain :
      q ≤ (C * (R * r) ^ (-ε)) * r ^ 2 :=
    (div_le_iff₀ hr2).mp h
  have hrewrite :
      (C * (R * r) ^ (-ε)) * r ^ 2 =
        (C * R ^ (-ε)) * r ^ (2 - ε) := by
    rw [Real.mul_rpow hR.le hr.le, ← Real.rpow_two r]
    calc
      C * (R ^ (-ε) * r ^ (-ε)) * r ^ (2 : ℝ) =
          (C * R ^ (-ε)) *
            (r ^ (-ε) * r ^ (2 : ℝ)) := by ring
      _ = (C * R ^ (-ε)) * r ^ (2 - ε) := by
        rw [← Real.rpow_add hr]
        congr 2
        ring
  rw [hrewrite] at hmain
  have hrpow : r ^ (2 - ε) ≤ 1 :=
    Real.rpow_le_one hr.le hr1 (by linarith)
  have hcoef : 0 ≤ C * R ^ (-ε) :=
    mul_nonneg hC (Real.rpow_nonneg hR.le _)
  exact hmain.trans (by simpa using mul_le_mul_of_nonneg_left hrpow hcoef)

end DifferentialGeometry.Analysis
