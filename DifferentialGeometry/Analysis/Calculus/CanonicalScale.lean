module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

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

end DifferentialGeometry.Analysis
