module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

theorem normSq_one_sub_ge {a z : ℂ} {t : ℝ} (ha : ‖a‖ ≤ t) (ht : t < 1) (hz : ‖z‖ < 1) :
    (1 - t) ^ 2 ≤ normSq (1 - a * z) := by
  rw [normSq_eq_norm_sq]
  have h1 : 1 - t ≤ ‖1 - a * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * z)
    rw [norm_one, norm_mul] at this
    have : ‖a‖ * ‖z‖ ≤ t := by
      calc
        ‖a‖ * ‖z‖ ≤ t * 1 :=
          mul_le_mul ha hz.le (norm_nonneg _) ((norm_nonneg a).trans ha)
        _ = t := mul_one t
    linarith
  exact pow_le_pow_left₀ (by linarith) h1 2

theorem norm_sub_le_two_mul_diskMoebius {v z : ℂ} (hv : ‖v‖ < 1) (hz : ‖z‖ < 1) :
    ‖z - v‖ ≤ 2 * ‖diskMoebius v z‖ := by
  have hd := diskMoebius_denominator_ne_zero hv hz.le
  have e : z - v = diskMoebius v z * (1 - conj v * z) := by
    rw [diskMoebius, div_mul_cancel₀ _ hd]
  have hb : ‖1 - conj v * z‖ ≤ 2 := by
    calc
      ‖1 - conj v * z‖ ≤ ‖(1 : ℂ)‖ + ‖conj v * z‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_mul, Complex.norm_conj]
        have hm : ‖v‖ * ‖z‖ ≤ 1 := by
          calc
            ‖v‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg z)
            _ ≤ 1 := by simpa only [one_mul] using hz.le
        linarith only [hm]
  rw [e, norm_mul]
  calc
    ‖diskMoebius v z‖ * ‖1 - conj v * z‖ ≤ ‖diskMoebius v z‖ * 2 :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = 2 * ‖diskMoebius v z‖ := mul_comm _ _

end Complex
