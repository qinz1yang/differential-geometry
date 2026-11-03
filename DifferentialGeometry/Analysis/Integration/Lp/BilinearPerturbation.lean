module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration

private theorem abs_mul_le_young (p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |p * q| ≤ ε * p^2 + (4 * ε)⁻¹ * q^2 := by
  have h := two_mul_le_add_mul_sq (a := |p|) (b := |q|) (by linarith : 0 < 2 * ε)
  rw [sq_abs, sq_abs] at h
  rw [abs_mul]
  have heq : (2 * ε)⁻¹ = 2 * (4 * ε)⁻¹ := by
    field_simp
    norm_num
  rw [heq] at h
  linarith

private theorem abs_two_mul_le_young (c p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |2 * c * p * q| ≤ ε * p^2 + ε⁻¹ * c^2 * q^2 := by
  have hy := abs_mul_le_young p (2 * c * q) hε
  have hsq : (4 * ε)⁻¹ * (2 * c * q)^2 = ε⁻¹ * c^2 * q^2 := by
    field_simp
    ring_nf
  rw [hsq] at hy
  convert hy using 1
  ring_nf

private theorem nirenberg_principal_flux_remainder_le
    (a b e t p q z w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |(a * p + b * e * z) * (q + 2 * t * w) - a * p * q| ≤
      ε * p^2 + ε * q^2 + ((4 * ε)⁻¹ * (b * e)^2 + (b * e * t)^2) * z^2 +
        (ε⁻¹ * (a * t)^2 + 1) * w^2 := by
  have h1 := abs_two_mul_le_young (a * t) p w hε
  have h2 := abs_mul_le_young q (b * e * z) hε
  have h3 : |2 * (b * e * t) * z * w| ≤ (b * e * t)^2 * z^2 + w^2 := by
    have h := two_mul_le_add_sq (|(b * e * t) * z|) (|w|)
    simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sq_abs, mul_pow, mul_assoc] using h
  have halg : (a * p + b * e * z) * (q + 2 * t * w) - a * p * q =
      2 * (a * t) * p * w + q * (b * e * z) + 2 * (b * e * t) * z * w := by ring_nf
  rw [halg]
  have ht := (abs_add_le (2 * (a * t) * p * w + q * (b * e * z))
    (2 * (b * e * t) * z * w)).trans
      (add_le_add (abs_add_le (2 * (a * t) * p * w) (q * (b * e * z))) (le_refl _))
  have h := ht.trans (add_le_add (add_le_add h1 h2) h3)
  nlinarith [h]

private theorem square_mul_le (c C z : ℝ) (hc : |c| ≤ C) : (c * z)^2 ≤ C^2 * z^2 := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs c]
  exact (sq_le_sq₀ (abs_nonneg c) ((abs_nonneg c).trans hc)).mpr hc

private theorem nirenberg_principal_flux_remainder_le_of_bounds
    (a b e t p q z w L : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (he : |e| ≤ 1) (ht : |t| ≤ L) :
    |(a * p + b * e * z) * (q + 2 * t * w) - a * p * q| ≤
      ε * p^2 + ε * q^2 + ((4 * ε)⁻¹ * L^2 + L^4) * z^2 +
        (ε⁻¹ * L^4 + 1) * w^2 := by
  have hbe : |b * e| ≤ L := by
    calc
      _ = |b| * |e| := abs_mul _ _
      _ ≤ L * 1 := mul_le_mul hb he (abs_nonneg _) ((abs_nonneg a).trans ha)
      _ = L := mul_one _
  have hbet : |b * e * t| ≤ L^2 := by
    rw [abs_mul]
    exact (mul_le_mul hbe ht (abs_nonneg _) ((abs_nonneg a).trans ha)).trans_eq (pow_two L).symm
  have hat : |a * t| ≤ L^2 := by
    rw [abs_mul]
    exact (mul_le_mul ha ht (abs_nonneg _) ((abs_nonneg a).trans ha)).trans_eq (pow_two L).symm
  have h1 := square_mul_le (b * e) L z hbe
  have h2 := square_mul_le (b * e * t) (L^2) z hbet
  have h3 := square_mul_le (a * t) (L^2) w hat
  have hε1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity : 0 ≤ 4 * ε))
  have hε3 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hε.le)
  have hbase := nirenberg_principal_flux_remainder_le a b e t p q z w hε
  nlinarith [hbase]

private theorem nirenberg_lower_order_flux_le_of_bounds
    (a b e p z w L : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ha : |a| ≤ L) (hb : |b| ≤ L) (he : |e| ≤ 1) :
    |(a * p + b * e * z) * (e * w)| ≤
      ε * p^2 + L^2 / 2 * z^2 + ((4 * ε)⁻¹ * L^2 + 1 / 2) * w^2 := by
  have he0 := (abs_nonneg a).trans ha
  have hae : |a * e| ≤ L := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul ha he (abs_nonneg _) he0
  have he2 : |e * e| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul he he (abs_nonneg _) zero_le_one
  have hbee : |b * (e * e)| ≤ L := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hb he2 (abs_nonneg _) he0
  have h1 := abs_mul_le_young p (a * e * w) hε
  have hsq1 := square_mul_le (a * e) L w hae
  have hsq1' := mul_le_mul_of_nonneg_left hsq1 (inv_nonneg.mpr (by positivity : 0 ≤ 4 * ε))
  have h2 : |b * (e * e) * z * w| ≤ L^2 / 2 * z^2 + 1 / 2 * w^2 := by
    have h := two_mul_le_add_sq (|b * (e * e) * z|) (|w|)
    rw [sq_abs, sq_abs] at h
    have hs := square_mul_le (b * (e * e)) L z hbee
    rw [abs_mul]
    nlinarith
  have heq : (a * p + b * e * z) * (e * w) = p * (a * e * w) + b * (e * e) * z * w := by ring_nf
  rw [heq]
  have ht := abs_add_le (p * (a * e * w)) (b * (e * e) * z * w)
  nlinarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem memLp_flux_factor
    {a b e p z : α → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) (he : MemLp e ∞ μ)
    (hp : MemLp p 2 μ) (hz : MemLp z 2 μ) :
    MemLp (fun x => a x * p x + b x * e x * z x) 2 μ :=
  (ha.fun_mul (r := 2) hp).add ((hb.fun_mul (r := ∞) he).fun_mul (r := 2) hz)

theorem abs_integral_bilinear_perturbation_le
    {a b e t p q z w : α → ℝ} {L ε : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (he : AEStronglyMeasurable e μ) (ht : AEStronglyMeasurable t μ)
    (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) (hz : MemLp z 2 μ) (hw : MemLp w 2 μ)
    (haL : ∀ᵐ x ∂μ, |a x| ≤ L) (hbL : ∀ᵐ x ∂μ, |b x| ≤ L)
    (heL : ∀ᵐ x ∂μ, |e x| ≤ 1) (htL : ∀ᵐ x ∂μ, |t x| ≤ L)
    (hε : 0 < ε) :
    |(∫ x, (a x * p x + b x * e x * z x) * (q x + 2 * t x * w x) ∂μ) -
      ∫ x, a x * p x * q x ∂μ| ≤
      ε * (∫ x, p x ^ 2 ∂μ) + ε * (∫ x, q x ^ 2 ∂μ) +
        ((4 * ε)⁻¹ * L ^ 2 + L ^ 4) * (∫ x, z x ^ 2 ∂μ) +
        (ε⁻¹ * L ^ 4 + 1) * (∫ x, w x ^ 2 ∂μ) := by
  have haLp : MemLp a ∞ μ := memLp_top_of_bound ha L (by simpa only [Real.norm_eq_abs] using haL)
  have hbLp : MemLp b ∞ μ := memLp_top_of_bound hb L (by simpa only [Real.norm_eq_abs] using hbL)
  have heLp : MemLp e ∞ μ := memLp_top_of_bound he 1 (by simpa only [Real.norm_eq_abs] using heL)
  have htLp : MemLp t ∞ μ := memLp_top_of_bound ht L (by simpa only [Real.norm_eq_abs] using htL)
  have hf1 := memLp_flux_factor haLp hbLp heLp hp hz
  have hf2 : MemLp (fun x => q x + 2 * t x * w x) 2 μ :=
    hq.add ((htLp.const_mul 2).fun_mul hw)
  have hflux : Integrable
      (fun x => (a x * p x + b x * e x * z x) * (q x + 2 * t x * w x)) μ :=
    hf1.integrable_mul hf2
  have hprin : Integrable (fun x => a x * p x * q x) μ :=
    (haLp.fun_mul (r := 2) hp).integrable_mul hq
  rw [← integral_sub hflux hprin]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, ε * p x ^ 2 + ε * q x ^ 2 +
        ((4 * ε)⁻¹ * L ^ 2 + L ^ 4) * z x ^ 2 +
        (ε⁻¹ * L ^ 4 + 1) * w x ^ 2 ∂μ := by
      apply integral_mono_ae (hflux.sub hprin).abs
        (((hp.integrable_sq.const_mul ε).add (hq.integrable_sq.const_mul ε)).add
          (hz.integrable_sq.const_mul _ ) |>.add (hw.integrable_sq.const_mul _))
      filter_upwards [haL, hbL, heL, htL] with x hax hbx hex htx
      exact nirenberg_principal_flux_remainder_le_of_bounds
        (a x) (b x) (e x) (t x) (p x) (q x) (z x) (w x) L hε hax hbx hex htx
    _ = _ := by
      have hpq : Integrable (fun x => ε * p x ^ 2 + ε * q x ^ 2) μ :=
        (hp.integrable_sq.const_mul ε).add (hq.integrable_sq.const_mul ε)
      have hpqz : Integrable (fun x => ε * p x ^ 2 + ε * q x ^ 2 +
          ((4 * ε)⁻¹ * L ^ 2 + L ^ 4) * z x ^ 2) μ :=
        hpq.add (hz.integrable_sq.const_mul _)
      rw [integral_add hpqz (hw.integrable_sq.const_mul (ε⁻¹ * L ^ 4 + 1))]
      rw [integral_add hpq (hz.integrable_sq.const_mul ((4 * ε)⁻¹ * L ^ 2 + L ^ 4))]
      rw [integral_add (hp.integrable_sq.const_mul ε) (hq.integrable_sq.const_mul ε)]
      simp only [integral_const_mul]

theorem abs_integral_lower_order_bilinear_perturbation_le
    {a b e p z w : α → ℝ} {L ε : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (he : AEStronglyMeasurable e μ)
    (hp : MemLp p 2 μ) (hz : MemLp z 2 μ) (hw : MemLp w 2 μ)
    (haL : ∀ᵐ x ∂μ, |a x| ≤ L) (hbL : ∀ᵐ x ∂μ, |b x| ≤ L)
    (heL : ∀ᵐ x ∂μ, |e x| ≤ 1) (hε : 0 < ε) :
    |∫ x, (a x * p x + b x * e x * z x) * (e x * w x) ∂μ| ≤
      ε * (∫ x, p x ^ 2 ∂μ) + L ^ 2 / 2 * (∫ x, z x ^ 2 ∂μ) +
        ((4 * ε)⁻¹ * L ^ 2 + 1 / 2) * (∫ x, w x ^ 2 ∂μ) := by
  have haLp : MemLp a ∞ μ := memLp_top_of_bound ha L (by simpa only [Real.norm_eq_abs] using haL)
  have hbLp : MemLp b ∞ μ := memLp_top_of_bound hb L (by simpa only [Real.norm_eq_abs] using hbL)
  have heLp : MemLp e ∞ μ := memLp_top_of_bound he 1 (by simpa only [Real.norm_eq_abs] using heL)
  have hf1 := memLp_flux_factor haLp hbLp heLp hp hz
  have hflux := hf1.integrable_mul (heLp.fun_mul (r := 2) hw)
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, ε * p x ^ 2 + L ^ 2 / 2 * z x ^ 2 +
        ((4 * ε)⁻¹ * L ^ 2 + 1 / 2) * w x ^ 2 ∂μ := by
      apply integral_mono_ae hflux.abs
        (((hp.integrable_sq.const_mul ε).add (hz.integrable_sq.const_mul _)).add
          (hw.integrable_sq.const_mul _))
      filter_upwards [haL, hbL, heL] with x hax hbx hex
      exact nirenberg_lower_order_flux_le_of_bounds
        (a x) (b x) (e x) (p x) (z x) (w x) L hε hax hbx hex
    _ = _ := by
      have hpz : Integrable (fun x => ε * p x ^ 2 + L ^ 2 / 2 * z x ^ 2) μ :=
        (hp.integrable_sq.const_mul ε).add (hz.integrable_sq.const_mul _)
      rw [integral_add hpz (hw.integrable_sq.const_mul ((4 * ε)⁻¹ * L ^ 2 + 1 / 2))]
      rw [integral_add (hp.integrable_sq.const_mul ε) (hz.integrable_sq.const_mul (L ^ 2 / 2))]
      simp only [integral_const_mul]

end DifferentialGeometry.Analysis.Integration
