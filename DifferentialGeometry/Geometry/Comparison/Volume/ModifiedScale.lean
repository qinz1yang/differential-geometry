module

public import DifferentialGeometry.Geometry.Comparison.Volume.Model

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

theorem modelVolume_neg_inv_sq_mul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    modelVolume (-(c ^ 2)⁻¹) n c = c ^ n * modelVolume (-1) n 1 := by
  have h := modelVolume_neg_sq_scale 1 c 1 n zero_le_one hc hn
  simpa only [one_pow, mul_one, one_div, inv_pow] using h

theorem volume_upper_at_modified_scale
    {n : ℕ} (hn : 1 ≤ n) {vol : ℝ → ℝ} (hvol_nonneg : ∀ r, 0 ≤ vol r)
    {w r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (_hrρ : r ≤ 2 * ρ)
    (hvol : vol r = w * r ^ n)
    (hcross : vol (2 * ρ) * modelVolume (-((2 * ρ) ^ 2)⁻¹) n r ≤
      modelVolume (-((2 * ρ) ^ 2)⁻¹) n (2 * ρ) * vol r) :
    vol (2 * ρ) / (2 * ρ) ^ n ≤
      (modelVolume (-1) n 1 / euclideanUnitBallVolume n) * w := by
  have h2ρ : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hV2 := modelVolume_neg_inv_sq_mul (n := n) hn h2ρ
  have hlow : euclideanUnitBallVolume n * r ^ n ≤
      modelVolume (-((2 * ρ) ^ 2)⁻¹) n r :=
    euclideanUnitBallVolume_mul_pow_le_modelVolume_of_nonpos hn
      (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))) hr.le
  have hstep : vol (2 * ρ) * (euclideanUnitBallVolume n * r ^ n) ≤
      ((2 * ρ) ^ n * modelVolume (-1) n 1) * (w * r ^ n) := by
    calc
      vol (2 * ρ) * (euclideanUnitBallVolume n * r ^ n) ≤
          vol (2 * ρ) * modelVolume (-((2 * ρ) ^ 2)⁻¹) n r :=
        mul_le_mul_of_nonneg_left hlow (hvol_nonneg _)
      _ ≤ modelVolume (-((2 * ρ) ^ 2)⁻¹) n (2 * ρ) * vol r := hcross
      _ = ((2 * ρ) ^ n * modelVolume (-1) n 1) * (w * r ^ n) := by
        rw [hV2, hvol]
  have hcancel : vol (2 * ρ) * euclideanUnitBallVolume n ≤
      (2 * ρ) ^ n * modelVolume (-1) n 1 * w := by
    apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
    convert hstep using 1 <;> ring
  apply (div_le_iff₀ (pow_pos h2ρ n)).mpr
  calc
    vol (2 * ρ) ≤ ((2 * ρ) ^ n * modelVolume (-1) n 1 * w) /
        euclideanUnitBallVolume n := (le_div_iff₀ hω).mpr hcancel
    _ = (modelVolume (-1) n 1 / euclideanUnitBallVolume n) * w *
        (2 * ρ) ^ n := by
      field_simp [hω.ne']

theorem volume_lower_at_modified_scale
    {n : ℕ} (hn : 1 ≤ n) {vol : ℝ → ℝ}
    (hmono : ∀ {r r' : ℝ}, 0 < r → r ≤ r' → vol r ≤ vol r')
    (hvol_nonneg : ∀ r, 0 ≤ vol r)
    {w u ρ' : ℝ} (hu : 0 < u) (hρ' : 0 < ρ') (_hρ'u : ρ' ≤ 2 * u)
    (hvol : vol u = w * u ^ n)
    (hcross : vol u * modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) ≤
      modelVolume (-(u ^ 2)⁻¹) n u * vol (ρ' / 2)) :
    euclideanUnitBallVolume n / (2 ^ n * modelVolume (-1) n 1) * w ≤
      vol ρ' / ρ' ^ n := by
  have hρ'half : 0 < ρ' / 2 := half_pos hρ'
  have hV1 : 0 < modelVolume (-1) n 1 :=
    modelVolume_pos hn zero_lt_one ⟨zero_le_one, by norm_num⟩
  have hVu := modelVolume_neg_inv_sq_mul (n := n) hn hu
  have hlow : euclideanUnitBallVolume n * (ρ' / 2) ^ n ≤
      modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) :=
    euclideanUnitBallVolume_mul_pow_le_modelVolume_of_nonpos hn
      (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _))) hρ'half.le
  have hstep : vol u * (euclideanUnitBallVolume n * (ρ' / 2) ^ n) ≤
      (u ^ n * modelVolume (-1) n 1) * vol (ρ' / 2) := by
    calc
      vol u * (euclideanUnitBallVolume n * (ρ' / 2) ^ n) ≤
          vol u * modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) :=
        mul_le_mul_of_nonneg_left hlow (hvol_nonneg _)
      _ ≤ modelVolume (-(u ^ 2)⁻¹) n u * vol (ρ' / 2) := hcross
      _ = (u ^ n * modelVolume (-1) n 1) * vol (ρ' / 2) := by rw [hVu]
  have hstep' : (w * u ^ n) * (euclideanUnitBallVolume n * (ρ' / 2) ^ n) ≤
      (u ^ n * modelVolume (-1) n 1) * vol (ρ' / 2) := by
    simpa only [hvol] using hstep
  have hcancel : w * euclideanUnitBallVolume n * (ρ' / 2) ^ n ≤
      modelVolume (-1) n 1 * vol (ρ' / 2) := by
    apply (mul_le_mul_iff_right₀ (pow_pos hu n)).mp
    convert hstep' using 1 <;> ring
  have hpow2 : (ρ' / 2) ^ n = ρ' ^ n / 2 ^ n := by
    rw [div_pow]
  have hcancel' : w * euclideanUnitBallVolume n / 2 ^ n * ρ' ^ n ≤
      modelVolume (-1) n 1 * vol (ρ' / 2) := by
    convert hcancel using 1
    rw [hpow2]
    ring
  have hdiv : (w * euclideanUnitBallVolume n / 2 ^ n) /
      modelVolume (-1) n 1 * ρ' ^ n ≤ vol (ρ' / 2) := by
    have h := (div_le_iff₀ hV1).mpr (by simpa only [mul_comm] using hcancel')
    convert h using 1
    ring_nf
  have hmono' : vol (ρ' / 2) ≤ vol ρ' := hmono hρ'half (by linarith)
  have hfinal : (w * euclideanUnitBallVolume n / 2 ^ n) /
      modelVolume (-1) n 1 * ρ' ^ n ≤ vol ρ' := hdiv.trans hmono'
  apply (le_div_iff₀ (pow_pos hρ' n)).mpr
  convert hfinal using 1
  field_simp [hV1.ne']

theorem volume_bounds_at_modified_scale
    {n : ℕ} (hn : 1 ≤ n) {vol : ℝ → ℝ}
    (hmono : ∀ {r r' : ℝ}, 0 < r → r ≤ r' → vol r ≤ vol r')
    (hvol_nonneg : ∀ r, 0 ≤ vol r)
    {w r ρ w' u ρ' : ℝ}
    (_hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hvol : vol r = w * r ^ n)
    (hcross_upper : vol (2 * ρ) * modelVolume (-((2 * ρ) ^ 2)⁻¹) n r ≤
      modelVolume (-((2 * ρ) ^ 2)⁻¹) n (2 * ρ) * vol r)
    (_hw' : 0 < w') (hu : 0 < u) (hρ' : 0 < ρ') (hρ'u : ρ' ≤ 2 * u)
    (hvol' : vol u = w' * u ^ n)
    (hcross_lower : vol u * modelVolume (-(u ^ 2)⁻¹) n (ρ' / 2) ≤
      modelVolume (-(u ^ 2)⁻¹) n u * vol (ρ' / 2)) :
    (vol (2 * ρ) / (2 * ρ) ^ n ≤
        (modelVolume (-1) n 1 / euclideanUnitBallVolume n) * w) ∧
      (euclideanUnitBallVolume n / (2 ^ n * modelVolume (-1) n 1) * w' ≤
        vol ρ' / ρ' ^ n) :=
  ⟨volume_upper_at_modified_scale hn hvol_nonneg hr hρ hrρ hvol hcross_upper,
    volume_lower_at_modified_scale hn hmono hvol_nonneg hu hρ' hρ'u hvol' hcross_lower⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
