module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Measure

variable {X : Type*} [MeasurableSpace X]

private theorem integral_rpow_root_le_const_mul_of_pointwise
    {mu : Measure X} {u v : X → ℝ} {p C : ℝ}
    (hp : 0 < p) (hC : 0 ≤ C)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hiu : Integrable (fun x => u x ^ p) mu)
    (hiv : Integrable (fun x => v x ^ p) mu)
    (hle : ∀ᵐ x ∂mu, u x ≤ C * v x) :
    (∫ x, u x ^ p ∂mu) ^ (1 / p) ≤
      C * (∫ x, v x ^ p ∂mu) ^ (1 / p) := by
  have hpoint : ∀ᵐ x ∂mu, u x ^ p ≤ (C * v x) ^ p := by
    filter_upwards [hle] with x hx
    exact Real.rpow_le_rpow (hu x) hx hp.le
  have hCv : Integrable (fun x => (C * v x) ^ p) mu := by
    refine (hiv.const_mul (C ^ p)).congr (ae_of_all mu fun x => ?_)
    exact (Real.mul_rpow hC (hv x)).symm
  have hmoment : (∫ x, u x ^ p ∂mu) ≤ ∫ x, (C * v x) ^ p ∂mu :=
    integral_mono_ae hiu hCv hpoint
  have hmoment' : (∫ x, u x ^ p ∂mu) ≤ C ^ p * ∫ x, v x ^ p ∂mu := by
    calc
      (∫ x, u x ^ p ∂mu) ≤ ∫ x, (C * v x) ^ p ∂mu := hmoment
      _ = ∫ x, C ^ p * v x ^ p ∂mu := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact Real.mul_rpow hC (hv x)
      _ = C ^ p * ∫ x, v x ^ p ∂mu := integral_const_mul _ _
  have hP : 0 ≤ ∫ x, u x ^ p ∂mu :=
    integral_nonneg fun x => Real.rpow_nonneg (hu x) p
  have hV : 0 ≤ ∫ x, v x ^ p ∂mu :=
    integral_nonneg fun x => Real.rpow_nonneg (hv x) p
  have hroot := Real.rpow_le_rpow hP hmoment' (div_nonneg zero_le_one hp.le)
  calc
    (∫ x, u x ^ p ∂mu) ^ (1 / p) ≤
        (C ^ p * ∫ x, v x ^ p ∂mu) ^ (1 / p) := hroot
    _ = C * (∫ x, v x ^ p ∂mu) ^ (1 / p) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hC p) hV,
        ← Real.rpow_mul hC]
      rw [show p * (1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

theorem integral_rpow_le_exp_mul_integral_rpow_comp
    (mu : Measure (ℝ × X)) {a b center rate p : ℝ}
    (hrate : 0 ≤ rate) (hmu : ∀ᵐ z ∂mu, z.1 ∈ Ioc a b)
    (u : ℝ × X → ℝ) (hpos : ∀ z, 0 < u z) (hp : 0 < p)
    (hint : Integrable (fun z => u z ^ p) mu)
    (hint_comp : Integrable
      (fun z => (Real.exp (rate * z.1 - center) * u z) ^ p) mu) :
    (∫ z, u z ^ p ∂mu) ^ (1 / p) ≤
      Real.exp (center - rate * a) *
        (∫ z, (Real.exp (rate * z.1 - center) * u z) ^ p ∂mu) ^ (1 / p) := by
  have hC : 0 ≤ Real.exp (center - rate * a) := (Real.exp_pos _).le
  have hle : ∀ᵐ z ∂mu, u z ≤
      Real.exp (center - rate * a) * (Real.exp (rate * z.1 - center) * u z) := by
    filter_upwards [hmu] with z hz
    have hfactor : 0 ≤ rate * (z.1 - a) :=
      mul_nonneg hrate (sub_nonneg.mpr hz.1.le)
    have hone : 1 ≤ Real.exp (center - rate * a) *
        Real.exp (rate * z.1 - center) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      linarith
    calc
      u z = 1 * u z := (one_mul _).symm
      _ ≤ (Real.exp (center - rate * a) *
            Real.exp (rate * z.1 - center)) * u z :=
          mul_le_mul_of_nonneg_right hone (hpos z).le
      _ = Real.exp (center - rate * a) *
          (Real.exp (rate * z.1 - center) * u z) := by ring
  exact integral_rpow_root_le_const_mul_of_pointwise hp hC
    (fun z => (hpos z).le)
    (fun z => mul_nonneg (Real.exp_pos _).le (hpos z).le)
    hint hint_comp hle

theorem integral_rpow_root_inv_le_exp_mul_integral_rpow_root_comp
    (mu : Measure (ℝ × X)) {a b center rate p : ℝ}
    (hrate : 0 ≤ rate) (hmu : ∀ᵐ z ∂mu, z.1 ∈ Ioc a b)
    (u : ℝ × X → ℝ) (hpos : ∀ z, 0 < u z) (hp : 0 < p)
    (hint : Integrable (fun z => u z ^ (-p)) mu)
    (hint_comp : Integrable
      (fun z => (Real.exp (center - rate * z.1) * (u z)⁻¹) ^ p) mu) :
    (∫ z, u z ^ (-p) ∂mu) ^ (1 / p) ≤
      Real.exp (-center + rate * b) *
        (∫ z, (Real.exp (center - rate * z.1) * (u z)⁻¹) ^ p ∂mu) ^
          (1 / p) := by
  let uinv : ℝ × X → ℝ := fun z => (u z)⁻¹
  have hC : 0 ≤ Real.exp (-center + rate * b) := (Real.exp_pos _).le
  have hiu : Integrable (fun z => uinv z ^ p) mu := by
    refine hint.congr (ae_of_all mu fun z => ?_)
    exact Real.rpow_neg_eq_inv_rpow (u z) p
  have hle : ∀ᵐ z ∂mu, uinv z ≤
      Real.exp (-center + rate * b) *
        (Real.exp (center - rate * z.1) * uinv z) := by
    filter_upwards [hmu] with z hz
    have hfactor : 0 ≤ rate * (b - z.1) :=
      mul_nonneg hrate (sub_nonneg.mpr hz.2)
    have hone : 1 ≤ Real.exp (-center + rate * b) *
        Real.exp (center - rate * z.1) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      linarith
    calc
      uinv z = 1 * uinv z := (one_mul _).symm
      _ ≤ (Real.exp (-center + rate * b) *
            Real.exp (center - rate * z.1)) * uinv z :=
          mul_le_mul_of_nonneg_right hone (inv_nonneg.mpr (hpos z).le)
      _ = Real.exp (-center + rate * b) *
          (Real.exp (center - rate * z.1) * uinv z) := by ring
  have hmain := integral_rpow_root_le_const_mul_of_pointwise hp hC
    (fun z => inv_nonneg.mpr (hpos z).le)
    (fun z => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (hpos z).le))
    hiu hint_comp hle
  have hcongr : (∫ z, uinv z ^ p ∂mu) = ∫ z, u z ^ (-p) ∂mu := by
    apply integral_congr_ae
    filter_upwards [] with z
    exact (Real.rpow_neg_eq_inv_rpow (u z) p).symm
  rw [hcongr] at hmain
  simpa only [uinv] using hmain

end DifferentialGeometry.Analysis.Measure
