import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set intervalIntegral

namespace DifferentialGeometry.Analysis.ODE

theorem eq_zero_of_norm_deriv_le_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {K a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (ha : f a = 0) (hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ K * ‖f x‖) :
    ∀ x ∈ Icc a b, f x = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf hf' ha hbound

private theorem sq_eq_base_add_integral_of_indefinite
    {c d : ℝ → ℝ} {t₀ t : ℝ}
    (hd : IntervalIntegrable d volume t₀ t)
    (hc : ∀ x ∈ uIcc t₀ t, c x - c t₀ = ∫ r in t₀..x, d r) :
    c t ^ 2 = c t₀ ^ 2 + ∫ s in t₀..t, 2 * c s * d s := by
  set e : ℝ → ℝ := (fun _ : ℝ => c t₀) + fun τ => ∫ r in t₀..τ, d r with he_def
  have hce : ∀ x ∈ uIcc t₀ t, c x = e x := by
    intro x hx
    have := hc x hx
    simp only [he_def, Pi.add_apply]
    linarith [this]
  have h0mem : t₀ ∈ uIcc t₀ t := left_mem_uIcc
  have htmem : t ∈ uIcc t₀ t := right_mem_uIcc
  have hac_int : AbsolutelyContinuousOnInterval
      (fun τ => ∫ r in t₀..τ, d r) t₀ t :=
    hd.absolutelyContinuousOnInterval_intervalIntegral h0mem
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ => c t₀) t₀ t :=
    (LipschitzWith.const (c t₀)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hac_e : AbsolutelyContinuousOnInterval e t₀ t := by
    have := hac_const.add hac_int
    rw [he_def]
    exact this
  have hprod := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac_e hac_e
  have hae_deriv : ∀ᵐ x, x ∈ uIcc t₀ t → deriv e x = d x := by
    filter_upwards [hd.ae_hasDerivAt_integral] with x hx hxmem
    have hxd : HasDerivAt (fun τ => ∫ r in t₀..τ, d r) (d x) x :=
      hx hxmem t₀ h0mem
    have hee : HasDerivAt e (d x) x := by
      have := (hasDerivAt_const x (c t₀)).add hxd
      rw [he_def]
      simpa only [zero_add] using this
    exact hee.deriv
  have hcongr : (∫ x in t₀..t, deriv e x * e x + e x * deriv e x) =
      ∫ x in t₀..t, 2 * c x * d x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae' : ∀ᵐ x ∂(volume.restrict (uIoc t₀ t)),
        x ∈ uIcc t₀ t → deriv e x = d x :=
      ae_restrict_of_ae hae_deriv
    rw [ae_restrict_iff' measurableSet_uIoc] at hae'
    filter_upwards [hae'] with x hx hxmem
    have hxd : deriv e x = d x := hx hxmem (uIoc_subset_uIcc hxmem)
    have hxce : c x = e x := hce x (uIoc_subset_uIcc hxmem)
    rw [hxd, hxce]
    ring
  rw [hcongr] at hprod
  have hct : c t = e t := hce t htmem
  have hct₀ : c t₀ = e t₀ := hce t₀ h0mem
  rw [hct, hct₀]
  nlinarith [hprod]

theorem eq_zero_of_integral_deriv_eq_neg_mul
    {y d : ℝ → ℝ} {lam T : ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) T, y t = y 0 + ∫ τ in (0 : ℝ)..t, d τ)
    (hy0 : y 0 = 0)
    (hdint : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable d volume (0 : ℝ) t)
    (hd : ∀ᵐ τ ∂volume, τ ∈ Ioc (0 : ℝ) T → d τ = -lam * y τ)
    (hlam : 0 ≤ lam) :
    ∀ t ∈ Icc (0 : ℝ) T, y t = 0 := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hbase : y t = y 0 + ∫ τ in (0 : ℝ)..t, d τ := hy t ht
  have hsquare : y t ^ 2 = y 0 ^ 2 + ∫ τ in (0 : ℝ)..t, 2 * y τ * d τ := by
    refine sq_eq_base_add_integral_of_indefinite (hdint t ht) ?_
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) t := by
      simpa only [uIcc_of_le ht.1] using hx
    have hxT : x ∈ Icc (0 : ℝ) T :=
      ⟨hx'.1, hx'.2.trans ht.2⟩
    have hxhy := hy x hxT
    linarith
  have hsquare0 : y t ^ 2 = ∫ τ in (0 : ℝ)..t, 2 * y τ * d τ := by
    simpa only [hy0, pow_two, zero_mul, zero_add] using hsquare
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc (0 : ℝ) T :=
    fun τ hτ => ⟨hτ.1, hτ.2.trans ht.2⟩
  have hmode : ∀ᵐ τ ∂(volume.restrict (Ioc (0 : ℝ) t)), d τ = -lam * y τ := by
    have h' : ∀ᵐ τ ∂(volume.restrict (Ioc (0 : ℝ) T)), d τ = -lam * y τ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hd] with τ hτ hτmem
      exact hτ hτmem
    exact ae_restrict_of_ae_restrict_of_subset hsub h'
  have hint : (∫ τ in (0 : ℝ)..t, 2 * y τ * d τ) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hmode] with τ hτ
    rw [hτ]
    calc
      2 * y τ * (-lam * y τ) = -2 * lam * (y τ) ^ 2 := by ring
      _ ≤ 0 := by nlinarith [sq_nonneg (y τ), hlam]
  have hzsq : y t ^ 2 = 0 := le_antisymm (by linarith [hsquare0, hint]) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hzsq

end DifferentialGeometry.Analysis.ODE
