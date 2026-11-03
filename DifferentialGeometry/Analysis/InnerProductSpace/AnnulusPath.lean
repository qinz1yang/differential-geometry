module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DifferentialGeometry.Analysis.InnerProductSpace.Interpolation

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace

set_option autoImplicit false

private theorem radial_affine_interpolation_lower_bound {a m q : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (hm1 : 1 ≤ m) (hq0 : 0 ≤ q)
    (hqsq : m ^ 2 - a ≤ q ^ 2) : m ≤ (1 + a) * q := by
  have ha2 : a ^ 2 ≤ a / 4 := by
    have h := mul_le_mul_of_nonneg_left ha1 ha0
    nlinarith only [h]
  have hfactor : (1 + a) ^ 2 ≤ 2 + a := by
    nlinarith only [ha1, ha2]
  have hm2 : 1 ≤ m ^ 2 := by nlinarith only [hm1]
  have hscaled : (1 + a) ^ 2 ≤ (2 + a) * m ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hm2 (by linarith only [ha0] : 0 ≤ 2 + a)
    exact hfactor.trans (by simpa only [mul_one] using h)
  have key : 0 ≤ a * ((2 + a) * m ^ 2 - (1 + a) ^ 2) :=
    mul_nonneg ha0 (sub_nonneg.mpr hscaled)
  have hmul := mul_le_mul_of_nonneg_left hqsq (sq_nonneg (1 + a))
  have hsq : m ^ 2 ≤ ((1 + a) * q) ^ 2 := by
    rw [mul_pow]
    nlinarith only [key, hmul]
  exact (pow_le_pow_iff_left₀ (by linarith only [hm1])
    (mul_nonneg (by linarith only [ha0]) hq0) two_ne_zero).mp hsq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_cos_parameter (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - Real.cos (Real.pi * t)) / 2)
      (Real.pi * Real.sin (Real.pi * t) / 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * t) * (Real.pi * 1)) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  convert (h1.const_sub 1).div_const 2 using 1
  ring

private theorem hasDerivAt_radial_affine_interpolation (x z : E) (h τ : ℝ) :
    HasDerivAt (fun τ : ℝ => (1 + h ^ 2 * (τ * (1 - τ))) • (x + τ • (z - x)))
      ((h ^ 2 * (1 - 2 * τ)) • (x + τ • (z - x)) +
        (1 + h ^ 2 * (τ * (1 - τ))) • (z - x)) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => τ * (1 - τ)) (1 * (1 - τ) + τ * (0 - 1)) τ :=
    (hasDerivAt_id' τ).mul ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ))
  have hA : HasDerivAt (fun τ : ℝ => 1 + h ^ 2 * (τ * (1 - τ))) (h ^ 2 * (1 - 2 * τ)) τ := by
    convert (h1.const_mul (h ^ 2)).const_add 1 using 1
    ring
  have hq : HasDerivAt (fun τ : ℝ => x + τ • (z - x)) (z - x) τ := by
    simpa using ((hasDerivAt_id' τ).smul_const (z - x)).const_add x
  convert hA.smul hq using 1
  exact add_comm _ _

theorem norm_smul_affine_interpolation_bounds {x z : E} {R m τ : ℝ}
    (hxR : ‖x‖ ≤ R) (hzR : ‖z‖ ≤ R) (hm1 : 1 ≤ m) (hmx : m ≤ ‖x‖) (hmz : m ≤ ‖z‖)
    (hh : ‖z - x‖ ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    m ≤ ‖(1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (x + τ • (z - x))‖ ∧
    ‖(1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (x + τ • (z - x))‖ ≤
      (1 + ‖z - x‖ ^ 2 / 4) * R ∧
    ‖(‖z - x‖ ^ 2 * (1 - 2 * τ)) • (x + τ • (z - x)) +
        (1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (z - x)‖ ≤ ‖z - x‖ * (R + 2) := by
  set h : ℝ := ‖z - x‖ with hh_def
  have hh' : h ≤ 1 := by
    rw [hh_def]
    exact hh
  have hh0 : 0 ≤ h := by
    rw [hh_def]
    exact norm_nonneg _
  have hs0 : 0 ≤ τ * (1 - τ) := mul_nonneg hτ0 (sub_nonneg.mpr hτ1)
  have hs1 : τ * (1 - τ) ≤ 1 / 4 := by nlinarith only [sq_nonneg (τ - 1 / 2)]
  have hhh : h ^ 2 ≤ h := by nlinarith only [hh0, hh']
  have hh2 : h ^ 2 ≤ 1 := hhh.trans hh'
  set q : E := x + τ • (z - x) with hq_def
  have hqR : ‖q‖ ≤ R := by
    have hq : q = (1 - τ) • x + τ • z := by
      rw [hq_def, smul_sub, sub_smul, one_smul]
      abel
    rw [hq]
    calc ‖(1 - τ) • x + τ • z‖ ≤ ‖(1 - τ) • x‖ + ‖τ • z‖ := norm_add_le _ _
      _ = (1 - τ) * ‖x‖ + τ * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ1),
            Real.norm_of_nonneg hτ0]
      _ ≤ (1 - τ) * R + τ * R := by
          exact add_le_add (mul_le_mul_of_nonneg_left hxR (sub_nonneg.mpr hτ1))
            (mul_le_mul_of_nonneg_left hzR hτ0)
      _ = R := by ring
  have hq2 : ‖q‖ ^ 2 =
      (1 - τ) * ‖x‖ ^ 2 + τ * ‖z‖ ^ 2 - τ * (1 - τ) * h ^ 2 := by
    rw [hq_def, hh_def]
    exact norm_add_smul_sub_sq x z τ
  set a : ℝ := h ^ 2 * (τ * (1 - τ)) with ha_def
  have ha0 : 0 ≤ a := by
    rw [ha_def]
    exact mul_nonneg (sq_nonneg _) hs0
  have ha1 : a ≤ 1 / 4 := by
    rw [ha_def]
    calc h ^ 2 * (τ * (1 - τ)) ≤ (1 : ℝ) * (1 / 4) :=
        mul_le_mul hh2 hs1 hs0 (by norm_num)
      _ = 1 / 4 := by norm_num
  have hA' : 1 + a ≤ 1 + h ^ 2 / 4 := by
    rw [ha_def]
    have h := mul_le_mul_of_nonneg_left hs1 (sq_nonneg h)
    linarith only [h]
  have hFn : ‖(1 + a) • q‖ = (1 + a) * ‖q‖ := by
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one ha0)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hFn]
    have hx2 : m ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (le_trans zero_le_one hm1) hmx 2
    have hz2 : m ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (le_trans zero_le_one hm1) hmz 2
    have hqsq : m ^ 2 - a ≤ ‖q‖ ^ 2 := by
      rw [hq2, ha_def]
      have h1 := mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr hτ1)
      have h2 := mul_le_mul_of_nonneg_left hz2 hτ0
      nlinarith only [h1, h2]
    exact radial_affine_interpolation_lower_bound ha0 ha1 hm1 (norm_nonneg _) hqsq
  · rw [hFn]
    exact mul_le_mul hA' hqR (norm_nonneg _) (by positivity)
  · have habs : |1 - 2 * τ| ≤ 1 := abs_le.mpr ⟨by linarith only [hτ0, hτ1], by linarith only [hτ0, hτ1]⟩
    calc ‖(h ^ 2 * (1 - 2 * τ)) • q + (1 + a) • (z - x)‖
        ≤ ‖(h ^ 2 * (1 - 2 * τ)) • q‖ + ‖(1 + a) • (z - x)‖ := norm_add_le _ _
      _ = h ^ 2 * |1 - 2 * τ| * ‖q‖ + (1 + a) * h := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (sq_nonneg _),
            abs_of_nonneg (add_nonneg zero_le_one ha0), hh_def]
      _ ≤ h * (R + 2) := by
          have h1 : h ^ 2 * |1 - 2 * τ| ≤ h ^ 2 :=
            mul_le_of_le_one_right (sq_nonneg _) habs
          have h2 : h ^ 2 * |1 - 2 * τ| * ‖q‖ ≤ h * R :=
            mul_le_mul (h1.trans hhh) hqR (norm_nonneg _) hh0
          have h3 : (1 + a) * h ≤ 2 * h :=
            mul_le_mul_of_nonneg_right (by linarith only [ha1]) hh0
          linarith only [h2, h3]

theorem exists_contDiff_path_in_annulus {x z : E} {R m : ℝ}
    (hxR : ‖x‖ ≤ R) (hzR : ‖z‖ ≤ R) (hm1 : 1 ≤ m) (hmx : m ≤ ‖x‖) (hmz : m ≤ ‖z‖)
    (hh : ‖z - x‖ ≤ 1) :
    ∃ p : ℝ → E, ContDiff ℝ ∞ p ∧ p 0 = x ∧ p 1 = z ∧
      ∀ t, m ≤ ‖p t‖ ∧ ‖p t‖ ≤ (1 + ‖z - x‖ ^ 2 / 4) * R ∧
        ∃ V : E, HasDerivAt p V t ∧
          ‖V‖ ≤ Real.pi / 2 * (‖z - x‖ * (R + 2)) := by
  let θ : ℝ → ℝ := fun t => (1 - Real.cos (Real.pi * t)) / 2
  have hθ0 (t : ℝ) : 0 ≤ θ t := by
    have := Real.cos_le_one (Real.pi * t)
    change 0 ≤ (1 - Real.cos (Real.pi * t)) / 2
    linarith
  have hθ1 (t : ℝ) : θ t ≤ 1 := by
    have := Real.neg_one_le_cos (Real.pi * t)
    change (1 - Real.cos (Real.pi * t)) / 2 ≤ 1
    linarith
  let F : ℝ → E := fun τ => (1 + ‖z - x‖ ^ 2 * (τ * (1 - τ))) • (x + τ • (z - x))
  have hθs : ContDiff ℝ ∞ θ :=
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const 2
  have hFs : ContDiff ℝ ∞ F :=
    (contDiff_const.add (contDiff_const.mul
      (contDiff_id.mul (contDiff_const.sub contDiff_id)))).smul
        (contDiff_const.add (contDiff_id.smul contDiff_const))
  refine ⟨F ∘ θ, hFs.comp hθs, ?_, ?_, fun t => ?_⟩
  · have h0 : θ 0 = 0 := by
      change (1 - Real.cos (Real.pi * 0)) / 2 = 0
      simp
    change F (θ 0) = x
    rw [h0]
    change (1 + ‖z - x‖ ^ 2 * (0 * (1 - 0))) • (x + (0 : ℝ) • (z - x)) = x
    simp
  · have h1 : θ 1 = 1 := by
      change (1 - Real.cos (Real.pi * 1)) / 2 = 1
      rw [mul_one, Real.cos_pi]
      norm_num
    change F (θ 1) = z
    rw [h1]
    change (1 + ‖z - x‖ ^ 2 * (1 * (1 - 1))) • (x + (1 : ℝ) • (z - x)) = z
    simp
  · obtain ⟨hlo, hhi, hder⟩ :=
      norm_smul_affine_interpolation_bounds hxR hzR hm1 hmx hmz hh (hθ0 t) (hθ1 t)
    refine ⟨hlo, hhi, (Real.pi * Real.sin (Real.pi * t) / 2) •
      ((‖z - x‖ ^ 2 * (1 - 2 * θ t)) • (x + θ t • (z - x)) +
        (1 + ‖z - x‖ ^ 2 * (θ t * (1 - θ t))) • (z - x)), ?_, ?_⟩
    · exact (hasDerivAt_radial_affine_interpolation x z ‖z - x‖ (θ t)).scomp t
        (hasDerivAt_cos_parameter t)
    · have hth : |Real.pi * Real.sin (Real.pi * t) / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (Real.pi * t)) Real.pi_pos.le
        linarith
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hth hder (norm_nonneg _) (by positivity)
