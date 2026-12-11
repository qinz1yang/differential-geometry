module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def radialFlow (t : ℝ) (x : E) : E :=
  Real.sqrt (1 - 2 * t / ‖x‖ ^ 2) • x

noncomputable def radialFlowField (y : E) : E :=
  -(‖y‖ ^ 2)⁻¹ • y

@[simp]
theorem radialFlow_zero (x : E) : radialFlow 0 x = x := by
  have h : Real.sqrt (1 - 2 * 0 / ‖x‖ ^ 2) = 1 := by norm_num
  rw [radialFlow, h, one_smul]

theorem radialFlow_norm_sq {t : ℝ} {x : E} (ht0 : 0 ≤ t) (ht : t ≤ ‖x‖ ^ 2 / 2) :
    ‖radialFlow t x‖ ^ 2 = ‖x‖ ^ 2 - 2 * t := by
  have hsq : 0 ≤ 1 - 2 * t / ‖x‖ ^ 2 := by
    have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hdiv : 2 * t / ‖x‖ ^ 2 ≤ 1 := by
      by_cases hx : ‖x‖ = 0
      · have ht' : t = 0 := by
          have : ‖x‖ ^ 2 = 0 := by rw [hx]; ring
          rw [this] at ht
          exact le_antisymm (by simpa using ht) ht0
        rw [ht', hx]
        norm_num
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
        have hx2pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
        rw [div_le_one hx2pos]
        nlinarith only [ht, hx2pos, ht0]
    nlinarith only [hdiv, ht0]
  rw [radialFlow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hsq]
  by_cases hx2 : ‖x‖ ^ 2 = 0
  · have ht' : t = 0 := by
      have hle : t ≤ 0 := by rw [hx2] at ht; simpa using ht
      linarith
    rw [ht', hx2]
    norm_num
  · rw [sub_mul, one_mul, div_mul_cancel₀ (2 * t) hx2]

theorem radialFlow_norm_sq_neg {t : ℝ} {x : E} (ht0 : 0 ≤ t) (hx : x ≠ 0) :
    ‖radialFlow (-t) x‖ ^ 2 = ‖x‖ ^ 2 + 2 * t := by
  have hx2pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsq : 0 ≤ 1 - 2 * (-t) / ‖x‖ ^ 2 := by
    have h2t : 0 ≤ 2 * t := by positivity
    have hdiv : 0 ≤ 2 * t / ‖x‖ ^ 2 := div_nonneg h2t (le_of_lt hx2pos)
    rw [show 1 - 2 * (-t) / ‖x‖ ^ 2 = 1 + 2 * t / ‖x‖ ^ 2 by ring]
    linarith
  rw [radialFlow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hsq]
  have hx2 : ‖x‖ ^ 2 ≠ 0 := ne_of_gt hx2pos
  rw [show 1 - 2 * (-t) / ‖x‖ ^ 2 = 1 + 2 * t / ‖x‖ ^ 2 by ring]
  rw [add_mul, one_mul, div_mul_cancel₀ (2 * t) hx2]

theorem radialFlow_ne_zero {t : ℝ} {x : E} (hx : x ≠ 0) (ht : 2 * t < ‖x‖ ^ 2) :
    radialFlow t x ≠ 0 := by
  have hx2pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hpos : 0 < 1 - 2 * t / ‖x‖ ^ 2 := by
    rw [sub_pos, div_lt_one hx2pos]
    exact ht
  have hs : 0 < Real.sqrt (1 - 2 * t / ‖x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  intro hzero
  have h := congrArg (fun v : E => (Real.sqrt (1 - 2 * t / ‖x‖ ^ 2))⁻¹ • v) hzero
  simp only [radialFlow, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, smul_zero] at h
  exact hx h

theorem radialFlow_add {s t : ℝ} {x : E} (hx : x ≠ 0) (ht : 2 * t < ‖x‖ ^ 2)
    (hst : 2 * (s + t) < ‖x‖ ^ 2) :
    radialFlow s (radialFlow t x) = radialFlow (s + t) x := by
  have hx2pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hbpos : 0 < ‖x‖ ^ 2 - 2 * t := by linarith
  have hu : 0 < 1 - 2 * t / ‖x‖ ^ 2 := by
    rw [sub_pos, div_lt_one hx2pos]
    exact ht
  have hnorm : ‖radialFlow t x‖ ^ 2 = ‖x‖ ^ 2 - 2 * t := by
    rw [radialFlow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (le_of_lt hu)]
    field_simp [ne_of_gt hx2pos]
  have hA : 0 ≤ 1 - 2 * s / (‖x‖ ^ 2 - 2 * t) := by
    have hlt : 2 * s / (‖x‖ ^ 2 - 2 * t) < 1 := by
      rw [div_lt_one hbpos]
      linarith
    linarith
  have hB : 0 ≤ (‖x‖ ^ 2 - 2 * t) / ‖x‖ ^ 2 := le_of_lt (div_pos hbpos hx2pos)
  have hmul : (1 - 2 * s / (‖x‖ ^ 2 - 2 * t)) * ((‖x‖ ^ 2 - 2 * t) / ‖x‖ ^ 2) =
      1 - 2 * (s + t) / ‖x‖ ^ 2 := by
    field_simp [ne_of_gt hx2pos, ne_of_gt hbpos]
    ring
  have hsqrt_t : Real.sqrt (1 - 2 * t / ‖x‖ ^ 2) =
      Real.sqrt ((‖x‖ ^ 2 - 2 * t) / ‖x‖ ^ 2) := by
    congr 1
    field_simp [ne_of_gt hx2pos]
  have h1 : Real.sqrt (1 - 2 * s / ‖radialFlow t x‖ ^ 2) =
      Real.sqrt (1 - 2 * s / (‖x‖ ^ 2 - 2 * t)) := by rw [hnorm]
  have h2 : radialFlow t x = Real.sqrt (1 - 2 * t / ‖x‖ ^ 2) • x := rfl
  change Real.sqrt (1 - 2 * s / ‖radialFlow t x‖ ^ 2) • radialFlow t x =
    Real.sqrt (1 - 2 * (s + t) / ‖x‖ ^ 2) • x
  rw [h1, h2, hsqrt_t, smul_smul, ← Real.sqrt_mul hA, hmul]

theorem radialFlow_rev {t : ℝ} {x : E} (hx : x ≠ 0) (ht : 2 * t < ‖x‖ ^ 2) :
    radialFlow (-t) (radialFlow t x) = x := by
  have hx2pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h := radialFlow_add (s := -t) (t := t) hx ht
    (by linarith : 2 * (-t + t) < ‖x‖ ^ 2)
  simpa using h

theorem hasDerivAt_radialFlow {t : ℝ} {x : E} (hx : x ≠ 0) (ht : 2 * t < ‖x‖ ^ 2) :
    HasDerivAt (fun s : ℝ => radialFlow s x) (radialFlowField (radialFlow t x)) t := by
  have hx2pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hu : 0 < 1 - 2 * t / ‖x‖ ^ 2 := by
    rw [sub_pos, div_lt_one hx2pos]
    exact ht
  have hlin : HasDerivAt (fun s : ℝ => 2 * s / ‖x‖ ^ 2) (2 / ‖x‖ ^ 2) t := by
    have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      exact (((hasDerivAt_const (c := (2 : ℝ)) t).mul
        (hasDerivAt_id t)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
    simpa using (hmul.div_const (‖x‖ ^ 2))
  have hinner : HasDerivAt (fun s : ℝ => 1 - 2 * s / ‖x‖ ^ 2) (-(2 / ‖x‖ ^ 2)) t := by
    exact ((((hasDerivAt_const (c := (1 : ℝ)) t).sub hlin).congr_deriv
      (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (1 - 2 * s / ‖x‖ ^ 2))
      (1 / (2 * Real.sqrt (1 - 2 * t / ‖x‖ ^ 2)) * (-(2 / ‖x‖ ^ 2))) t := by
    exact ((Real.hasDerivAt_sqrt (ne_of_gt hu)).comp t hinner).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hmain : HasDerivAt (fun s : ℝ => Real.sqrt (1 - 2 * s / ‖x‖ ^ 2) • x)
      ((1 / (2 * Real.sqrt (1 - 2 * t / ‖x‖ ^ 2)) * (-(2 / ‖x‖ ^ 2))) • x) t :=
    hsqrt.smul_const x
  have hnorm : ‖radialFlow t x‖ ^ 2 = ‖x‖ ^ 2 * (1 - 2 * t / ‖x‖ ^ 2) := by
    rw [radialFlow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (le_of_lt hu)]
    ring
  have hfield : radialFlowField (radialFlow t x) =
      (1 / (2 * Real.sqrt (1 - 2 * t / ‖x‖ ^ 2)) * (-(2 / ‖x‖ ^ 2))) • x := by
    have scalar_id : ∀ c u s : ℝ, c ≠ 0 → s ≠ 0 → s ^ 2 = u →
        -(c * u)⁻¹ * s = 1 / (2 * s) * (-(2 / c)) := by
      intro c u s hc hs' hsu
      subst hsu
      field_simp [hc, hs']
    set s : ℝ := Real.sqrt (1 - 2 * t / ‖x‖ ^ 2) with hsdef
    have hs : s ≠ 0 := by
      rw [hsdef]
      exact ne_of_gt (Real.sqrt_pos.mpr hu)
    have hsu : s ^ 2 = 1 - 2 * t / ‖x‖ ^ 2 := by
      rw [hsdef]
      exact Real.sq_sqrt hu.le
    rw [radialFlowField, hnorm, radialFlow, hsdef, smul_smul]
    congr 1
    exact scalar_id _ _ _ (ne_of_gt hx2pos) hs hsu
  exact hmain.congr_deriv hfield.symm

theorem radialFlowField_eq_neg_smul (y : E) :
    radialFlowField y = -(‖y‖ ^ 2)⁻¹ • y := rfl

theorem hasDerivAt_radialFlow_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} {x : E} (hx : x ≠ 0) (ht : 2 * t < ‖x‖ ^ 2) (L : E →L[ℝ] F) :
    HasDerivAt (fun s : ℝ => L (radialFlow s x)) (L (radialFlowField (radialFlow t x))) t := by
  have h := (L.hasFDerivAt.comp t (hasDerivAt_radialFlow hx ht).hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using h

end

end DifferentialGeometry.Analysis
