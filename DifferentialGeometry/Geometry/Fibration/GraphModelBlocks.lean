module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import DifferentialGeometry.Analysis.Calculus.AnnularCutoff
public import DifferentialGeometry.Analysis.Calculus.ScaledCutoffBlock
public import DifferentialGeometry.Analysis.Calculus.CompositionBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartCutoffProfiles

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

section Pointwise

theorem modelBlock_pointwise_c1_sub_le {W : ℝ → WithLp 2 (ℝ × ℝ)} (hW : ContDiff ℝ 2 W)
    {B θ u v du dv : ℝ} (hB : 0 ≤ B) (hfirst : ∀ y, ‖fderiv ℝ W y‖ ≤ B)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) (hθ1 : θ ≤ 1) (huv : |u - v| ≤ θ)
    (hd : |du - dv| ≤ θ) (hdv : |dv| ≤ 2) :
    ‖W u - W v‖ ≤ 4 * B * θ ∧ ‖fderiv ℝ W u du - fderiv ℝ W v dv‖ ≤ 4 * B * θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans huv
  have hθ1' : θ ≤ 1 := hθ1
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hDW : Differentiable ℝ (fderiv ℝ W) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  let U : ℝ → ℝ := fun t => u + t * du
  let V : ℝ → ℝ := fun t => v + t * dv
  have hU : fderiv ℝ U 0 = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) du := by
    rw [show U = fun t : ℝ => u + t • du by funext t; simp [U]]
    rw [fderiv_const_add, fderiv_smul_const differentiableAt_id,
      show (fun t : ℝ => t) = id by rfl, fderiv_id]
  have hV : fderiv ℝ V 0 = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dv := by
    rw [show V = fun t : ℝ => v + t • dv by funext t; simp [V]]
    rw [fderiv_const_add, fderiv_smul_const differentiableAt_id,
      show (fun t : ℝ => t) = id by rfl, fderiv_id]
  have hUdiff : DifferentiableAt ℝ U 0 := by
    rw [show U = fun t : ℝ => u + t • du by funext t; simp [U]]
    fun_prop
  have hVdiff : DifferentiableAt ℝ V 0 := by
    rw [show V = fun t : ℝ => v + t • dv by funext t; simp [V]]
    fun_prop
  have hvalue : ‖U 0 - V 0‖ ≤ θ := by
    simpa [U, V, Real.norm_eq_abs] using huv
  have hderiv : ‖fderiv ℝ U 0 - fderiv ℝ V 0‖ ≤ θ := by
    rw [hU, hV, show
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) du -
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dv =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (du - dv) by
      ext
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_sub]]
    calc
      ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (du - dv)‖ =
          ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖du - dv‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ 1 * ‖du - dv‖ :=
        mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖du - dv‖ := one_mul _
      _ ≤ θ := by simpa [Real.norm_eq_abs] using hd
  have hDV : ‖fderiv ℝ V 0‖ ≤ 2 := by
    rw [hV]
    calc
      ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dv‖ =
          ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖dv‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ 1 * ‖dv‖ :=
        mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖dv‖ := one_mul _
      _ ≤ 2 := by simpa [Real.norm_eq_abs] using hdv
  have hmain := c1_comp_sub_le_of_derivative_bounds
    (W := W) (U := U) (V := V) (x := 0) hWd hDW hUdiff hVdiff
    hB hB (by norm_num) hθ0 hfirst hsecond hvalue hderiv hDV
  have hbound : max ‖W (U 0) - W (V 0)‖
      ‖fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0‖ ≤ 4 * B * θ :=
    hmain.trans (by nlinarith [mul_nonneg hB hθ0, hθ1'])
  have happly : (fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0) 1 =
      fderiv ℝ W u du - fderiv ℝ W v dv := by
    rw [sub_apply, fderiv_comp 0 (hWd (U 0)) hUdiff,
      fderiv_comp 0 (hWd (V 0)) hVdiff, hU, hV]
    simp [U, V]
  constructor
  · simpa [U, V] using (le_max_left _ _).trans hbound
  · have hcomp : ‖fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0‖ ≤ 4 * B * θ :=
      (le_max_right _ _).trans hbound
    rw [← happly]
    have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0) (1 : ℝ)
    simp only [norm_one, mul_one] at hle
    exact hle.trans hcomp

end Pointwise

section Slim

theorem exists_sgpProfileBound : ∃ P : ℝ, 1 ≤ P ∧
    (∀ t, ‖fderiv ℝ slimCutoffProfile t‖ ≤ P) ∧
      ∀ t, ‖fderiv ℝ (fderiv ℝ slimCutoffProfile) t‖ ≤ P :=
  exists_derivative_bounds_of_constant_tails
    ((contDiff_intervalPlateauProfile (-89 / 10 : ℝ) (-8) 8 (89 / 10)).of_le (by simp) :
      ContDiff ℝ 2 slimCutoffProfile)
    (fun x hx => intervalPlateauProfile_zero_left (a := (-89 / 10 : ℝ)) (b := -8) (c := 8)
      (d := 89 / 10) (by norm_num) hx)
    (fun x hx => intervalPlateauProfile_zero_right (a := (-89 / 10 : ℝ)) (b := -8) (c := 8)
      (d := 89 / 10) (by norm_num) hx)

def sgpProfileBound : ℝ := Classical.choose exists_sgpProfileBound

theorem sgpProfileBound_spec : 1 ≤ sgpProfileBound ∧
    (∀ t, ‖fderiv ℝ slimCutoffProfile t‖ ≤ sgpProfileBound) ∧
      ∀ t, ‖fderiv ℝ (fderiv ℝ slimCutoffProfile) t‖ ≤ sgpProfileBound :=
  Classical.choose_spec exists_sgpProfileBound

def sgpProfile (ℓ z : ℝ) : ℝ := slimCutoffProfile (z / ℓ)

theorem sgpProfile_eq_comp (ℓ : ℝ) :
    sgpProfile ℓ = slimCutoffProfile ∘ (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
  funext z
  simp [sgpProfile, div_eq_inv_mul]

theorem contDiff_sgpProfile (ℓ : ℝ) : ContDiff ℝ ∞ (sgpProfile ℓ) := by
  rw [sgpProfile_eq_comp]
  exact (contDiff_intervalPlateauProfile (-89 / 10 : ℝ) (-8) 8 (89 / 10)).comp
    (ContinuousLinearMap.contDiff _)

theorem sgpProfile_eq_one {ℓ z : ℝ} (hℓ : 0 < ℓ) (hz : |z| ≤ 8 * ℓ) : sgpProfile ℓ z = 1 := by
  have h : |z / ℓ| ≤ 8 := by
    rw [abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]
    exact hz
  exact intervalPlateauProfile_one (by norm_num) (by norm_num)
    ⟨by linarith [neg_abs_le (z / ℓ)], by linarith [le_abs_self (z / ℓ)]⟩

theorem sgpProfile_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ x, sgpProfile ℓ x ∈ Icc 0 1) ∧
    tsupport (sgpProfile ℓ) ⊆ Metric.closedBall 0 (9 * ℓ) ∧
    (∀ x, ‖fderiv ℝ (sgpProfile ℓ) x‖ ≤ sgpProfileBound * ℓ⁻¹) ∧
    ∀ x, ‖fderiv ℝ (fderiv ℝ (sgpProfile ℓ)) x‖ ≤ sgpProfileBound * ℓ⁻¹ ^ 2 := by
  obtain ⟨hP, hf1, hf2⟩ := sgpProfileBound_spec
  have hL : ‖(ℓ⁻¹ • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)‖ ≤ ℓ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hℓ)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (inv_nonneg.mpr hℓ.le)).trans_eq (mul_one _)
  have hd (x : ℝ) := linear_precomp_derivative_bounds (ℓ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ((contDiff_intervalPlateauProfile (-89 / 10 : ℝ) (-8) 8 (89 / 10)).of_le (by simp) :
      ContDiff ℝ 2 slimCutoffProfile) (inv_nonneg.mpr hℓ.le) (by linarith)
    (by linarith) hL hf1 hf2 x
  refine ⟨fun x => intervalPlateauProfile_mem_Icc _ _ _ _ _, ?_, ?_, ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra h
    apply hx
    have hx' : 9 < |x / ℓ| := by
      rw [abs_div, abs_of_pos hℓ, lt_div_iff₀ hℓ]
      exact lt_of_not_ge h
    rcases lt_abs.mp hx' with h1 | h1
    · exact intervalPlateauProfile_zero_right (by norm_num) (by linarith)
    · exact intervalPlateauProfile_zero_left (by norm_num) (by linarith)
  · intro x
    rw [sgpProfile_eq_comp]
    exact (hd x).1
  · intro x
    rw [sgpProfile_eq_comp]
    exact (hd x).2

def sgpModelBlock (ℓ s : ℝ) : ℝ → WithLp 2 (ℝ × ℝ) :=
  scaledCutoffBlock s (sgpProfile ℓ)

theorem sgpModelBlock_apply (ℓ s x : ℝ) :
    sgpModelBlock ℓ s x =
      WithLp.toLp 2 (slimCutoffProfile (x / (s * ℓ)) * x,
        s * slimCutoffProfile (x / (s * ℓ))) := by
  have h : x / (s * ℓ) = s⁻¹ * x / ℓ := by ring
  rw [h]
  rfl

theorem contDiff_sgpModelBlock (ℓ s : ℝ) : ContDiff ℝ ∞ (sgpModelBlock ℓ s) :=
  contDiff_scaledCutoffBlock (contDiff_sgpProfile ℓ) s

theorem sgpModelBlock_derivative_bounds {ℓ s : ℝ} (hℓ : 1 ≤ ℓ) (hs : 99 / 100 ≤ s) (x : ℝ) :
    ‖fderiv ℝ (sgpModelBlock ℓ s) x‖ ≤ 50 * (sgpProfileBound + 1) ∧
      ‖fderiv ℝ (fderiv ℝ (sgpModelBlock ℓ s)) x‖ ≤ 50 * (sgpProfileBound + 1) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hs0 : 0 < s := by linarith
  have hP := sgpProfileBound_spec.1
  set P := sgpProfileBound
  obtain ⟨hval, hsupp, hfirst, hsecond⟩ := sgpProfile_bounds hℓ0
  have hinv : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
  have hinv0 : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr hℓ0.le
  have h := scaledCutoffBlock_derivative_bounds
    ((contDiff_sgpProfile ℓ).of_le (by simp)) hs0 (by positivity)
    (by positivity) (by positivity) hval hsupp hfirst hsecond x
  have hmul : ℓ * ℓ⁻¹ = 1 := mul_inv_cancel₀ hℓ0.ne'
  constructor
  · refine h.1.trans ?_
    have : (9 * ℓ + 1) * (P * ℓ⁻¹) = 9 * P + P * ℓ⁻¹ := by
      rw [add_mul, mul_comm P, ← mul_assoc, mul_assoc 9, hmul]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hinv (by linarith : (0 : ℝ) ≤ P)]
  · refine h.2.trans ?_
    rw [div_le_iff₀ hs0]
    have : 2 * (P * ℓ⁻¹) + (9 * ℓ + 1) * (P * ℓ⁻¹ ^ 2) = 11 * P * ℓ⁻¹ + P * ℓ⁻¹ ^ 2 := by
      have : ℓ * ℓ⁻¹ ^ 2 = ℓ⁻¹ := by rw [sq, ← mul_assoc, hmul, one_mul]
      calc 2 * (P * ℓ⁻¹) + (9 * ℓ + 1) * (P * ℓ⁻¹ ^ 2)
          = 2 * (P * ℓ⁻¹) + 9 * P * (ℓ * ℓ⁻¹ ^ 2) + P * ℓ⁻¹ ^ 2 := by ring
        _ = 11 * P * ℓ⁻¹ + P * ℓ⁻¹ ^ 2 := by rw [this]; ring
    rw [this]
    have h1 : P * ℓ⁻¹ ≤ P := by nlinarith
    have h2 : P * ℓ⁻¹ ^ 2 ≤ P := by
      nlinarith [mul_le_mul hinv hinv hinv0 (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith

theorem sgpModelBlock_c1_comp_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ℓ s : ℝ} (hℓ : 1 ≤ ℓ) (hs : 99 / 100 ≤ s) {U V : X → ℝ} {x : X}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) {θ : ℝ} (hθ : 0 ≤ θ)
    (hclose : ‖U x - V x‖ ≤ θ) (hDclose : ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ θ)
    (hDV : ‖fderiv ℝ V x‖ ≤ 2) :
    max ‖sgpModelBlock ℓ s (U x) - sgpModelBlock ℓ s (V x)‖
      ‖fderiv ℝ (sgpModelBlock ℓ s ∘ U) x - fderiv ℝ (sgpModelBlock ℓ s ∘ V) x‖ ≤
      200 * (sgpProfileBound + 1) * θ := by
  have hP := sgpProfileBound_spec.1
  have hW := contDiff_sgpModelBlock ℓ s
  have hDW : Differentiable ℝ (fderiv ℝ (sgpModelBlock ℓ s)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (hW.of_le (by simp))).2.2.differentiable
      (by norm_num)
  have hb (y : ℝ) := sgpModelBlock_derivative_bounds hℓ hs y
  refine (c1_comp_sub_le_of_derivative_bounds (hW.differentiable (by simp))
    hDW hU hV (by linarith) (by linarith) (by norm_num) hθ
    (fun y => (hb y).1) (fun y => (hb y).2) hclose hDclose hDV).trans ?_
  nlinarith

end Slim

section Zero

theorem exists_zeroProfileBound : ∃ P : ℝ, 1 ≤ P ∧
    (∀ t, ‖fderiv ℝ (annularCutoff cutoffProfile) t‖ ≤ P) ∧
      ∀ t, ‖fderiv ℝ (fderiv ℝ (annularCutoff cutoffProfile)) t‖ ≤ P :=
  exists_derivative_bounds_of_constant_tails (a := 1 / 5) (b := 9 / 10)
    ((annularCutoff_contDiff cutoffProfile_contDiff).of_le (by simp))
    (fun x hx => annularCutoff_eq_zero_of_le (fun t ht => cutoffProfile_eq_zero ht) hx)
    (fun x hx => annularCutoff_eq_zero_of_ge (fun t ht => cutoffProfile_eq_zero ht) hx)

def zeroProfileBound : ℝ := Classical.choose exists_zeroProfileBound

theorem zeroProfileBound_spec : 1 ≤ zeroProfileBound ∧
    (∀ t, ‖fderiv ℝ (annularCutoff cutoffProfile) t‖ ≤ zeroProfileBound) ∧
      ∀ t, ‖fderiv ℝ (fderiv ℝ (annularCutoff cutoffProfile)) t‖ ≤ zeroProfileBound :=
  Classical.choose_spec exists_zeroProfileBound

theorem tsupport_annularCutoff_subset_closedBall :
    tsupport (annularCutoff cutoffProfile) ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  by_contra h
  apply hx
  rcases lt_abs.mp (lt_of_not_ge h) with h1 | h1
  · exact annularCutoff_eq_zero_of_ge (fun t ht => cutoffProfile_eq_zero ht) (by linarith)
  · exact annularCutoff_eq_zero_of_le (fun t ht => cutoffProfile_eq_zero ht) (by linarith)

def zeroModelBlock (s : ℝ) : ℝ → WithLp 2 (ℝ × ℝ) :=
  scaledCutoffBlock s (annularCutoff cutoffProfile)

theorem zeroModelBlock_apply (s x : ℝ) :
    zeroModelBlock s x =
      WithLp.toLp 2 (annularCutoff cutoffProfile (s⁻¹ * x) * x,
        s * annularCutoff cutoffProfile (s⁻¹ * x)) :=
  rfl

theorem contDiff_zeroModelBlock (s : ℝ) : ContDiff ℝ ∞ (zeroModelBlock s) :=
  contDiff_scaledCutoffBlock (annularCutoff_contDiff cutoffProfile_contDiff) s

theorem zeroModelBlock_derivative_bounds {s : ℝ} (hs : 1 ≤ s) (x : ℝ) :
    ‖fderiv ℝ (zeroModelBlock s) x‖ ≤ 50 * (zeroProfileBound + 1) ∧
      ‖fderiv ℝ (fderiv ℝ (zeroModelBlock s)) x‖ ≤ 50 * (zeroProfileBound + 1) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨hP, hf1, hf2⟩ := zeroProfileBound_spec
  have h := scaledCutoffBlock_derivative_bounds
    ((annularCutoff_contDiff cutoffProfile_contDiff).of_le (by simp)) hs0 zero_le_one
    (by linarith) (by linarith)
    (annularCutoff_mem_Icc cutoffProfile_mem_Icc) tsupport_annularCutoff_subset_closedBall hf1 hf2
    x
  constructor
  · refine h.1.trans ?_
    linarith
  · refine h.2.trans ?_
    rw [div_le_iff₀ hs0]
    nlinarith

theorem zeroModelBlock_c1_comp_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : ℝ} (hs : 1 ≤ s) {U V : X → ℝ} {x : X}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) {θ : ℝ} (hθ : 0 ≤ θ)
    (hclose : ‖U x - V x‖ ≤ θ) (hDclose : ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ θ)
    (hDV : ‖fderiv ℝ V x‖ ≤ 2) :
    max ‖zeroModelBlock s (U x) - zeroModelBlock s (V x)‖
      ‖fderiv ℝ (zeroModelBlock s ∘ U) x - fderiv ℝ (zeroModelBlock s ∘ V) x‖ ≤
      200 * (zeroProfileBound + 1) * θ := by
  have hP := zeroProfileBound_spec.1
  have hW := contDiff_zeroModelBlock s
  have hDW : Differentiable ℝ (fderiv ℝ (zeroModelBlock s)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp (hW.of_le (by simp))).2.2.differentiable
      (by norm_num)
  have hb (y : ℝ) := zeroModelBlock_derivative_bounds hs y
  refine (c1_comp_sub_le_of_derivative_bounds (hW.differentiable (by simp))
    hDW hU hV (by linarith) (by linarith) (by norm_num) hθ
    (fun y => (hb y).1) (fun y => (hb y).2) hclose hDclose hDV).trans ?_
  nlinarith

end Zero

end DifferentialGeometry.Geometry.Collapse
