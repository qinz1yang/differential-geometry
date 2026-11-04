module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

open Complex Set
open scoped Real ContDiff

namespace DifferentialGeometry.Analysis.Complex

noncomputable def sectorPowerRot : ℂ := exp (-((π / 4 : ℝ) : ℂ) * I)

noncomputable def sectorPower (z : ℂ) : ℂ := (sectorPowerRot * z) ^ (2 / 3 : ℂ)

noncomputable def sectorPowerInv (w : ℂ) : ℂ := sectorPowerRot⁻¹ * w ^ (3 / 2 : ℂ)

def sectorDomain : Set ℂ := {z | 0 ≤ z.re ∨ 0 ≤ z.im}

def sectorTarget : Set ℂ := {w | 0 ≤ w.re}

@[simp] theorem mem_sectorDomain {z : ℂ} :
    z ∈ sectorDomain ↔ 0 ≤ z.re ∨ 0 ≤ z.im := Iff.rfl

theorem exp_log_norm_add_arg (z : ℂ) (hz : z ≠ 0) (θ : ℝ) :
    exp ((Real.log ‖z‖ : ℂ) + ((arg z + θ : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) * z := by
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : exp ((Real.log ‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hn]
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z, ← h1]
  rw [← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

theorem arg_ge_of_mem_sectorDomain {z : ℂ} (hz : z ∈ sectorDomain) : -(π / 2) ≤ arg z := by
  rcases hz with h | h
  · exact (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr h)).1
  · have := arg_nonneg_iff.mpr h
    linarith [Real.pi_pos]

theorem sectorPowerRot_mul {z : ℂ} (hz : z ≠ 0) :
    sectorPowerRot * z = exp ((Real.log ‖z‖ : ℂ) + ((arg z - π / 4 : ℝ) : ℂ) * I) := by
  rw [sub_eq_add_neg, exp_log_norm_add_arg z hz]
  unfold sectorPowerRot
  push_cast
  ring_nf

theorem sectorPower_eq {z : ℂ} (hz : z ∈ sectorDomain) (hz0 : z ≠ 0) :
    sectorPower z = exp (((2 / 3 * Real.log ‖z‖ : ℝ) : ℂ) +
      ((2 / 3 * (arg z - π / 4) : ℝ) : ℂ) * I) := by
  have hge := arg_ge_of_mem_sectorDomain hz
  have hle := arg_le_pi z
  have hrot := sectorPowerRot_mul hz0
  have hne : sectorPowerRot * z ≠ 0 := by rw [hrot]; exact exp_ne_zero _
  have hlog : log (sectorPowerRot * z) =
      (Real.log ‖z‖ : ℂ) + ((arg z - π / 4 : ℝ) : ℂ) * I := by
    rw [hrot]
    apply log_exp
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      linarith [Real.pi_pos]
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      linarith [Real.pi_pos]
  unfold sectorPower
  rw [cpow_def_of_ne_zero hne, hlog]
  congr 1
  push_cast
  ring

theorem sectorPower_zero : sectorPower 0 = 0 := by
  unfold sectorPower
  rw [mul_zero, zero_cpow (by norm_num)]

theorem sectorPowerInv_zero : sectorPowerInv 0 = 0 := by
  unfold sectorPowerInv
  rw [zero_cpow (by norm_num), mul_zero]

theorem abs_arg_le_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : |arg w| ≤ π / 2 :=
  abs_arg_le_pi_div_two_iff.mpr hw

theorem sectorPowerInv_eq {w : ℂ} (hw0 : w ≠ 0) :
    sectorPowerInv w = exp (((3 / 2 * Real.log ‖w‖ : ℝ) : ℂ) +
      ((3 / 2 * arg w + π / 4 : ℝ) : ℂ) * I) := by
  have hlog : log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im]
  unfold sectorPowerInv sectorPowerRot
  rw [cpow_def_of_ne_zero hw0, hlog, ← exp_neg, ← exp_add]
  congr 1
  push_cast
  ring

theorem sectorPower_re_nonneg {z : ℂ} (hz : z ∈ sectorDomain) :
    0 ≤ (sectorPower z).re := by
  by_cases hz0 : z = 0
  · rw [hz0, sectorPower_zero, zero_re]
  rw [sectorPower_eq hz hz0, exp_re]
  have hge := arg_ge_of_mem_sectorDomain hz
  have hle := arg_le_pi z
  apply mul_nonneg (Real.exp_pos _).le
  simp only [ofReal_re, ofReal_im, I_re, mul_zero, I_im, mul_one, add_zero, add_im, mul_im,
    zero_add]
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [Real.pi_pos]

theorem sectorPowerInv_mem {w : ℂ} (hw : 0 ≤ w.re) : sectorPowerInv w ∈ sectorDomain := by
  by_cases hw0 : w = 0
  · rw [hw0, sectorPowerInv_zero]
    exact Or.inl le_rfl
  have ha := abs_le.mp (abs_arg_le_of_re_nonneg hw)
  rw [sectorPowerInv_eq hw0]
  simp only [sectorDomain, mem_ofPred_eq, exp_re, exp_im, add_re, ofReal_re, mul_re,
    ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  by_cases hθ : 3 / 2 * arg w + π / 4 ≤ π / 2
  · left
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  · right
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos]

theorem sectorPower_re_eq_zero_iff {z : ℂ} (hz : z ∈ sectorDomain) :
    (sectorPower z).re = 0 ↔ (z.re = 0 ∧ z.im ≤ 0) ∨ (z.im = 0 ∧ z.re ≤ 0) := by
  by_cases hz0 : z = 0
  · rw [hz0, sectorPower_zero]
    simp
  have hge := arg_ge_of_mem_sectorDomain hz
  have hle := arg_le_pi z
  rw [sectorPower_eq hz hz0, exp_re]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro hcos
    have hnot : ¬ (-(π / 2) < 2 / 3 * (arg z - π / 4) ∧ 2 / 3 * (arg z - π / 4) < π / 2) :=
      fun h => (Real.cos_pos_of_mem_Ioo h).ne' hcos
    rcases le_or_gt (2 / 3 * (arg z - π / 4)) (-(π / 2)) with h1 | h1
    · left
      have harg : arg z = -(π / 2) := by linarith
      obtain ⟨h1, h2⟩ := arg_eq_neg_pi_div_two_iff.mp harg
      exact ⟨h1, h2.le⟩
    · have h2 : π / 2 ≤ 2 / 3 * (arg z - π / 4) := by
        by_contra h2
        exact hnot ⟨h1, lt_of_not_ge h2⟩
      right
      have harg : arg z = π := le_antisymm hle (by linarith)
      obtain ⟨h1, h2⟩ := arg_eq_pi_iff.mp harg
      exact ⟨h2, h1.le⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hlt : z.im < 0 := lt_of_le_of_ne h2 (fun h => hz0 (Complex.ext h1 h))
      have harg : arg z = -(π / 2) := arg_eq_neg_pi_div_two_iff.mpr ⟨h1, hlt⟩
      rw [harg]
      have : 2 / 3 * (-(π / 2) - π / 4) = -(π / 2) := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two]
    · have hlt : z.re < 0 := lt_of_le_of_ne h2 (fun h => hz0 (Complex.ext h h1))
      have harg : arg z = π := arg_eq_pi_iff.mpr ⟨hlt, h1⟩
      rw [harg]
      have : 2 / 3 * (π - π / 4) = π / 2 := by ring
      rw [this, Real.cos_pi_div_two]

theorem sectorPowerInv_power {z : ℂ} (hz : z ∈ sectorDomain) :
    sectorPowerInv (sectorPower z) = z := by
  by_cases hz0 : z = 0
  · rw [hz0, sectorPower_zero, sectorPowerInv_zero]
  have hge := arg_ge_of_mem_sectorDomain hz
  have hle := arg_le_pi z
  set A : ℂ := ((2 / 3 * Real.log ‖z‖ : ℝ) : ℂ) + ((2 / 3 * (arg z - π / 4) : ℝ) : ℂ) * I
    with hA
  have hK : sectorPower z = exp A := sectorPower_eq hz hz0
  have hlog : log (exp A) = A := by
    apply log_exp
    · simp only [hA, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
    · simp only [hA, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
  have hpow : exp A ^ (3 / 2 : ℂ) = sectorPowerRot * z := by
    rw [cpow_def_of_ne_zero (exp_ne_zero A), hlog, sectorPowerRot_mul hz0]
    congr 1
    rw [hA]
    push_cast
    ring
  unfold sectorPowerInv
  rw [hK, hpow, ← mul_assoc, inv_mul_cancel₀ (by unfold sectorPowerRot; exact exp_ne_zero _),
    one_mul]

theorem sectorPower_inv {w : ℂ} (hw : 0 ≤ w.re) :
    sectorPower (sectorPowerInv w) = w := by
  by_cases hw0 : w = 0
  · rw [hw0, sectorPowerInv_zero, sectorPower_zero]
  have ha := abs_le.mp (abs_arg_le_of_re_nonneg hw)
  set B : ℂ := ((3 / 2 * Real.log ‖w‖ : ℝ) : ℂ) + ((3 / 2 * arg w : ℝ) : ℂ) * I with hB
  have hrot : sectorPowerRot * sectorPowerInv w = exp B := by
    unfold sectorPowerInv
    rw [← mul_assoc, mul_inv_cancel₀ (by unfold sectorPowerRot; exact exp_ne_zero _), one_mul,
      cpow_def_of_ne_zero hw0]
    congr 1
    have hlog : log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := by
      apply Complex.ext <;> simp [log_re, log_im]
    rw [hlog, hB]
    push_cast
    ring
  have hlog : log (exp B) = B := by
    apply log_exp
    · simp only [hB, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
    · simp only [hB, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [Real.pi_pos]
  unfold sectorPower
  rw [hrot, cpow_def_of_ne_zero (exp_ne_zero B), hlog]
  have hlogw : log w = (Real.log ‖w‖ : ℂ) + (arg w : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im]
  conv_rhs => rw [← exp_log hw0, hlogw]
  congr 1
  rw [hB]
  push_cast
  ring

theorem sectorPowerRot_mul_mem_slitPlane {z : ℂ} (hz : z ∈ sectorDomain) (hz0 : z ≠ 0) :
    sectorPowerRot * z ∈ slitPlane := by
  have hge := arg_ge_of_mem_sectorDomain hz
  have hle := arg_le_pi z
  rw [sectorPowerRot_mul hz0, mem_slitPlane_iff]
  simp only [exp_re, exp_im, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  by_cases h : |arg z - π / 4| < π / 2
  · left
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))
  · right
    apply mul_ne_zero (Real.exp_pos _).ne'
    rcases le_or_gt 0 (arg z - π / 4) with h0 | h0
    · exact (Real.sin_pos_of_pos_of_lt_pi (by
        rw [abs_of_nonneg h0] at h
        linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [Real.pi_pos])).ne

theorem mem_slitPlane_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) : w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hw.lt_or_eq with h | h
  · exact Or.inl h
  · right
    intro him
    exact hw0 (Complex.ext h.symm him)

theorem continuousOn_sectorPower : ContinuousOn sectorPower sectorDomain := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hmul : ContinuousAt (fun x : ℂ => sectorPowerRot * x) z :=
    (continuous_const.mul continuous_id).continuousAt
  by_cases hz0 : z = 0
  · subst hz0
    have h := continuousAt_cpow_const_of_re_pos (z := sectorPowerRot * 0) (w := (2 / 3 : ℂ))
      (Or.inl (by simp)) (by norm_num)
    exact h.comp hmul
  · exact (continuousAt_cpow_const (sectorPowerRot_mul_mem_slitPlane hz hz0)).comp hmul

theorem continuousOn_sectorPowerInv : ContinuousOn sectorPowerInv sectorTarget := by
  intro w hw
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_const.mul
  by_cases hw0 : w = 0
  · subst hw0
    exact continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  · exact continuousAt_cpow_const (mem_slitPlane_of_re_nonneg hw hw0)

theorem contDiffAt_cpow_const_of_mem_slitPlane {a c : ℂ} (ha : a ∈ slitPlane) :
    ContDiffAt ℝ ∞ (fun x : ℂ => x ^ c) a := by
  have ha0 : a ≠ 0 := slitPlane_ne_zero ha
  have h : ContDiffAt ℂ ∞ (fun x : ℂ => exp (log x * c)) a :=
    contDiff_exp.contDiffAt.comp a ((contDiffAt_log ha).mul contDiffAt_const)
  have heq : (fun x : ℂ => exp (log x * c)) =ᶠ[nhds a] (fun x : ℂ => x ^ c) := by
    filter_upwards [isOpen_ne.mem_nhds ha0] with x hx
    rw [cpow_def_of_ne_zero hx]
  exact (h.congr_of_eventuallyEq heq.symm).restrict_scalars ℝ

theorem contDiffAt_sectorPower {z : ℂ} (hz : z ∈ sectorDomain) (hz0 : z ≠ 0) :
    ContDiffAt ℝ ∞ sectorPower z :=
  (contDiffAt_cpow_const_of_mem_slitPlane (sectorPowerRot_mul_mem_slitPlane hz hz0)).comp z
    (contDiffAt_const.mul contDiffAt_id)

theorem contDiffAt_sectorPowerInv {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    ContDiffAt ℝ ∞ sectorPowerInv w :=
  contDiffAt_const.mul (contDiffAt_cpow_const_of_mem_slitPlane (mem_slitPlane_of_re_nonneg hw hw0))

theorem norm_sectorPower {z : ℂ} (hz : z ∈ sectorDomain) :
    ‖sectorPower z‖ = ‖z‖ ^ (2 / 3 : ℝ) := by
  by_cases hz0 : z = 0
  · rw [hz0, sectorPower_zero, norm_zero, Real.zero_rpow (by norm_num)]
  rw [sectorPower_eq hz hz0, norm_exp]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero]
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]
  ring_nf

noncomputable def sectorPowerHomeomorph :
    {z : ℂ // 0 ≤ z.re ∨ 0 ≤ z.im} ≃ₜ {w : ℂ // 0 ≤ w.re} where
  toFun z := ⟨sectorPower z, sectorPower_re_nonneg z.property⟩
  invFun w := ⟨sectorPowerInv w, sectorPowerInv_mem w.property⟩
  left_inv z := by
    apply Subtype.ext
    exact sectorPowerInv_power z.property
  right_inv w := by
    apply Subtype.ext
    exact sectorPower_inv w.property
  continuous_toFun := continuousOn_sectorPower.mapsToRestrict
    (fun z hz => sectorPower_re_nonneg hz)
  continuous_invFun := continuousOn_sectorPowerInv.mapsToRestrict
    (fun w hw => sectorPowerInv_mem hw)

theorem sectorPowerHomeomorph_apply (z : {z : ℂ // 0 ≤ z.re ∨ 0 ≤ z.im}) :
    (sectorPowerHomeomorph z : ℂ) =
      (Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I) * (z : ℂ)) ^ (2 / 3 : ℂ) := by
  change sectorPower (z : ℂ) = _
  unfold sectorPower sectorPowerRot
  congr 1
  push_cast
  ring

theorem sectorPowerHomeomorph_symm_apply (w : {w : ℂ // 0 ≤ w.re}) :
    (sectorPowerHomeomorph.symm w : ℂ) = sectorPowerInv w := by
  rfl

end DifferentialGeometry.Analysis.Complex
