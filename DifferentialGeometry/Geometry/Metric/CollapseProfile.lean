module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Calculus.ConformalCoordinate
public import DifferentialGeometry.Analysis.Calculus.SmoothInterpolation

@[expose] public section


open DifferentialGeometry.Geometry.Coordinates

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.Geometry.Neck.StandardCap

open DifferentialGeometry.RicciFlow.StandardCap

def joinHeight (A : ℝ) : ℝ := -2 * A

private theorem smooth_radius_deriv : ContDiff ℝ ∞ (deriv conformalRadius) :=
  (contDiff_infty_iff_deriv.mp contDiff_conformalRadius).2

private theorem radius_speed (z : ℝ) :
    0 < deriv conformalRadius z ∧ deriv conformalRadius z ≤ 1 := by
  rw [deriv_conformalRadius]
  have hs : 0 < Real.sqrt 2 := by positivity
  exact ⟨div_pos (warpingFunction_pos (conformalRadius_pos z)) hs,
    (div_le_one hs).mpr (warpingFunction_le_sqrt_two _)⟩

def rightVelocity (A z : ℝ) : ℝ :=
  Real.smoothTransition (z - (joinHeight A - 1)) * deriv conformalRadius z

private theorem smooth_rightVelocity (A : ℝ) : ContDiff ℝ ∞ (rightVelocity A) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    smooth_radius_deriv

def rightMass (A : ℝ) : ℝ :=
  ∫ z in (joinHeight A - 1)..joinHeight A, rightVelocity A z

def leftMass (A : ℝ) : ℝ := conformalRadius (joinHeight A) - rightMass A

private theorem rightMass_nonneg (A : ℝ) : 0 ≤ rightMass A :=
  intervalIntegral.integral_nonneg_of_forall (by linarith)
    (fun z => mul_nonneg (Real.smoothTransition.nonneg _) (radius_speed z).1.le)

private theorem rightMass_le (A : ℝ) :
    rightMass A ≤ conformalRadius (joinHeight A) - conformalRadius (joinHeight A - 1) := by
  have hftc : (∫ z in (joinHeight A - 1)..joinHeight A, deriv conformalRadius z) =
      conformalRadius (joinHeight A) - conformalRadius (joinHeight A - 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => (contDiff_conformalRadius.differentiable (by simp) z).hasDerivAt)
      (smooth_radius_deriv.continuous.intervalIntegrable (μ := volume) _ _)
  exact (intervalIntegral.integral_mono_on (by linarith)
    ((smooth_rightVelocity A).continuous.intervalIntegrable (μ := volume) _ _)
    (smooth_radius_deriv.continuous.intervalIntegrable (μ := volume) _ _)
    (fun z _ =>
      mul_le_of_le_one_left (radius_speed z).1.le
        (Real.smoothTransition.le_one _))).trans_eq hftc

private theorem leftMass_bounds (A : ℝ) :
    0 < leftMass A ∧ leftMass A ≤ conformalRadius (joinHeight A) := by
  have hlo := conformalRadius_pos (joinHeight A - 1)
  have hupper := rightMass_le A
  have hnonneg := rightMass_nonneg A
  dsimp [leftMass]
  constructor <;> linarith

def collapseTip (A : ℝ) : ℝ :=
  joinHeight A - 1 - 3 * leftMass A / 2 - (transitionEnd + 1)

private theorem rightMass_le_one (A : ℝ) : rightMass A ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (1 : ℝ))
    (show joinHeight A - 1 ≤ joinHeight A by linarith)
    ((smooth_rightVelocity A).continuous.intervalIntegrable (μ := volume) _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    (fun z _ => (mul_le_of_le_one_left (radius_speed z).1.le
      (Real.smoothTransition.le_one _)).trans (radius_speed z).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_sub_cancel] at h
  exact h

private theorem hasDerivAt_collapseGap (A z : ℝ) :
    HasDerivAt (fun z => z - collapseTip A - conformalRadius z)
      (1 - deriv conformalRadius z) z :=
  ((hasDerivAt_id' z).sub_const (collapseTip A)).sub
    (contDiff_conformalRadius.differentiable (by simp) z).hasDerivAt

private theorem tip_add_radius_lt_join (A : ℝ) :
    collapseTip A + conformalRadius (joinHeight A) < joinHeight A := by
  have hm := leftMass_bounds A
  have hr := rightMass_le_one A
  have hl : conformalRadius (joinHeight A) = leftMass A + rightMass A := by
    dsimp [leftMass]; ring
  dsimp [collapseTip]
  linarith [transitionEnd_pos]

private theorem radius_tip_add_radius_lt (A : ℝ) :
    conformalRadius (collapseTip A + conformalRadius (joinHeight A)) <
      conformalRadius (joinHeight A) :=
  strictMono_conformalRadius (tip_add_radius_lt_join A)

/-- The end of the linear germ of the collapse profile at its tip. -/
def collapseGermEnd (A : ℝ) : ℝ :=
  collapseTip A + (conformalRadius (joinHeight A) +
    conformalRadius (collapseTip A + conformalRadius (joinHeight A))) / 2

private theorem tip_lt_germEnd (A : ℝ) : collapseTip A < collapseGermEnd A := by
  have h1 := conformalRadius_pos (joinHeight A)
  have h2 := conformalRadius_pos (collapseTip A + conformalRadius (joinHeight A))
  dsimp [collapseGermEnd]
  linarith

private theorem germEnd_lt_join (A : ℝ) : collapseGermEnd A < joinHeight A := by
  have h := radius_tip_add_radius_lt A
  have h' := tip_add_radius_lt_join A
  dsimp [collapseGermEnd]
  linarith

private theorem collapseGap_nonneg (A : ℝ) {x : ℝ} (hx : collapseGermEnd A ≤ x) :
    0 ≤ x - collapseTip A - conformalRadius x := by
  have hmono : Monotone (fun z => z - collapseTip A - conformalRadius z) :=
    monotone_of_deriv_nonneg (fun z => (hasDerivAt_collapseGap A z).differentiableAt)
      (fun z => by rw [(hasDerivAt_collapseGap A z).deriv]; linarith [(radius_speed z).2])
  have hlt := radius_tip_add_radius_lt A
  have hle : conformalRadius (collapseGermEnd A) ≤
      conformalRadius (collapseTip A + conformalRadius (joinHeight A)) :=
    strictMono_conformalRadius.monotone (by dsimp [collapseGermEnd]; linarith)
  have h0 : 0 ≤ collapseGermEnd A - collapseTip A - conformalRadius (collapseGermEnd A) := by
    have h := hle
    dsimp [collapseGermEnd] at h ⊢
    linarith
  exact h0.trans (hmono hx)

/-- The correction of the collapse profile comes from the general interpolation theorem
`exists_contDiff_monotone_lipschitzWith_one_interpolating`: a smooth monotone 1-Lipschitz
function with derivative in `[0, 1]`, zero up to `collapseGermEnd A` and equal to
`z - collapseTip A - conformalRadius z` from the join height on. -/
theorem exists_collapseCorrection (A : ℝ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Monotone F ∧ LipschitzWith 1 F ∧
      (∀ x, x ≤ collapseGermEnd A → F x = 0) ∧
      (∀ x, joinHeight A ≤ x → F x = x - collapseTip A - conformalRadius x) ∧
      (∀ x, 0 ≤ deriv F x ∧ deriv F x ≤ 1) :=
  DifferentialGeometry.Analysis.exists_contDiff_monotone_lipschitzWith_one_interpolating
    (f := fun z => z - collapseTip A - conformalRadius z)
    ((contDiff_id.sub contDiff_const).sub contDiff_conformalRadius)
    (fun z => by rw [(hasDerivAt_collapseGap A z).deriv]; linarith [(radius_speed z).2])
    (fun z => by rw [(hasDerivAt_collapseGap A z).deriv]; linarith [(radius_speed z).1])
    (germEnd_lt_join A) (fun x hx => collapseGap_nonneg A hx)
    (by
      have h := radius_tip_add_radius_lt A
      dsimp only [collapseGermEnd]
      linarith)

/-- The smooth correction subtracted from the distance to the tip in the collapse profile. -/
def collapseCorrection (A : ℝ) : ℝ → ℝ := Classical.choose (exists_collapseCorrection A)

private theorem collapseCorrection_spec (A : ℝ) :
    ContDiff ℝ ∞ (collapseCorrection A) ∧ Monotone (collapseCorrection A) ∧
      LipschitzWith 1 (collapseCorrection A) ∧
      (∀ x, x ≤ collapseGermEnd A → collapseCorrection A x = 0) ∧
      (∀ x, joinHeight A ≤ x →
        collapseCorrection A x = x - collapseTip A - conformalRadius x) ∧
      (∀ x, 0 ≤ deriv (collapseCorrection A) x ∧ deriv (collapseCorrection A) x ≤ 1) :=
  Classical.choose_spec (exists_collapseCorrection A)

/-- The collapse profile: the distance to the tip minus the correction `collapseCorrection A`. -/
def collapseRadius (A z : ℝ) : ℝ := z - collapseTip A - collapseCorrection A z

/-- The velocity of the collapse profile. -/
def collapseVelocity (A z : ℝ) : ℝ := deriv (collapseRadius A) z

private theorem hasDerivAt_collapseRadius (A z : ℝ) :
    HasDerivAt (collapseRadius A) (1 - deriv (collapseCorrection A) z) z :=
  ((hasDerivAt_id' z).sub_const (collapseTip A)).sub
    ((collapseCorrection_spec A).1.differentiable (by simp) z).hasDerivAt

theorem contDiff_collapseRadius (A : ℝ) : ContDiff ℝ ∞ (collapseRadius A) :=
  (contDiff_id.sub contDiff_const).sub (collapseCorrection_spec A).1

theorem deriv_collapseRadius_mem_Icc (A z : ℝ) :
    deriv (collapseRadius A) z ∈ Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_collapseRadius A z).deriv]
  have h := (collapseCorrection_spec A).2.2.2.2.2 z
  constructor <;> linarith [h.1, h.2]

theorem monotone_collapseRadius (A : ℝ) : Monotone (collapseRadius A) :=
  monotone_of_deriv_nonneg (fun z => (hasDerivAt_collapseRadius A z).differentiableAt)
    (fun z => (deriv_collapseRadius_mem_Icc A z).1)

theorem lipschitzWith_collapseRadius (A : ℝ) : LipschitzWith 1 (collapseRadius A) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun z => (hasDerivAt_collapseRadius A z).differentiableAt)
  intro z
  change ‖deriv (collapseRadius A) z‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (deriv_collapseRadius_mem_Icc A z).1]
  exact (deriv_collapseRadius_mem_Icc A z).2

@[simp] theorem collapseRadius_tip (A : ℝ) : collapseRadius A (collapseTip A) = 0 := by
  rw [collapseRadius, (collapseCorrection_spec A).2.2.2.1 _ (tip_lt_germEnd A).le]
  ring

theorem collapseRadius_linear_germ (A : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ z : ℝ, z ≤ collapseTip A + σ →
      collapseRadius A z = z - collapseTip A := by
  refine ⟨collapseGermEnd A - collapseTip A, sub_pos.mpr (tip_lt_germEnd A), ?_⟩
  intro z hz
  rw [collapseRadius, (collapseCorrection_spec A).2.2.2.1 z (by linarith), sub_zero]

theorem collapseRadius_pos_iff {A z : ℝ} :
    0 < collapseRadius A z ↔ collapseTip A < z := by
  constructor
  · intro hz
    by_contra hn
    have hm := monotone_collapseRadius A (not_lt.mp hn)
    rw [collapseRadius_tip] at hm
    exact (not_lt_of_ge hm) hz
  · intro hz
    obtain ⟨σ, hσ, hlin⟩ := collapseRadius_linear_germ A
    let s := min σ (z - collapseTip A) / 2
    have hs : 0 < s := div_pos (lt_min hσ (sub_pos.mpr hz)) (by norm_num)
    have hσle := min_le_left σ (z - collapseTip A)
    have hzle := min_le_right σ (z - collapseTip A)
    have hvalue : collapseRadius A (collapseTip A + s) = s := by
      simpa only [add_sub_cancel_left] using hlin (collapseTip A + s) (by dsimp [s]; linarith)
    have hmono := monotone_collapseRadius A (show collapseTip A + s ≤ z by dsimp [s]; linarith)
    rw [hvalue] at hmono
    exact hs.trans_le hmono

theorem collapseRadius_eq_conformalRadius {A z : ℝ} (hz : -2 * A ≤ z) :
    collapseRadius A z = conformalRadius z := by
  rw [collapseRadius, (collapseCorrection_spec A).2.2.2.2.1 z hz]
  ring

theorem collapseTip_lt (A : ℝ) : collapseTip A < -2 * A - transitionEnd := by
  dsimp [collapseTip, joinHeight]
  linarith [(leftMass_bounds A).1]

theorem collapseRadius_zero {A : ℝ} (hA : 0 < A) : collapseRadius A 0 = transitionEnd := by
  rw [collapseRadius_eq_conformalRadius (by linarith), conformalRadius_zero]

theorem collapseRadius_mapsTo {A : ℝ} (hA : 0 < A) :
    MapsTo (collapseRadius A) (Icc (collapseTip A) 0) (Icc 0 transitionEnd) := by
  intro z hz
  constructor
  · simpa only [collapseRadius_tip] using monotone_collapseRadius A hz.1
  · simpa only [collapseRadius_zero hA] using monotone_collapseRadius A hz.2

theorem collapseTip_lower_bound {A : ℝ} (hA : 0 < A) :
    -(2 * A + 5 * transitionEnd / 2 + 3) < collapseTip A := by
  have hm := (leftMass_bounds A).2
  have hr : conformalRadius (joinHeight A) ≤ transitionEnd := by
    simpa only [conformalRadius_zero] using
      strictMono_conformalRadius.monotone (show joinHeight A ≤ 0 by dsimp [joinHeight]; linarith)
  dsimp [collapseTip, joinHeight]
  linarith

theorem collapseTip_mem_buffer {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hsmall : δ ≤ (2 * A + 5 * transitionEnd / 2 + 3)⁻¹) :
    collapseTip A ∈ Ioo (-(δ⁻¹)) (-2 * A - transitionEnd) := by
  have hM : 0 < 2 * A + 5 * transitionEnd / 2 + 3 := by linarith [transitionEnd_pos]
  have hi := (inv_le_inv₀ (inv_pos.mpr hM) hδ).mpr hsmall
  rw [inv_inv] at hi
  exact ⟨(neg_le_neg hi).trans_lt (collapseTip_lower_bound hA), collapseTip_lt A⟩

end DifferentialGeometry.Geometry.Neck.StandardCap
