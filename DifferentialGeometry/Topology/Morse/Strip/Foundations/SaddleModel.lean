module

public import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField
public import DifferentialGeometry.Geometry.Coordinates.Saddle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negIdx posIdx)

namespace DifferentialGeometry.Topology.Morse

def saddleQ (y : MorseModel 2) : ℝ := (y 1 ^ 2 - y 0 ^ 2) / 2

def saddleK (y : MorseModel 2) : ℝ := y 0 * y 1

theorem morseNorm_sq_two (y : MorseModel 2) : morseNorm 2 y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 2))
  simpa [Fin.sum_univ_two] using h

theorem morseNormalForm_eq_saddleQ {k : ℕ} (hk : k ≤ 2) (hk1 : k = 1) (c : ℝ)
    (y : MorseModel 2) : morseNormalForm hk c y = c + saddleQ y := by
  subst hk1
  simp [morseNormalForm, negIdx, posIdx, saddleQ]
  ring

theorem normSq_sq_eq (y : MorseModel 2) :
    (y 0 ^ 2 + y 1 ^ 2) ^ 2 = 4 * (saddleQ y ^ 2 + saddleK y ^ 2) := by
  unfold saddleQ saddleK
  ring

theorem two_abs_saddleQ_le (y : MorseModel 2) : 2 * |saddleQ y| ≤ y 0 ^ 2 + y 1 ^ 2 := by
  unfold saddleQ
  have h0 := sq_nonneg (y 0)
  have h1 := sq_nonneg (y 1)
  rcases abs_cases ((y 1 ^ 2 - y 0 ^ 2) / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem two_abs_saddleK_le (y : MorseModel 2) : 2 * |saddleK y| ≤ y 0 ^ 2 + y 1 ^ 2 := by
  unfold saddleK
  rcases abs_cases (y 0 * y 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 + y 1)]

theorem normSq_le_two_mul (y : MorseModel 2) :
    y 0 ^ 2 + y 1 ^ 2 ≤ 2 * (|saddleQ y| + |saddleK y|) := by
  have h := normSq_sq_eq y
  have hq := abs_nonneg (saddleQ y)
  have hk := abs_nonneg (saddleK y)
  have hn : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
  have hsq : (y 0 ^ 2 + y 1 ^ 2) ^ 2 ≤ (2 * (|saddleQ y| + |saddleK y|)) ^ 2 := by
    rw [h]
    nlinarith [sq_abs (saddleQ y), sq_abs (saddleK y), mul_nonneg hq hk]
  exact (sq_le_sq₀ hn (by positivity)).1 hsq

theorem eq_of_saddle_zero {y z : MorseModel 2} (hq : saddleQ y = saddleQ z)
    (hk : saddleK y = saddleK z) (h : 0 < y 0 * z 0) : y = z := by
  have hpair : (((y 1) ^ 2 - (y 0) ^ 2) / 2, y 0 * y 1) =
      (((z 1) ^ 2 - (z 0) ^ 2) / 2, z 0 * z 1) := by
    simpa only [saddleQ, saddleK] using Prod.ext hq hk
  rcases mul_pos_iff.mp h with ⟨hy0, hz0⟩ | ⟨hy0, hz0⟩
  · exact DifferentialGeometry.Geometry.injOn_saddle_invariants 0 1 (Or.inl rfl)
      (by simpa using hy0) (by simpa using hz0) hpair
  · exact DifferentialGeometry.Geometry.injOn_saddle_invariants 0 (-1) (Or.inr rfl)
      (by simpa using neg_pos.mpr hy0) (by simpa using neg_pos.mpr hz0) hpair


theorem eq_of_saddle_one {y z : MorseModel 2} (hq : saddleQ y = saddleQ z)
    (hk : saddleK y = saddleK z) (h : 0 < y 1 * z 1) : y = z := by
  have hpair : (((y 1) ^ 2 - (y 0) ^ 2) / 2, y 0 * y 1) =
      (((z 1) ^ 2 - (z 0) ^ 2) / 2, z 0 * z 1) := by
    simpa only [saddleQ, saddleK] using Prod.ext hq hk
  rcases mul_pos_iff.mp h with ⟨hy1, hz1⟩ | ⟨hy1, hz1⟩
  · exact DifferentialGeometry.Geometry.injOn_saddle_invariants 1 1 (Or.inl rfl)
      (by simpa using hy1) (by simpa using hz1) hpair
  · exact DifferentialGeometry.Geometry.injOn_saddle_invariants 1 (-1) (Or.inr rfl)
      (by simpa using neg_pos.mpr hy1) (by simpa using neg_pos.mpr hz1) hpair


theorem modelField_one_apply_zero (r : ℝ) (y : MorseModel 2) :
    Strip.Foundations.modelField 1 r y 0 = Strip.Foundations.theta r y * y 0 := by
  simp [Strip.Foundations.modelField, Strip.Foundations.modelDesc]

theorem modelField_one_apply_one (r : ℝ) (y : MorseModel 2) :
    Strip.Foundations.modelField 1 r y 1 = -(Strip.Foundations.theta r y * y 1) := by
  simp [Strip.Foundations.modelField, Strip.Foundations.modelDesc]

theorem hasDerivAt_saddleK_curve {z : ℝ → MorseModel 2} {r t : ℝ}
    (hz : HasDerivAt z (Strip.Foundations.modelField 1 r (z t)) t) :
    HasDerivAt (fun s => saddleK (z s)) 0 t := by
  have h0 := (hasDerivAt_pi.mp hz) 0
  have h1 := (hasDerivAt_pi.mp hz) 1
  rw [modelField_one_apply_zero] at h0
  rw [modelField_one_apply_one] at h1
  have h := h0.mul h1
  convert h using 1
  · funext s
    simp [saddleK]
  · ring

theorem hasDerivAt_saddleQ_curve {z : ℝ → MorseModel 2} {r t : ℝ}
    (hz : HasDerivAt z (Strip.Foundations.modelField 1 r (z t)) t) :
    HasDerivAt (fun s => saddleQ (z s))
      (-(Strip.Foundations.theta r (z t) * (z t 0 ^ 2 + z t 1 ^ 2))) t := by
  have h0 := (hasDerivAt_pi.mp hz) 0
  have h1 := (hasDerivAt_pi.mp hz) 1
  rw [modelField_one_apply_zero] at h0
  rw [modelField_one_apply_one] at h1
  have h := ((h1.pow 2).sub (h0.pow 2)).div_const 2
  convert h using 1
  · funext s
    simp [saddleQ]
  · push_cast
    ring

theorem theta_mul_normSq {r : ℝ} (hr : 0 < r) {y : MorseModel 2} (hy : r / 2 ≤ morseNorm 2 y) :
    Strip.Foundations.theta r y * (y 0 ^ 2 + y 1 ^ 2) = 1 := by
  rw [← morseNorm_sq_two]
  exact Strip.Foundations.theta_mul_sq hr hy

def footPt (ε σ t : ℝ) : MorseModel 2 := ![σ * Real.sqrt (2 * ε + t ^ 2), t]

theorem saddleQ_footPt {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : σ ^ 2 = 1) (t : ℝ) :
    saddleQ (footPt ε σ t) = -ε := by
  have h := Real.sq_sqrt (show 0 ≤ 2 * ε + t ^ 2 by positivity)
  simp only [saddleQ, footPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_pow, h, hσ]
  ring

theorem saddleK_footPt (ε σ t : ℝ) :
    saddleK (footPt ε σ t) = σ * t * Real.sqrt (2 * ε + t ^ 2) := by
  simp only [saddleK, footPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem footPt_zero (ε σ t : ℝ) : footPt ε σ t 0 = σ * Real.sqrt (2 * ε + t ^ 2) := rfl

theorem footPt_one (ε σ t : ℝ) : footPt ε σ t 1 = t := rfl

theorem saddle_coord_zero_ne_zero {w : MorseModel 2} (h : saddleK w ≠ 0 ∨ saddleQ w < 0) :
    w 0 ≠ 0 := by
  intro h0
  rcases h with h | h
  · apply h
    simp [saddleK, h0]
  · simp only [saddleQ, h0] at h
    nlinarith [sq_nonneg (w 1)]

theorem saddle_coord_one_ne_zero {w : MorseModel 2} (h : saddleK w ≠ 0 ∨ 0 < saddleQ w) :
    w 1 ≠ 0 := by
  intro h1
  rcases h with h | h
  · apply h
    simp [saddleK, h1]
  · simp only [saddleQ, h1] at h
    nlinarith [sq_nonneg (w 0)]

theorem eq_footPt_of_saddleQ_eq_neg {ε : ℝ} {w : MorseModel 2} (hw : saddleQ w = -ε) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ w = footPt ε σ (w 1) := by
  have hw0 : w 0 ^ 2 = 2 * ε + w 1 ^ 2 := by
    unfold saddleQ at hw
    linarith
  have hsq : Real.sqrt (2 * ε + w 1 ^ 2) = |w 0| := by
    rw [← hw0, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 (w 0) with h | h
  · refine ⟨1, by norm_num, ?_⟩
    ext i
    fin_cases i
    · simp only [footPt, hsq, abs_of_nonneg h, one_mul]
      rfl
    · simp only [footPt]
      rfl
  · refine ⟨-1, by norm_num, ?_⟩
    ext i
    fin_cases i
    · simp only [footPt, hsq, abs_of_neg h, neg_one_mul, neg_neg]
      rfl
    · simp only [footPt]
      rfl

theorem ordConnected_abs_saddleK_footPt_le {ε σ : ℝ} (hσ : σ ^ 2 = 1) (c : ℝ) :
    OrdConnected {t : ℝ | |saddleK (footPt ε σ t)| ≤ c} := by
  have hval : ∀ t, |saddleK (footPt ε σ t)| = |t| * Real.sqrt (2 * ε + t ^ 2) := by
    intro t
    rw [saddleK_footPt, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : |σ| = 1 := by
      have h := sq_abs σ
      rw [hσ] at h
      nlinarith [abs_nonneg σ, sq_nonneg (|σ| - 1), sq_nonneg (|σ| + 1)]
    rw [this, one_mul]
  refine ⟨fun x hx y hy t ht => ?_⟩
  simp only [mem_ofPred_eq, hval] at hx hy ⊢
  have hmax : |t| ≤ max |x| |y| := by
    rcases le_total 0 t with h | h
    · exact (abs_of_nonneg h ▸ (ht.2.trans (le_abs_self y))).trans (le_max_right _ _)
    · have : -t ≤ -x := by linarith [ht.1]
      exact (abs_of_nonpos h ▸ (this.trans (neg_le_abs x))).trans (le_max_left _ _)
  have hmono : ∀ {r s : ℝ}, |r| ≤ |s| →
      |r| * Real.sqrt (2 * ε + r ^ 2) ≤ |s| * Real.sqrt (2 * ε + s ^ 2) := by
    intro r s hrs
    apply mul_le_mul hrs (Real.sqrt_le_sqrt (by nlinarith [sq_abs r, sq_abs s, abs_nonneg r]))
      (Real.sqrt_nonneg _) (abs_nonneg _)
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h] at hmax
    exact (hmono hmax).trans hy
  · rw [max_eq_left h] at hmax
    exact (hmono hmax).trans hx

theorem contDiff_footPt {ε : ℝ} (hε : 0 < ε) (σ : ℝ) : ContDiff ℝ ∞ (footPt ε σ) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (2 * ε + t ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul hs
  · exact contDiff_id

theorem deriv_footPt_ne_zero {ε : ℝ} (hε : 0 < ε) (σ t : ℝ) : deriv (footPt ε σ) t ≠ 0 := by
  intro h0
  have hd : HasDerivAt (footPt ε σ) (deriv (footPt ε σ) t) t :=
    ((contDiff_footPt hε σ).differentiable (by simp) t).hasDerivAt
  have h1 := (hasDerivAt_pi.mp hd) 1
  have h2 : HasDerivAt (fun s => footPt ε σ s 1) 1 t := by
    simp only [footPt_one]
    exact hasDerivAt_id t
  have h3 := h1.unique h2
  rw [h0] at h3
  simp at h3

end DifferentialGeometry.Topology.Morse
