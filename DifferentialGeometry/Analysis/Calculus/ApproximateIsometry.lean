module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_sign_of_distortion_le {f : ℝ → ℝ} {a δ : ℝ} (ha : 0 < a)
    (h0 : f 0 = 0)
    (hdist : ∀ v w : ℝ, |v| < 2 * a → |w| < 2 * a →
      |(|f v - f w| - |v - w|)| ≤ δ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ v : ℝ, |v| ≤ a → |f v - σ * v| ≤ 4 * δ := by
  have haa : |a| < 2 * a := by rw [abs_of_pos ha]; linarith
  have h0a : |(0 : ℝ)| < 2 * a := by rw [abs_zero]; linarith
  obtain ⟨σ, hσ, hFa⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * f a := by
    by_cases h : 0 ≤ f a
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habsσ (t : ℝ) : |σ * t| = |t| := by
    rcases hσ with rfl | rfl <;> simp
  let F : ℝ → ℝ := fun t => σ * f t
  have hFd (v w : ℝ) (hv : |v| < 2 * a) (hw : |w| < 2 * a) :
      |(|F v - F w| - |v - w|)| ≤ δ := by
    have h := hdist v w hv hw
    have he : F v - F w = σ * (f v - f w) := by simp only [F]; ring
    rwa [he, habsσ]
  have hF0 (v : ℝ) (hv : |v| < 2 * a) : |(|F v| - |v|)| ≤ δ := by
    have h := hFd v 0 hv h0a
    simpa only [F, h0, mul_zero, sub_zero] using h
  have hFa' : a - δ ≤ F a ∧ F a ≤ a + δ := by
    have h := abs_le.mp (hF0 a haa)
    rw [abs_of_nonneg hFa, abs_of_pos ha] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨σ, hσ, fun v hv => ?_⟩
  have hv2 : |v| < 2 * a := by linarith
  have hva : v ≤ a := (abs_le.mp hv).2
  have hFv := abs_le.mp (hF0 v hv2)
  have hFva := abs_le.mp (hFd v a hv2 haa)
  have hvaa : |v - a| = a - v := by rw [abs_of_nonpos (by linarith)]; ring
  rw [hvaa] at hFva
  have hgoal : |F v - v| ≤ 4 * δ := by
    rcases le_or_gt 0 (F v) with hF | hF <;> rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hF, abs_of_nonneg hv0] at hFv
      rw [abs_le]; constructor <;> linarith [hFv.1, hFv.2]
    · rw [abs_of_nonneg hF, abs_of_neg hv0] at hFv
      have hva' : -a ≤ v := (abs_le.mp hv).1
      have hd : |F v - F a| ≤ a + v + 2 * δ := by
        rw [abs_le]; constructor <;> linarith [hFv.1, hFv.2, hFa'.1, hFa'.2]
      have hsmall : -v ≤ 3 / 2 * δ := by linarith [hFva.1]
      rw [abs_le]; constructor <;> linarith [hFv.1, hFv.2]
    · rw [abs_of_neg hF, abs_of_nonneg hv0] at hFv
      have hd : |F v - F a| = F a - F v := by rw [abs_of_neg (by linarith)]; ring
      rw [hd] at hFva
      have hsmall : v ≤ 3 / 2 * δ := by linarith [hFva.2, hFa'.1]
      rw [abs_le]; constructor <;> linarith [hFv.1, hFv.2]
    · rw [abs_of_neg hF, abs_of_neg hv0] at hFv
      rw [abs_le]; constructor <;> linarith [hFv.1, hFv.2]
  have he : f v - σ * v = σ * (F v - v) := by
    simp only [F]; rw [mul_sub, ← mul_assoc, hσsq, one_mul]
  rw [he, habsσ]
  exact hgoal

end DifferentialGeometry.Analysis.Calculus
