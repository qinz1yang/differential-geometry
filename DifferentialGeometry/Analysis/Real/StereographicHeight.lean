module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Analysis.Real

theorem stereoHeight_injective {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : (s - a) / (s + a) = (t - a) / (t + a)) : s = t := by
  have hsa : s + a ≠ 0 := by linarith
  have hta : t + a ≠ 0 := by linarith
  rw [div_eq_div_iff hsa hta] at h
  nlinarith

theorem stereoHeight_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun t : ℝ => (t - a) / (t + a)) (Set.Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem stereoHeight_le_iff {a t c : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hc : c < 1) :
    (t - a) / (t + a) ≤ c ↔ t ≤ a * (1 + c) / (1 - c) := by
  have hp : 0 < t + a := by linarith
  have h1c : 0 < 1 - c := by linarith
  rw [div_le_iff₀ hp, le_div_iff₀ h1c]
  constructor <;> intro h <;> nlinarith

theorem stereoHeight_lt_iff {a t c : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hc : c < 1) :
    (t - a) / (t + a) < c ↔ t < a * (1 + c) / (1 - c) := by
  have hp : 0 < t + a := by linarith
  have h1c : 0 < 1 - c := by linarith
  rw [div_lt_iff₀ hp, lt_div_iff₀ h1c]
  constructor <;> intro h <;> nlinarith

theorem stereoHeight_eq_iff {a t c : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hc : c < 1) :
    (t - a) / (t + a) = c ↔ t = a * (1 + c) / (1 - c) := by
  have hp : 0 < t + a := by linarith
  have h1c : 0 < 1 - c := by linarith
  rw [div_eq_iff hp.ne', eq_div_iff h1c.ne']
  constructor <;> intro h <;> nlinarith

theorem le_stereoHeight_iff {a t c : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hc : c < 1) :
    c ≤ (t - a) / (t + a) ↔ a * (1 + c) / (1 - c) ≤ t := by
  rw [← not_lt, stereoHeight_lt_iff ha ht hc, not_lt]

theorem stereoHeight_gt_neg_one (r : ℝ) : -1 < (4 - r ^ 2) / (r ^ 2 + 4) := by
  have h : (0 : ℝ) < r ^ 2 + 4 := by positivity
  rw [lt_div_iff₀ h]
  linarith

theorem stereoHeight_lt_one {r : ℝ} (hr : 0 < r) : (4 - r ^ 2) / (r ^ 2 + 4) < 1 := by
  have h : (0 : ℝ) < r ^ 2 + 4 := by positivity
  rw [div_lt_iff₀ h]
  nlinarith

theorem stereoHeight_pos {r : ℝ} (hr : 0 ≤ r) (hr2 : r < 2) :
    0 < (4 - r ^ 2) / (r ^ 2 + 4) :=
  div_pos (by nlinarith) (by positivity)

theorem stereoHeight_sq_lt_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (4 - t ^ 2) / (t ^ 2 + 4) < (4 - s ^ 2) / (s ^ 2 + 4) ↔ s < t := by
  have h1 : (0 : ℝ) < t ^ 2 + 4 := by positivity
  have h2 : (0 : ℝ) < s ^ 2 + 4 := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h
    by_contra hst
    have hst' : t ≤ s := not_lt.mp hst
    nlinarith [mul_le_mul hst' hst' ht hs]
  · intro h
    nlinarith [mul_lt_mul'' h h hs hs]

theorem stereoHeight_sq_injective {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : (s ^ 2 - 4) / (s ^ 2 + 4) = (t ^ 2 - 4) / (t ^ 2 + 4)) : s = t := by
  have h1 : (0 : ℝ) < t ^ 2 + 4 := by positivity
  have h2 : (0 : ℝ) < s ^ 2 + 4 := by positivity
  rw [div_eq_div_iff h2.ne' h1.ne'] at h
  have hsq : s ^ 2 = t ^ 2 := by nlinarith
  nlinarith [sq_nonneg (s - t), sq_nonneg (s + t)]

theorem stereoHeight_mem_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : E} (h1 : -3 / 5 ≤ (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4))
    (h2 : (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) ≤ 3 / 5) : ‖y‖ ∈ Set.Icc (1 : ℝ) 4 := by
  rw [le_stereoHeight_iff (a := 4) (by norm_num) (sq_nonneg _) (by norm_num)] at h1
  rw [stereoHeight_le_iff (a := 4) (by norm_num) (sq_nonneg _) (by norm_num)] at h2
  norm_num at h1 h2
  exact ⟨h1, by nlinarith [norm_nonneg y]⟩

end DifferentialGeometry.Analysis.Real
