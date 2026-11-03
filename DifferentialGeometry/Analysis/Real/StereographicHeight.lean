module

public import Mathlib.Algebra.Order.Field.Basic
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

end DifferentialGeometry.Analysis.Real
