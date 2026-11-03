module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Normed.Tensor

theorem sqrt_le_of_le_mul_sqrt {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h : a ≤ B * Real.sqrt a) : Real.sqrt a ≤ B := by
  rcases (Real.sqrt_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hB
  · nlinarith [Real.mul_self_sqrt ha]

theorem connectionVariation_norm_le_of_metric_comparison
    {V : Type*} (g0 g : V → V → ℝ) (R : V → V → V → ℝ) (Z a b : V) {r c : ℝ}
    (hr : 0 ≤ r)
    (hg : ∀ v, 0 ≤ g v v)
    (hkos : ∀ v, g Z v = -R a b v - R b a v + R v a b)
    (hR : ∀ p q z, |R p q z| ≤
      r * Real.sqrt (g p p) * Real.sqrt (g q q) * Real.sqrt (g z z))
    (hlow : ∀ v, Real.sqrt (g0 v v) ≤ Real.exp c * Real.sqrt (g v v))
    (hup : ∀ v, Real.sqrt (g v v) ≤ Real.exp c * Real.sqrt (g0 v v)) :
    Real.sqrt (g0 Z Z) ≤
      3 * r * Real.exp (3 * c) *
        Real.sqrt (g0 a a) * Real.sqrt (g0 b b) := by
  have hpair : ∀ v : V,
      |g Z v| ≤ 3 * r * Real.sqrt (g a a) * Real.sqrt (g b b) * Real.sqrt (g v v) := by
    intro v
    rw [hkos v]
    obtain ⟨h1a, h1b⟩ := abs_le.mp (hR a b v)
    obtain ⟨h2a, h2b⟩ := abs_le.mp (hR b a v)
    obtain ⟨h3a, h3b⟩ := abs_le.mp (hR v a b)
    have haa : 0 ≤ Real.sqrt (g a a) := Real.sqrt_nonneg _
    have hbb : 0 ≤ Real.sqrt (g b b) := Real.sqrt_nonneg _
    have hvv : 0 ≤ Real.sqrt (g v v) := Real.sqrt_nonneg _
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hZg : Real.sqrt (g Z Z) ≤
      3 * r * Real.sqrt (g a a) * Real.sqrt (g b b) := by
    refine sqrt_le_of_le_mul_sqrt (hg Z) (by positivity) ?_
    exact (le_abs_self _).trans (hpair Z)
  have hZg' : Real.sqrt (g Z Z) ≤
      3 * r * (Real.exp c * Real.sqrt (g0 a a)) *
        (Real.exp c * Real.sqrt (g0 b b)) := by
    calc Real.sqrt (g Z Z) ≤ 3 * r * Real.sqrt (g a a) * Real.sqrt (g b b) := hZg
      _ ≤ 3 * r * (Real.exp c * Real.sqrt (g0 a a)) *
            (Real.exp c * Real.sqrt (g0 b b)) := by
          gcongr
          · exact hup a
          · exact hup b
  have hexp3 : Real.exp (3 * c) = Real.exp c * Real.exp c * Real.exp c := by
    rw [show (3 : ℝ) * c = c + c + c by ring, Real.exp_add, Real.exp_add]
  calc Real.sqrt (g0 Z Z)
      ≤ Real.exp c * Real.sqrt (g Z Z) := hlow Z
    _ ≤ Real.exp c *
          (3 * r * (Real.exp c * Real.sqrt (g0 a a)) *
            (Real.exp c * Real.sqrt (g0 b b))) :=
        mul_le_mul_of_nonneg_left hZg' (Real.exp_nonneg c)
    _ = 3 * r * Real.exp (3 * c) *
          Real.sqrt (g0 a a) * Real.sqrt (g0 b b) := by
        rw [hexp3]
        ring

end DifferentialGeometry.Analysis.Normed.Tensor

end
