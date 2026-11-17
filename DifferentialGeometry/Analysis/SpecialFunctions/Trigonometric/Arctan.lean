module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

@[expose] public section

noncomputable section

open Function
open scoped Manifold ContDiff Topology

namespace Real

theorem arctan_lt_add_of_lt_tan_add {x y z : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hz1 : z ≤ 1) (h : x * y < 1 → z < (x + y) / (1 - x * y)) :
    Real.arctan z < Real.arctan x + Real.arctan y := by
  by_cases hxy : x * y < 1
  · rw [Real.arctan_add hxy]
    exact Real.arctan_strictMono (h hxy)
  · push Not at hxy
    have hx' : x = 1 := by nlinarith
    have hy' : y = 1 := by nlinarith
    have hz : Real.arctan z ≤ Real.arctan 1 := Real.arctan_le_arctan_iff.2 hz1
    rw [hx', hy', Real.arctan_one]
    rw [Real.arctan_one] at hz
    linarith [Real.pi_pos]

theorem hasDerivAt_mul_arctan (c t : ℝ) :
    HasDerivAt (fun s : ℝ => c * Real.arctan s) (c * (1 / (1 + t ^ 2))) t :=
  (Real.hasDerivAt_arctan t).const_mul c

theorem abs_mul_arctan_lt {c : ℝ} (hc : 0 < c) (t : ℝ) : |c * Real.arctan t| < 2 * c := by
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  have h4 := Real.pi_le_four
  rw [abs_mul, abs_of_pos hc]
  have : |Real.arctan t| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  nlinarith

theorem bijective_mfderiv_mul_arctan {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => c * Real.arctan s) t) := by
  have hd : c * (1 / (1 + t ^ 2)) ≠ 0 := mul_ne_zero hc (by positivity)
  have hF : (fderiv ℝ (fun s : ℝ => c * Real.arctan s) t : ℝ → ℝ) =
      fun v => v * (c * (1 / (1 + t ^ 2))) := by
    rw [(hasDerivAt_mul_arctan c t).hasFDerivAt.fderiv]
    funext v
    simp
  rw [mfderiv_eq_fderiv]
  change Bijective (fderiv ℝ (fun s : ℝ => c * Real.arctan s) t : ℝ → ℝ)
  rw [hF]
  exact ⟨fun v w h => mul_right_cancel₀ hd h, fun w => ⟨w / _, div_mul_cancel₀ w hd⟩⟩

end Real

end
