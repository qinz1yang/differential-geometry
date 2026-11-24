module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

section GramDeterminant

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem hasDerivAt_sqrt_det_gram {A B C : ℝ → ℝ} {t A' B' C' : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (hC : HasDerivAt C C' t) (hpos : 0 < A t * C t - B t ^ 2) :
    HasDerivAt (fun s => Real.sqrt (A s * C s - B s ^ 2))
      ((C t * A' + A t * C' - 2 * B t * B') /
        (2 * Real.sqrt (A t * C t - B t ^ 2))) t := by
  have hAC : HasDerivAt (A * C) (A' * C t + A t * C') t :=
    HasDerivAt.mul hA hC
  have hB2 : HasDerivAt (B ^ 2) (2 * B t * B') t := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using HasDerivAt.pow hB 2
  have hdet0 : HasDerivAt (A * C - B ^ 2)
      (A' * C t + A t * C' - 2 * B t * B') t :=
    HasDerivAt.sub hAC hB2
  have hfun : (A * C - B ^ 2 : ℝ → ℝ) = fun s => A s * C s - B s ^ 2 := by
    funext s
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  rw [hfun] at hdet0
  have hd := HasDerivAt.sqrt hdet0 (ne_of_gt hpos)
  rw [mul_comm A' (C t)] at hd
  exact hd

end DifferentialGeometry.Analysis

end

end GramDeterminant

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace Real

theorem hasDerivAt_deriv_sqrt_gram_of_conformal
    {a b c : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (hb : ContDiffAt ℝ 2 b t)
    (hc : ContDiffAt ℝ 2 c t) (hpos : 0 < a t)
    (heq : a t = b t) (horth : c t = 0) :
    HasDerivAt (deriv (fun r => Real.sqrt (a r * b r - c r ^ 2)))
      ((deriv (deriv a) t + deriv (deriv b) t) / 2 -
        ((deriv a t - deriv b t) ^ 2 + 4 * deriv c t ^ 2) / (4 * a t)) t := by
  have ha₀ := (ha.differentiableAt (by norm_num)).hasDerivAt
  have hb₀ := (hb.differentiableAt (by norm_num)).hasDerivAt
  have hc₀ := (hc.differentiableAt (by norm_num)).hasDerivAt
  have ha₁ := ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hb₁ := ((hb.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hc₁ := ((hc.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hdet : a t * b t - c t ^ 2 ≠ 0 := by
    rw [horth, ← heq]
    nlinarith
  have hsqrt : Real.sqrt (a t * b t - c t ^ 2) = a t := by
    rw [horth, ← heq]
    simpa using Real.sqrt_mul_self hpos.le
  have hdett : 0 < a t * b t - c t ^ 2 := by
    rw [horth, ← heq]
    simpa [pow_two] using mul_pos hpos hpos
  have hpos_near : ∀ᶠ r in 𝓝 t, 0 < a r * b r - c r ^ 2 :=
    ((ha.continuousAt.mul hb.continuousAt).sub (hc.continuousAt.pow 2)).eventually
      (isOpen_Ioi.mem_nhds hdett)
  have hfirst : deriv (fun r => Real.sqrt (a r * b r - c r ^ 2)) =ᶠ[𝓝 t]
      fun r => (deriv a r * b r + a r * deriv b r - 2 * c r * deriv c r) /
        (2 * Real.sqrt (a r * b r - c r ^ 2)) := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num),
      hc.eventually (by norm_num), hpos_near] with r har hbr hcr hdr
    have hd := DifferentialGeometry.Analysis.hasDerivAt_sqrt_det_gram
      (A := a) (B := c) (C := b)
      ((har.differentiableAt (by norm_num)).hasDerivAt)
      ((hcr.differentiableAt (by norm_num)).hasDerivAt)
      ((hbr.differentiableAt (by norm_num)).hasDerivAt) hdr
    simpa only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, pow_one,
      Nat.cast_ofNat, mul_comm (deriv a r) (b r)] using hd.deriv
  have hnum := ((ha₁.mul hb₀).add (ha₀.mul hb₁)).sub ((hc₀.const_mul 2).mul hc₁)
  have hden := (((ha₀.mul hb₀).sub (hc₀.pow 2)).sqrt hdet).const_mul 2
  have hden_ne : 2 * Real.sqrt (a t * b t - c t ^ 2) ≠ 0 := by
    rw [hsqrt]
    positivity
  have hquot := hnum.div hden hden_ne
  have hquot' := hquot.congr_of_eventuallyEq hfirst
  apply hquot'.congr_deriv
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Nat.reduceSub,
    pow_one, Nat.cast_ofNat, hsqrt]
  simp only [horth, ← heq]
  field_simp [ne_of_gt hpos]
  ring

end Real
