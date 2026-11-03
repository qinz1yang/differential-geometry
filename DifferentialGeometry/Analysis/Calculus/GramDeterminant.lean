module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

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
