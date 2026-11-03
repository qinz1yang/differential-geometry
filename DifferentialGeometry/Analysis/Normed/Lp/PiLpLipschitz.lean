module

public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PiLp

variable {ι : Type*} [Fintype ι]
variable {X Y : ι → Type*} [∀ i, SeminormedAddCommGroup (X i)]
  [∀ i, SeminormedAddCommGroup (Y i)]

theorem lipschitzWith_of_componentwise {C : NNReal} (Phi : PiLp 2 X → PiLp 2 Y)
    (hPhi : ∀ i x x', dist (Phi x i) (Phi x' i) ≤ (C : ℝ) * dist (x i) (x' i)) :
    LipschitzWith C Phi := by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  rw [PiLp.dist_eq_of_L2 (β := Y) (Phi x) (Phi x'),
    PiLp.dist_eq_of_L2 (β := X) x x']
  have hsum : (∑ i, dist (Phi x i) (Phi x' i) ^ 2) ≤
      (C : ℝ) ^ 2 * (∑ i, dist (x i) (x' i) ^ 2) := by
    calc
      (∑ i, dist (Phi x i) (Phi x' i) ^ 2) ≤
          ∑ i, ((C : ℝ) * dist (x i) (x' i)) ^ 2 :=
        Finset.sum_le_sum (fun i _ => by
          have hi := hPhi i x x'
          nlinarith [(show 0 ≤ dist (Phi x i) (Phi x' i) from dist_nonneg),
            (show 0 ≤ dist (x i) (x' i) from dist_nonneg)])
      _ = (C : ℝ) ^ 2 * (∑ i, dist (x i) (x' i) ^ 2) := by
        rw [Finset.mul_sum]
        simp_rw [mul_pow]
  have hleft : 0 ≤ Real.sqrt (∑ i, dist (Phi x i) (Phi x' i) ^ 2) := Real.sqrt_nonneg _
  have hright : 0 ≤ (C : ℝ) * Real.sqrt (∑ i, dist (x i) (x' i) ^ 2) :=
    mul_nonneg C.coe_nonneg (Real.sqrt_nonneg _)
  have hsqrt : Real.sqrt (∑ i, dist (Phi x i) (Phi x' i) ^ 2) ^ 2 ≤
      ((C : ℝ) * Real.sqrt (∑ i, dist (x i) (x' i) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    exact hsum
  nlinarith

end PiLp

end
