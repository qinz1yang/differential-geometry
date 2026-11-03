module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis.Spectral

private lemma rpow_sq_eq {x : ℝ} (hx : 0 < x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [pow_two, ← Real.rpow_add hx]
  congr 1
  ring

theorem summable_abs_mul_rpow_of_summable_rpow_mul_sq {ι : Type*}
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) {d : ι → ℝ} {p σ : ℝ} (_hp : 0 < p)
    (htail : Summable fun i => (w i) ^ (-p))
    (hd : Summable fun i => (w i) ^ (Nat.ceil (σ + p) : ℕ) * (d i) ^ 2) :
    Summable fun i => |d i| * (w i) ^ (σ / 2) := by
  let Mc : ℕ := Nat.ceil (σ + p)
  have hM : σ + p ≤ (Mc : ℝ) := by
    dsimp [Mc]
    exact Nat.ceil_le.mp le_rfl
  have htailM : Summable fun i => (w i) ^ (σ - (Mc : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (by linarith [hw i]) _) ?_ htail
    intro i
    have hle : σ - (Mc : ℝ) ≤ -p := by linarith
    exact Real.rpow_le_rpow_of_exponent_le (hw i) hle
  have hdM : Summable fun i => (w i) ^ (Mc : ℕ) * (d i) ^ 2 := by
    dsimp [Mc]
    exact hd
  have hAMGM (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith only [sq_nonneg (a - b)]
  have hmain (i : ι) : |d i| * (w i) ^ (σ / 2) ≤
      ((w i) ^ (Mc : ℕ) * (d i) ^ 2 + (w i) ^ (σ - (Mc : ℝ))) / 2 := by
    have hx0 : 0 < w i := lt_of_lt_of_le zero_lt_one (hw i)
    have hsplit : (w i) ^ (σ / 2) =
        (w i) ^ ((Mc : ℝ) / 2) * (w i) ^ ((σ - (Mc : ℝ)) / 2) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc
      |d i| * (w i) ^ (σ / 2)
          = (|d i| * (w i) ^ ((Mc : ℝ) / 2)) *
              (w i) ^ ((σ - (Mc : ℝ)) / 2) := by
            rw [hsplit]
            ring
      _ ≤ ((|d i| * (w i) ^ ((Mc : ℝ) / 2)) ^ 2 +
            ((w i) ^ ((σ - (Mc : ℝ)) / 2)) ^ 2) / 2 := by
            exact hAMGM (|d i| * (w i) ^ ((Mc : ℝ) / 2))
              ((w i) ^ ((σ - (Mc : ℝ)) / 2))
      _ = ((w i) ^ (Mc : ℕ) * (d i) ^ 2 + (w i) ^ (σ - (Mc : ℝ))) / 2 := by
            rw [mul_pow, sq_abs]
            have hsqM : ((w i) ^ ((Mc : ℝ) / 2)) ^ 2 = (w i) ^ (Mc : ℕ) := by
              rw [rpow_sq_eq hx0]
              rw [show 2 * ((Mc : ℝ) / 2) = (Mc : ℝ) by ring]
              exact Real.rpow_natCast (w i) Mc
            have hsqS : ((w i) ^ ((σ - (Mc : ℝ)) / 2)) ^ 2 =
                (w i) ^ (σ - (Mc : ℝ)) := by
              rw [rpow_sq_eq hx0]
              congr 1
              ring
            rw [hsqM, hsqS]
            ring
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hw i]) _))
    hmain ((hdM.add htailM).div_const 2)

end DifferentialGeometry.Analysis.Spectral

end
