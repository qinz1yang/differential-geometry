module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem summable_exp_neg_mul_sq (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  exact Real.summable_exp_nat_mul_of_ge (c := -c) (neg_lt_zero.mpr hc)
    (f := fun k : ℕ ↦ (k : ℝ) ^ 2) fun k ↦ by
      exact_mod_cast Nat.le_pow (a := k) (b := 2) (by omega)

theorem summable_pow_mul_exp_neg_mul_sq (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hlin : Summable (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-c * (k : ℝ))) := by
    have hbase := Real.summable_pow_mul_exp_neg_nat_mul d hc
    have hsucc := hbase.comp_injective Nat.succ_injective
    have hmul := hsucc.mul_left (Real.exp c)
    refine hmul.congr (fun k => ?_)
    calc
      Real.exp c * (((k + 1 : ℕ) : ℝ) ^ d *
          Real.exp (-c * ((k + 1 : ℕ) : ℝ))) =
          ((k + 1 : ℕ) : ℝ) ^ d *
            (Real.exp c * Real.exp (-c * ((k + 1 : ℕ) : ℝ))) := by ring_nf
      _ = ((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-c * (k : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring_nf
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hlin
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_pow (a := k) (b := 2) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hk hc.le]))
    (by positivity)

theorem summable_exp_neg_mul_sq_add_mul (c C : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2 + C * (k : ℝ))) := by
  have hbound (x : ℝ) :
      -c * x ^ 2 + C * x ≤ -(c / 2) * x ^ 2 + C ^ 2 / (2 * c) := by
    have haux : -c * x ^ 2 + C * x + (c / 2) * x ^ 2 ≤ C ^ 2 / (2 * c) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * c)).2
      nlinarith [sq_nonneg (c * x - C)]
    linarith
  have hgauss := summable_exp_neg_mul_sq (c / 2) (half_pos hc)
  have hmajor : Summable (fun k : ℕ ↦
      Real.exp (C ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (k : ℝ) ^ 2)) :=
    hgauss.mul_left (Real.exp (C ^ 2 / (2 * c)))
  refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) ?_ hmajor
  intro k
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa [add_comm] using hbound k)

theorem tsum_ofReal_exp_neg_mul_sq_add_mul_lt_top (c C : ℝ) (hc : 0 < c) :
    (∑' k : ℕ, ENNReal.ofReal
      (Real.exp (-c * (k : ℝ) ^ 2 + C * (k : ℝ)))) < ⊤ :=
  (summable_exp_neg_mul_sq_add_mul c C hc).tsum_ofReal_lt_top

end DifferentialGeometry.Analysis
