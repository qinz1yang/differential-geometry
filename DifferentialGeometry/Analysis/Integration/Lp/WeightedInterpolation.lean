module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Integration

theorem tsum_weight_mul_sq_interpolation {iota : Type*} [Countable iota]
    {w0 w1 : iota → ℝ} (hw0 : ∀ i, 0 ≤ w0 i) (hw1 : ∀ i, 0 ≤ w1 i)
    {c : iota → ℝ} {theta : ℝ} (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1)
    (h0 : Summable (fun i => w0 i * (c i) ^ 2))
    (h1 : Summable (fun i => w1 i * (c i) ^ 2)) :
    (∑' i, (w0 i) ^ (1 - theta) * (w1 i) ^ theta * (c i) ^ 2) ≤
      (∑' i, w0 i * (c i) ^ 2) ^ (1 - theta) *
        (∑' i, w1 i * (c i) ^ 2) ^ theta := by
  rcases lt_or_eq_of_le htheta1 with htheta_lt | rfl
  · rcases eq_or_lt_of_le htheta0 with rfl | htheta_pos
    · simpa only [sub_zero, Real.rpow_zero, Real.rpow_one, mul_one, one_mul] using
        (le_refl (∑' i, w0 i * (c i) ^ 2))
    · let A : iota → ℝ := fun i => w0 i * (c i) ^ 2
      let B : iota → ℝ := fun i => w1 i * (c i) ^ 2
      let p : ℝ := (1 - theta)⁻¹
      let q : ℝ := theta⁻¹
      have htheta_lt_one : theta < 1 := htheta_lt
      have hsub_pos : 0 < 1 - theta := sub_pos.mpr htheta_lt_one
      have hpq : p.HolderConjugate q := by
        simpa only [p, q] using (Real.HolderConjugate.inv_one_sub_inv htheta_pos htheta_lt_one).symm
      have hA : ∀ i, 0 ≤ A i := fun i => mul_nonneg (hw0 i) (sq_nonneg (c i))
      have hB : ∀ i, 0 ≤ B i := fun i => mul_nonneg (hw1 i) (sq_nonneg (c i))
      have hA_sum : Summable fun i => ((A i) ^ (1 - theta)) ^ p := by
        refine h0.congr fun i => ?_
        rw [← Real.rpow_mul (hA i)]
        have hmul : (1 - theta) * p = 1 := by
          dsimp only [p]
          field_simp [hsub_pos.ne']
        rw [hmul, Real.rpow_one]
      have hB_sum : Summable fun i => ((B i) ^ theta) ^ q := by
        refine h1.congr fun i => ?_
        rw [← Real.rpow_mul (hB i)]
        have hmul : theta * q = 1 := by
          dsimp only [q]
          field_simp [htheta_pos.ne']
        rw [hmul, Real.rpow_one]
      have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
        (fun i => Real.rpow_nonneg (hA i) _) (fun i => Real.rpow_nonneg (hB i) _)
        hA_sum hB_sum
      have hleft : (∑' i, A i ^ (1 - theta) * B i ^ theta) =
          ∑' i, (w0 i) ^ (1 - theta) * (w1 i) ^ theta * (c i) ^ 2 := by
        apply tsum_congr
        intro i
        by_cases hc : c i = 0
        · simp only [A, B, hc, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Real.zero_rpow htheta_pos.ne', Real.zero_rpow hsub_pos.ne',
            mul_zero]
        · have hc2 : 0 < (c i) ^ 2 := sq_pos_of_ne_zero hc
          dsimp only [A, B]
          rw [Real.mul_rpow (hw0 i) (sq_nonneg (c i)),
            Real.mul_rpow (hw1 i) (sq_nonneg (c i))]
          have hpow : (c i ^ 2) ^ (1 - theta) * (c i ^ 2) ^ theta = c i ^ 2 := by
            rw [← Real.rpow_add hc2]
            ring_nf
            rw [Real.rpow_one]
          calc
            w0 i ^ (1 - theta) * (c i ^ 2) ^ (1 - theta) *
                (w1 i ^ theta * (c i ^ 2) ^ theta) =
                (w0 i ^ (1 - theta) * w1 i ^ theta) *
                  ((c i ^ 2) ^ (1 - theta) * (c i ^ 2) ^ theta) := by ring
            _ = (w0 i ^ (1 - theta) * w1 i ^ theta) * c i ^ 2 := by rw [hpow]
            _ = w0 i ^ (1 - theta) * w1 i ^ theta * c i ^ 2 := by ring
      have hright : (∑' i, (A i ^ (1 - theta)) ^ p) ^ (1 / p) *
            (∑' i, (B i ^ theta) ^ q) ^ (1 / q) =
          (∑' i, w0 i * (c i) ^ 2) ^ (1 - theta) *
            (∑' i, w1 i * (c i) ^ 2) ^ theta := by
        have hAeq : (∑' i, (A i ^ (1 - theta)) ^ p) = ∑' i, A i := by
          apply tsum_congr
          intro i
          rw [← Real.rpow_mul (hA i)]
          have hmul : (1 - theta) * p = 1 := by
            dsimp only [p]
            field_simp [hsub_pos.ne']
          rw [hmul, Real.rpow_one]
        have hBeq : (∑' i, (B i ^ theta) ^ q) = ∑' i, B i := by
          apply tsum_congr
          intro i
          rw [← Real.rpow_mul (hB i)]
          have hmul : theta * q = 1 := by
            dsimp only [q]
            field_simp [htheta_pos.ne']
          rw [hmul, Real.rpow_one]
        rw [hAeq, hBeq]
        have hp_inv : 1 / p = 1 - theta := by
          dsimp only [p]
          rw [one_div, inv_inv]
        have hq_inv : 1 / q = theta := by
          dsimp only [q]
          rw [one_div, inv_inv]
        rw [hp_inv, hq_inv]
      calc
        (∑' i, (w0 i) ^ (1 - theta) * (w1 i) ^ theta * (c i) ^ 2) =
            ∑' i, A i ^ (1 - theta) * B i ^ theta := hleft.symm
        _ ≤ (∑' i, (A i ^ (1 - theta)) ^ p) ^ (1 / p) *
            (∑' i, (B i ^ theta) ^ q) ^ (1 / q) := hholder
        _ = _ := hright
  · simpa only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, mul_one] using
      (le_refl (∑' i, w1 i * (c i) ^ 2))

end Integration
end Analysis
end DifferentialGeometry

end
