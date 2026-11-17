module

public import DifferentialGeometry.Geometry.Curvature.ScalarDistance

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

private theorem sum_range_succ_inv_sqrt_pow (C2 : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Real.sqrt C2 ^ k)⁻¹ =
      (Real.sqrt C2)⁻¹ * ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, mul_inv, pow_zero, inv_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem one_le_sum_range_inv_sqrt_pow (C2 : ℝ) {n : ℕ} (hn : 0 < n) :
    1 ≤ ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, sum_range_succ_inv_sqrt_pow]
  have : 0 ≤ (Real.sqrt C2)⁻¹ * ∑ k ∈ Finset.range m, (Real.sqrt C2 ^ k)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) k))
  linarith

theorem exists_le_sum_range_inv_sqrt_pow {C2 A : ℝ} (hC2 : 1 ≤ C2)
    (hA : A * (Real.sqrt C2 - 1) < Real.sqrt C2) :
    ∃ n : ℕ, A ≤ ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ := by
  have hs : 1 ≤ Real.sqrt C2 := Real.one_le_sqrt.mpr hC2
  rcases hs.eq_or_lt with heq | hlt
  · obtain ⟨n, hn⟩ := exists_nat_ge A
    refine ⟨n, ?_⟩
    rw [← heq]
    simpa using hn
  · set s := Real.sqrt C2 with hsdef
    have hs0 : 0 < s := zero_lt_one.trans hlt
    set r := s⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr hs0.le
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hlt
    have hAr : A * (1 - r) < 1 := by
      have h1 : A * (1 - r) = (A * (s - 1)) / s := by
        rw [hr]
        field_simp
      rw [h1, div_lt_one hs0]
      exact hA
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hAr) hr1
    refine ⟨n, ?_⟩
    have hsum : ∑ k ∈ Finset.range n, (s ^ k)⁻¹ = (1 - r ^ n) / (1 - r) := by
      have hgeom := geom_sum_eq hr1.ne n
      have hrew : ∑ k ∈ Finset.range n, (s ^ k)⁻¹ = ∑ k ∈ Finset.range n, r ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [hr, inv_pow]
      rw [hrew, hgeom]
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp
      ring
    rw [hsum, le_div_iff₀ (sub_pos.mpr hr1)]
    linarith

end DifferentialGeometry.Geometry.Curvature
