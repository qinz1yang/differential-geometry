module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace DifferentialGeometry.Analysis.Spectral

theorem sum_spectralWeight_mono {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset ι) (c : ι → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ s, (1 + w i) ^ (2 * j) * (c i) ^ 2 ≤
      ∑ i ∈ s, (1 + w i) ^ (2 * k) * (c i) ^ 2 := by
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hbase : (1 : ℝ) ≤ 1 + w i := by linarith [hw i]
  have hpow : (1 + w i) ^ (2 * j) ≤ (1 + w i) ^ (2 * k) :=
    pow_le_pow_right₀ hbase (by omega)
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

theorem sum_spectralWeight_le_sum_top {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset ι) (c : ι → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ s, (w i) ^ (2 * j) * (c i) ^ 2 ≤
      ∑ i ∈ s, (1 + w i) ^ (2 * k) * (c i) ^ 2 := by
  have h1 : ∑ i ∈ s, (w i) ^ (2 * j) * (c i) ^ 2 ≤
      ∑ i ∈ s, (1 + w i) ^ (2 * j) * (c i) ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hbase : w i ≤ 1 + w i := by linarith [hw i]
    have hpow : (w i) ^ (2 * j) ≤ (1 + w i) ^ (2 * j) :=
      pow_le_pow_left₀ (hw i) hbase _
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact h1.trans (sum_spectralWeight_mono w hw s c hjk)

theorem norm_le_spectral_of_le_sum_iterates {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (N : (ι → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (c : ι → ℝ)
    (hc : (Function.support c).Finite)
    (hN : N c ≤ C * ∑ j ∈ Finset.range (k + 1),
      Real.sqrt (∑' i, (1 + w i) ^ (2 * j) * (c i) ^ 2)) :
    N c ≤ C * (k + 1) * Real.sqrt
      (∑' i, (1 + w i) ^ (2 * k) * (c i) ^ 2) := by
  classical
  let S : ℕ → ℝ := fun j => ∑' i, (1 + w i) ^ (2 * j) * (c i) ^ 2
  have hS_eq : ∀ j : ℕ, S j = ∑ i ∈ hc.toFinset,
      (1 + w i) ^ (2 * j) * (c i) ^ 2 := by
    intro j
    rw [show S j = ∑' i, (1 + w i) ^ (2 * j) * (c i) ^ 2 from rfl]
    refine tsum_eq_sum (fun i hi => ?_)
    have hc0 : c i = 0 := by
      by_contra h
      exact hi (hc.mem_toFinset.mpr (Function.mem_support.mpr h))
    simp [hc0]
  have hterm : ∀ j ∈ Finset.range (k + 1), Real.sqrt (S j) ≤ Real.sqrt (S k) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply Real.sqrt_le_sqrt
    rw [hS_eq j, hS_eq k]
    exact sum_spectralWeight_mono w hw hc.toFinset c hjk
  have hsum_le : ∑ j ∈ Finset.range (k + 1), Real.sqrt (S j) ≤
      (k + 1 : ℝ) * Real.sqrt (S k) := by
    calc ∑ j ∈ Finset.range (k + 1), Real.sqrt (S j)
        ≤ ∑ _j ∈ Finset.range (k + 1), Real.sqrt (S k) :=
          Finset.sum_le_sum hterm
      _ = (Finset.range (k + 1)).card • Real.sqrt (S k) := by rw [Finset.sum_const]
      _ = (k + 1 : ℝ) * Real.sqrt (S k) := by
          rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc N c ≤ C * ∑ j ∈ Finset.range (k + 1), Real.sqrt (S j) := hN
    _ ≤ C * ((k + 1 : ℝ) * Real.sqrt (S k)) :=
        mul_le_mul_of_nonneg_left hsum_le hC
    _ = C * (k + 1) * Real.sqrt (S k) := by ring

end DifferentialGeometry.Analysis.Spectral
