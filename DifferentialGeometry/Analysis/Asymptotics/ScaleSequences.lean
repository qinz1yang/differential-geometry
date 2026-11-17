module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Asymptotics

private theorem tendsto_natCast_add_one_atTop :
    Filter.Tendsto (fun i : ℕ => (i : ℝ) + 1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ : ∃ N : ℕ, b ≤ (N : ℝ) := exists_nat_ge b
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

theorem exists_seq_mem_Ioc_tendsto_zero (L : ℝ) (hL : 0 < L) :
    ∃ d : ℕ → ℝ,
      (∀ i, d i ∈ Set.Ioc 0 L) ∧ Filter.Tendsto d Filter.atTop (nhds 0) := by
  refine ⟨fun i => L / ((i : ℝ) + 1), ?_, ?_⟩
  · intro i
    refine ⟨div_pos hL (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    nlinarith [hL, (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i),
      (show (0 : ℝ) ≤ 1 from by norm_num)]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h

theorem exists_seq_scalar_mul_sq_tendsto_atTop (L : ℝ) (hL : 0 < L) :
    ∃ s d : ℕ → ℝ,
      (∀ i, d i ∈ Set.Ioc 0 L) ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun i => s i * d i ^ 2) Filter.atTop Filter.atTop := by
  refine ⟨fun i => ((i : ℝ) + 1) ^ 3 / L ^ 2, fun i => L / ((i : ℝ) + 1), ?_, ?_, ?_⟩
  · intro i
    refine ⟨div_pos hL (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    nlinarith [hL, (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i),
      (show (0 : ℝ) ≤ 1 from by norm_num)]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h
  · have hfun : (fun i : ℕ => (((i : ℝ) + 1) ^ 3 / L ^ 2) * (L / ((i : ℝ) + 1)) ^ 2)
        = fun i : ℕ => (i : ℝ) + 1 := by
      funext i
      have hL0 : L ≠ 0 := ne_of_gt hL
      field_simp
    rw [hfun]
    exact tendsto_natCast_add_one_atTop

theorem exists_seq_not_scalar_mul_sq_tendsto_atTop (L : ℝ) (hL : 0 < L) :
    ∃ s d : ℕ → ℝ,
      (∀ i, d i ∈ Set.Ioc 0 L) ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun i => s i * d i ^ 2) Filter.atTop Filter.atTop := by
  refine ⟨fun _ => (1 : ℝ), fun i => L / ((i : ℝ) + 1), ?_, ?_, ?_⟩
  · intro i
    refine ⟨div_pos hL (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    nlinarith [hL, (show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i),
      (show (0 : ℝ) ≤ 1 from by norm_num)]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h
  · intro hcontra
    have hzero : Filter.Tendsto (fun i : ℕ => L / ((i : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h
    have hsquare : Filter.Tendsto
        (fun i : ℕ => (L / ((i : ℝ) + 1)) ^ 2) Filter.atTop (nhds 0) := by
      simpa [pow_two] using hzero.mul hzero
    have hge : ∀ᶠ i : ℕ in Filter.atTop,
        (1 : ℝ) ≤ 1 * (L / ((i : ℝ) + 1)) ^ 2 :=
      hcontra.eventually_ge_atTop 1
    have hlt : ∀ᶠ i : ℕ in Filter.atTop, (L / ((i : ℝ) + 1)) ^ 2 < 1 :=
      hsquare.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨i, hi₁, hi₂⟩ := (hge.and hlt).exists
    simp only [one_mul] at hi₁
    linarith

end DifferentialGeometry.Analysis.Asymptotics
