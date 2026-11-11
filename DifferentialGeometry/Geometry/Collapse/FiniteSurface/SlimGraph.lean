module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Analysis.Calculus.Inverse.MonotoneRoot
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_continuousOn_root_of_deriv {Z : Type*} [TopologicalSpace Z] {f : ℝ × Z → ℝ}
    {a b c : ℝ} (hf : Continuous f)
    (hderiv : ∀ z, ∀ t ∈ Ioo (-b) b, 0 < deriv (fun t => f (t, z)) t)
    (hval : ∀ t ∈ Icc (-b) b, ∀ z, |f (t, z) - t| < c) (hc : 0 < c) (habc : a + c ≤ b) :
    ∃ T : ℝ × Z → ℝ, ContinuousOn T (Icc (-a) a ×ˢ univ) ∧
      ∀ s ∈ Icc (-a) a, ∀ z, T (s, z) ∈ Ioo (-b) b ∧ f (T (s, z), z) = s ∧
        |T (s, z) - s| < c ∧ ∀ t ∈ Icc (-b) b, f (t, z) = s → t = T (s, z) := by
  refine DifferentialGeometry.Analysis.exists_continuousOn_unique_root hf (fun z => ?_) hval hc habc
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  exact hderiv z t ht

theorem interpolation_enclosure {t f c a u : ℝ} (hc : |f - t| < c) (hu : u ∈ Icc (0 : ℝ) 1) :
    |(1 - u) * t + u * f - t| < c ∧ (|(1 - u) * t + u * f| ≤ a → |t| < a + c) := by
  have heq : (1 - u) * t + u * f - t = u * (f - t) := by ring
  have hlt : |(1 - u) * t + u * f - t| < c := by
    rw [heq, abs_mul, abs_of_nonneg hu.1]
    calc u * |f - t| ≤ 1 * |f - t| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ < c := by rw [one_mul]; exact hc
  refine ⟨hlt, fun ha => ?_⟩
  have := abs_sub_abs_le_abs_sub ((1 - u) * t + u * f) t
  have h2 := abs_sub_comm ((1 - u) * t + u * f) t
  linarith [abs_sub_abs_le_abs_sub t ((1 - u) * t + u * f)]

theorem three_quarters_lt_interpolation_deriv {d u : ℝ} (hd : 3 / 4 < d) (hu : u ∈ Icc (0 : ℝ) 1) :
    3 / 4 < (1 - u) * 1 + u * d := by
  rcases eq_or_lt_of_le hu.2 with h | h
  · rw [h]; linarith
  · have : 0 ≤ u * (d - 3 / 4) := mul_nonneg hu.1 (by linarith)
    linarith

theorem slimChart_constants {Δ σ β : ℝ} (hΔ : 1 ≤ Δ) (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 100)
    (hβ : β ≤ 1) :
    Real.sqrt ((19 * (10 ^ 6 * Δ) / 20) ^ 2 + (10 ^ 3 * Δ) ^ 2) < 96 / 100 * (10 ^ 6 * Δ) ∧
    Real.sqrt ((19 * (10 ^ 6 * Δ) / 20 + 2 * (10 ^ 6 * Δ)) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
      3 * (10 ^ 6 * Δ) ∧
    Real.sqrt ((9 * (10 ^ 6 * Δ) / 10 + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) + β <
      91 / 100 * (10 ^ 6 * Δ) ∧
    2 * (Δ / 100) < 19 * (10 ^ 6 * Δ) / 20 - 9 * (10 ^ 6 * Δ) / 10 ∧
    9 * (10 ^ 6 * Δ) / 10 + 3 * (Δ / 100) < 19 * (10 ^ 6 * Δ) / 20 ∧
    4 * (10 ^ 6 * Δ) < 10 ^ 6 * Δ / σ := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔsq : 0 < Δ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, by linarith, by linarith, ?_⟩
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · have hpos : 0 < 91 / 100 * (10 ^ 6 * Δ) - β := by linarith
    have hlow : 909999 * Δ ≤ 91 / 100 * (10 ^ 6 * Δ) - β := by linarith
    have hsq : (909999 * Δ) ^ 2 ≤ (91 / 100 * (10 ^ 6 * Δ) - β) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    have : Real.sqrt ((9 * (10 ^ 6 * Δ) / 10 + Δ / 100) ^ 2 + (10 ^ 3 * Δ) ^ 2) <
        91 / 100 * (10 ^ 6 * Δ) - β := by
      rw [Real.sqrt_lt' hpos]
      nlinarith
    linarith
  · rw [lt_div_iff₀ hσ₀]
    nlinarith

end DifferentialGeometry.Geometry.Collapse
