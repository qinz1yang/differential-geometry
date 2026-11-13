module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_pos_mul_norm_le_of_continuousOn_homogeneous
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set X} (hK : IsCompact K) {f : X × V → ℝ}
    (hf : ContinuousOn f (K ×ˢ univ))
    (hhom : ∀ y ∈ K, ∀ (t : ℝ) (v : V), f (y, t • v) = |t| * f (y, v))
    (hpos : ∀ z ∈ K ×ˢ _root_.Metric.sphere (0 : V) 1, 0 < f z) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ v : V,
      m * ‖v‖ ≤ f (y, v) ∧ f (y, v) ≤ C * ‖v‖ := by
  have hS : IsCompact (K ×ˢ _root_.Metric.sphere (0 : V) 1) :=
    hK.prod (isCompact_sphere 0 1)
  have hSsub : K ×ˢ _root_.Metric.sphere (0 : V) 1 ⊆ K ×ˢ univ :=
    prod_mono (Subset.refl _) (subset_univ _)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hf.mono hSsub)
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ z ∈ K ×ˢ _root_.Metric.sphere (0 : V) 1, m ≤ f z := by
    rcases (K ×ˢ _root_.Metric.sphere (0 : V) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by simp [h] at hz⟩
    · obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn h (hf.mono hSsub)
      exact ⟨f z0, hpos z0 hz0, fun z hz => hmin hz⟩
  refine ⟨m, max C 0, hm0, le_max_right _ _, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · have hf0 : f (y, 0) = 0 := by
      simpa only [zero_smul, abs_zero, zero_mul] using hhom y hy 0 (0 : V)
    simp only [hv, norm_zero, mul_zero, hf0, le_refl, and_self]
  · let r : ℝ := ‖v‖
    have hr0 : 0 < r := norm_pos_iff.2 hv
    let u : V := r⁻¹ • v
    have humem : (y, u) ∈ K ×ˢ _root_.Metric.sphere (0 : V) 1 := by
      refine ⟨hy, ?_⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖r⁻¹ • v‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
    have hvu : v = r • u := by
      change v = r • (r⁻¹ • v)
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hfv : f (y, v) = r * f (y, u) := by
      calc f (y, v) = f (y, r • u) := congrArg (fun w => f (y, w)) hvu
        _ = r * f (y, u) := by rw [hhom y hy, abs_of_pos hr0]
    have hCu : f (y, u) ≤ C := by
      have h := hC (y, u) humem
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    change m * r ≤ f (y, v) ∧ f (y, v) ≤ max C 0 * r
    rw [hfv]
    constructor
    · rw [mul_comm m r]
      exact mul_le_mul_of_nonneg_left (hm _ humem) hr0.le
    · rw [mul_comm (max C 0) r]
      exact mul_le_mul_of_nonneg_left (hCu.trans (le_max_left _ _)) hr0.le

end DifferentialGeometry.Analysis
