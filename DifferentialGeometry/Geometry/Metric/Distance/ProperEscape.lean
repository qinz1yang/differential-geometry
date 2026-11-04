module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import DifferentialGeometry.Topology.EMetricSpace.CompactImage

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry

theorem exists_edist_gt_of_isProperMap {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ≥0 → X} (hγ : IsProperMap γ) (s : ℝ≥0) {R : ℝ}
    (hball : IsCompact (Metric.closedEBall (γ s) (ENNReal.ofReal R))) (T : ℝ) :
    ∃ t : ℝ≥0, T ≤ t ∧ ENNReal.ofReal R < edist (γ s) (γ t) ∧
      edist (γ s) (γ t) ≠ ⊤ := by
  by_contra h
  have hnot : ∀ t : ℝ≥0, T ≤ t →
      ¬ (ENNReal.ofReal R < edist (γ s) (γ t) ∧ edist (γ s) (γ t) ≠ ⊤) := by
    intro t htT hcon
    exact h ⟨t, htT, hcon.1, hcon.2⟩
  have hfin : ∀ t : ℝ≥0, edist (γ s) (γ t) ≠ ⊤ := fun t =>
    (EMetric.edist_lt_top_of_continuous_of_preconnected hγ.continuous s t).ne
  have hpre : IsCompact (γ ⁻¹' Metric.closedEBall (γ s) (ENNReal.ofReal R)) :=
    hγ.isCompact_preimage hball
  have hbdd : BddAbove ((fun t : ℝ≥0 => t) ''
      (γ ⁻¹' Metric.closedEBall (γ s) (ENNReal.ofReal R))) :=
    hpre.bddAbove_image continuous_id.continuousOn
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt (B : ℝ)
  let t : ℝ≥0 := ⟨max T 0 + n, by positivity⟩
  have htT : T ≤ t := by
    change T ≤ max T 0 + n
    exact (le_max_left T 0).trans
      (le_add_of_nonneg_right (show (0 : ℝ) ≤ n from Nat.cast_nonneg n))
  have hBt : B < t := by
    rw [← NNReal.coe_lt_coe]
    change (B : ℝ) < max T 0 + n
    have hnle : (n : ℝ) ≤ max T 0 + n :=
      le_add_of_nonneg_left (le_max_right T 0)
    linarith
  have hmem : γ t ∈ Metric.closedEBall (γ s) (ENNReal.ofReal R) := by
    rw [Metric.mem_closedEBall']
    by_cases hlt : ENNReal.ofReal R < edist (γ s) (γ t)
    · exact absurd ⟨hlt, hfin t⟩ (hnot t htT)
    · exact le_of_not_gt hlt
  have hle : t ≤ B := hB ⟨t, hmem, rfl⟩
  exact (not_le_of_gt hBt) hle

end DifferentialGeometry
