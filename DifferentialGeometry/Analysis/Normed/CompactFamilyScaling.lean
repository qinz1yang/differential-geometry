module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Set Metric
open scoped Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem compact_family_small_scaling
    {P E : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : C(P, E))
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Icc (0 : ℝ) ε, ∀ p : P, a + r • f p ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  obtain ⟨C, hC⟩ := (isCompact_range f.continuous.norm).bddAbove
  let B : ℝ := max C 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hb (p : P) : ‖f p‖ ≤ B :=
    (hC (mem_range_self p)).trans ((le_max_left C 0).trans (by dsimp [B]; linarith))
  let ε : ℝ := (δ / 2) / B
  have hε : 0 < ε := div_pos (half_pos hδ) hB
  refine ⟨ε, hε, ?_⟩
  intro r hr p
  apply hδU
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr.1]
  calc
    r * ‖f p‖ ≤ r * B := mul_le_mul_of_nonneg_left (hb p) hr.1
    _ ≤ ε * B := mul_le_mul_of_nonneg_right hr.2 hB.le
    _ = δ / 2 := div_mul_cancel₀ _ (ne_of_gt hB)
    _ < δ := half_lt_self hδ

end DifferentialGeometry.RicciFlow.Surgery.Topology
