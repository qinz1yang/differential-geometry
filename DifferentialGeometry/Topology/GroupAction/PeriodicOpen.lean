module

public import Mathlib.Topology.LocallyFinite
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

set_option autoImplicit false

open Set Filter

namespace DifferentialGeometry.Topology


theorem isOpen_setOf_forall_periodic_translate_mem {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {τ : E} (hτ : τ ≠ 0) {K : Set E} (hK : IsCompact K)
    {V : Set X} (hV : IsOpen V) :
    IsOpen {q : E × X | (∃ k : ℤ, q.1 + (k : ℝ) • τ ∈ K) → q.2 ∈ V} := by
  have hτn : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hK.isBounded
  have hLF : LocallyFinite (fun k : ℤ => (fun z : E => z + (k : ℝ) • τ) ⁻¹' K) := by
    intro x
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    set N : ℤ := ⌈(R + ‖x‖ + 1) / ‖τ‖⌉
    refine (Set.finite_Icc (-N) N).subset ?_
    rintro k ⟨w, hwK, hwB⟩
    have h1 : ‖w + (k : ℝ) • τ‖ ≤ R := by
      simpa [dist_zero_right] using hR hwK
    have h2 : ‖w‖ < ‖x‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w x
      rw [Metric.mem_ball, dist_eq_norm] at hwB
      linarith
    have h3 : |(k : ℝ)| * ‖τ‖ ≤ R + ‖x‖ + 1 := by
      have : ‖(k : ℝ) • τ‖ ≤ ‖w + (k : ℝ) • τ‖ + ‖w‖ := by
        have := norm_sub_le (w + (k : ℝ) • τ) w
        simpa using this
      rw [norm_smul, Real.norm_eq_abs] at this
      linarith
    have h4 : |(k : ℝ)| ≤ (N : ℝ) := by
      calc |(k : ℝ)| ≤ (R + ‖x‖ + 1) / ‖τ‖ := by rw [le_div_iff₀ hτn]; exact h3
        _ ≤ (N : ℝ) := Int.le_ceil _
    rw [abs_le] at h4
    constructor
    · have : ((-N : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith [h4.1]
      exact_mod_cast this
    · exact_mod_cast h4.2
  have hS : IsClosed {z : E | ∃ k : ℤ, z + (k : ℝ) • τ ∈ K} := by
    have := hLF.isClosed_iUnion (fun k => hK.isClosed.preimage (continuous_id.add continuous_const))
    convert this using 1
    ext z; simp
  have : {q : E × X | (∃ k : ℤ, q.1 + (k : ℝ) • τ ∈ K) → q.2 ∈ V} =
      ({z : E | ∃ k : ℤ, z + (k : ℝ) • τ ∈ K}ᶜ ×ˢ (univ : Set X)) ∪ ((univ : Set E) ×ˢ V) := by
    ext ⟨z, y⟩
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and]
    tauto
  rw [this]
  exact (hS.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hV)

end DifferentialGeometry.Topology
