import Mathlib.Topology.MetricSpace.Sequences
import DifferentialGeometry.Geometry.Collapse.SublevelCore.UniformJointScale
import DifferentialGeometry.Analysis.Calculus.UniformParameter

set_option autoImplicit false

open Filter Set Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_uniform_scale_of_continuous_on_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    (f : K → ℝ) (hf : Continuous f) (T : ℝ) :
    ∃ V : ℝ, T ≤ V ∧ ∀ p : K, ∃ s ∈ Icc T V, f p ≤ s := by
  obtain ⟨V, hTV, α₀, hV⟩ := DifferentialGeometry.Analysis.exists_uniform_parameter_interval_of_eventual_witnesses
    (X := fun _ => K) (fun _ p s => f p ≤ s) T (by
      intro a _ p
      obtain ⟨x, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := p) (fun _ => mem_univ _)
      refine ⟨φ, hφ, max T (f x + 1), le_max_left _ _, ?_⟩
      have hev := ((hf.tendsto x).comp hlim).eventually (gt_mem_nhds (lt_add_one (f x)))
      filter_upwards [hev] with j hj
      exact hj.le.trans (le_max_right _ _))
  exact ⟨V, hTV, fun p => hV (α₀ + 1) (Nat.lt_succ_self α₀) p⟩

end DifferentialGeometry.Geometry.Collapse
