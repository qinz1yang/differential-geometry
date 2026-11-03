module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open Set Filter Metric
open scoped Topology

theorem mem_frontier_sublevel_of_positively_homogeneous {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ}
    (hhom : ∀ (t : ℝ) (x : X), 0 ≤ t → F (t • x) = t * F x) {x : X} (hx : F x = 1) :
    x ∈ frontier {y : X | F y ≤ 1} := by
  refine ⟨subset_closure (show x ∈ {y : X | F y ≤ 1} from hx.le), fun hint => ?_⟩
  have hnhds : {y : X | F y ≤ 1} ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hint
  have hcont : ContinuousAt (fun t : ℝ => t • x) 1 :=
    (continuous_id.smul continuous_const).continuousAt
  have hpre : {t : ℝ | t • x ∈ {y : X | F y ≤ 1}} ∈ 𝓝 (1 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using hnhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hmem : (1 + ε / 2) ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h2 : F ((1 + ε / 2) • x) ≤ 1 := hball hmem
  rw [hhom _ _ (by linarith), hx] at h2
  linarith
