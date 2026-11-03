module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace DifferentialGeometry.Topology

theorem exists_pos_forall_notMem_of_compact_inter_level_subset_open
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {C : Set X} (hC : IsClosed C) {K : Set X} (hK : IsCompact K) {U : Set X} (hU : IsOpen U)
    {c : ℝ} (h : ∀ x ∈ K, f x = c → x ∈ C → x ∈ U) :
    ∃ δ > 0, ∀ x ∈ K, |f x - c| ≤ δ → x ∉ U → x ∉ C := by
  let A : Set X := K ∩ C ∩ Uᶜ
  have hA : IsCompact A := (hK.inter_right hC).diff hU
  have hc : c ∉ f '' A := by
    rintro ⟨x, hx, hxc⟩
    exact hx.2 (h x hx.1.1 hxc hx.1.2)
  have hclosed : IsClosed (f '' A) := (hA.image hf).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hc)
  refine ⟨ε / 2, half_pos hε, fun x hxK hsmall hxU hxC => ?_⟩
  have hxA : x ∈ A := ⟨⟨hxK, hxC⟩, hxU⟩
  have hxnot : f x ∉ Metric.ball c ε := fun hxmem => hball hxmem ⟨x, hxA, rfl⟩
  have hge : ε ≤ |f x - c| := by
    rw [Metric.mem_ball, Real.dist_eq] at hxnot
    exact not_lt.mp hxnot
  linarith

end DifferentialGeometry.Topology
