module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_uniform_separation_of_locallyInjOn {X Y : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → Y} (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ δ > 0, ∀ x ∈ K, ∀ z ∈ K, dist x z < δ → f x = f z → x = z := by
  choose! U hU hinj using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun z : K => interior (U z))
    hK (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hU z hz)⟩)
  refine ⟨δ, hδ, fun x hx z _ hxz hF => ?_⟩
  obtain ⟨i, hi⟩ := hball x hx
  have hxU : x ∈ U i := interior_subset (hi (Metric.mem_ball_self hδ))
  have hzU : z ∈ U i := interior_subset (hi (by rw [Metric.mem_ball, dist_comm]; exact hxz))
  exact hinj i i.2 hxU hzU hF

end DifferentialGeometry.Topology
