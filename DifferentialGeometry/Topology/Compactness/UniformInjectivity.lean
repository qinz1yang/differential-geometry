import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import DifferentialGeometry.Topology.Embedding.Compact

open Set Filter Topology

namespace DifferentialGeometry.Topology.Compactness

set_option backward.isDefEq.respectTransparency false in
theorem exists_isClosedEmbedding_on_Icc
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [T2Space Z]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X × Icc (0 : ℝ) ρ → Z}
    (hf : Continuous f)
    (hzero : Function.Injective (fun x ↦ f (x, ⟨0, le_rfl, hρ.le⟩)))
    (hlocal : ∀ x, ∃ U ∈ 𝓝 (x, (⟨0, le_rfl, hρ.le⟩ : Icc (0 : ℝ) ρ)), InjOn f U) :
    ∃ ε > 0, ∃ hερ : ε < ρ,
      IsClosedEmbedding (fun z : X × Icc (0 : ℝ) ε ↦
        f (z.1, ⟨z.2.1, z.2.2.1, z.2.2.2.trans hερ.le⟩)) := by
  let t₀ : Icc (0 : ℝ) ρ := ⟨0, le_rfl, hρ.le⟩
  obtain ⟨V, hV, hinj⟩ := DifferentialGeometry.Topology.exists_injOn_prod_nhds_of_compact hf hzero hlocal
  have hV' : V ∈ comap (Subtype.val : Icc (0 : ℝ) ρ → ℝ) (𝓝 0) := by
    simpa only [t₀, nhds_subtype_eq_comap] using hV
  obtain ⟨A, hA, hAV⟩ := mem_comap.mp hV'
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp hA
  let ε := min (ρ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hδ)
  have hερ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  let j : Icc (0 : ℝ) ε → Icc (0 : ℝ) ρ := fun r ↦
    ⟨r.1, r.2.1, r.2.2.trans hερ.le⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjV : ∀ r, j r ∈ V := by
    intro r
    apply hAV
    apply hδA
    change dist r.1 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg r.2.1]
    exact (r.2.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  refine ⟨ε, hε, hερ, ?_⟩
  apply (hf.comp (continuous_id.prodMap hj)).isClosedEmbedding
  intro z w heq
  have heq' : (z.1, j z.2) = (w.1, j w.2) :=
    hinj ⟨mem_univ _, hjV z.2⟩ ⟨mem_univ _, hjV w.2⟩ heq
  exact Prod.ext (Prod.mk.inj heq').1
    (Subtype.ext (congrArg (fun y : Icc (0 : ℝ) ρ ↦ y.1) (Prod.mk.inj heq').2))

end DifferentialGeometry.Topology.Compactness
