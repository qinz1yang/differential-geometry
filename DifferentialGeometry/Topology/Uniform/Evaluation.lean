module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem continuousOn_prod_of_uniform_time_sequence_convergence
    {E F : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] {U : Set E} (hU : IsOpen U) {J : Set ℝ}
    {f : ℝ → E → F}
    (hspace : ∀ t ∈ J, ContinuousOn (f t) U)
    (htime : ∀ t ∈ J, ∀ τ : ℕ → ℝ, (∀ n, τ n ∈ J) → Tendsto τ atTop (𝓝 t) →
      ∀ K : Set E, IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun n => f (τ n)) (f t) atTop K) :
    ContinuousOn (fun q : ℝ × E => f q.1 q.2) (J ×ˢ U) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (s := J ×ˢ U)
    (x := (t, y)) ⟨ht, hy⟩]
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  have hval := continuous_subtype_val.continuousAt.tendsto.comp hq
  have hτ : Tendsto (fun n => (q n).val.1) atTop (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp hval
  have hyseq : Tendsto (fun n => (q n).val.2) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hval
  obtain ⟨K, hK, hyK, hKU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hy)
  have hKnhds : K ∈ 𝓝 y := mem_of_superset
    (isOpen_interior.mem_nhds (hyK (mem_singleton y))) interior_subset
  have hunif := htime t ht (fun n => (q n).val.1)
    (fun n => (q n).property.1) hτ K hK hKU
  exact hunif.tendsto_comp ((hspace t ht y hy).mono hKU)
    (tendsto_nhdsWithin_iff.mpr ⟨hyseq, hyseq.eventually hKnhds⟩)

end DifferentialGeometry.Topology
