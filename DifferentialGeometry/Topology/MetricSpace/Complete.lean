module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace DifferentialGeometry

theorem completeSpace_of_transitiveIsometries {X : Type*} [EMetricSpace X]
    [LocallyCompactSpace X] (o : X)
    (h : ∀ x : X, ∃ e : X ≃ᵢ X, e o = x) : CompleteSpace X := by
  obtain ⟨K, hK, ho⟩ := exists_compact_mem_nhds o
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp ho
  refine ⟨fun {f} hf => ?_⟩
  obtain ⟨t, ht, hsmall⟩ := (EMetric.cauchy_iff.mp hf).2 ε hε
  obtain ⟨x, hx⟩ := hf.1.nonempty_of_mem ht
  obtain ⟨e, he⟩ := h x
  have himage : e '' K ∈ f := mem_of_superset ht (by
    intro y hy
    refine ⟨e.symm y, hball ?_, e.apply_symm_apply y⟩
    change edist (e.symm y) o < ε
    rw [← e.edist_eq, e.apply_symm_apply, he]
    exact hsmall y hy x hx)
  obtain ⟨y, _, hy⟩ := (hK.image e.continuous).isComplete f hf
    (le_principal_iff.mpr himage)
  exact ⟨y, hy⟩

end DifferentialGeometry
