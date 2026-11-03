module

public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Connected.FinitePartition

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology

theorem eq_of_preconnected_of_mem_endpoints
    {X : Type*} [TopologicalSpace X] {T A : Set X} {e : Icc (0 : ℝ) 1 ≃ₜ T}
    (hA : IsPreconnected A) (hAT : A ⊆ T)
    (h0 : (e 0 : X) ∈ A) (h1 : (e 1 : X) ∈ A) : A = T := by
  let A' : Set T := Subtype.val ⁻¹' A
  have hA' : IsPreconnected A' := by
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    rw [image_preimage_eq_of_subset (by simpa using hAT)]
    exact hA
  have hpre : IsPreconnected (e.symm '' A') :=
    hA'.image e.symm e.symm.continuous.continuousOn
  have hmem0 : (0 : Icc (0 : ℝ) 1) ∈ e.symm '' A' := by
    refine ⟨⟨e 0, (e 0).2⟩, ?_, e.symm_apply_apply 0⟩
    exact h0
  have hmem1 : (1 : Icc (0 : ℝ) 1) ∈ e.symm '' A' := by
    refine ⟨⟨e 1, (e 1).2⟩, ?_, e.symm_apply_apply 1⟩
    exact h1
  apply Subset.antisymm hAT
  intro x hxT
  obtain ⟨a, haA, hae⟩ := hpre.Icc_subset hmem0 hmem1 (e.symm ⟨x, hxT⟩).2
  have hax : a = ⟨x, hxT⟩ := by
    have := congrArg e hae
    simpa using this
  rw [hax] at haA
  exact haA

theorem exists_member_eq_of_isConnected_of_finite_closed_partition
    {X : Type*} [TopologicalSpace X] {C : Set (Set X)}
    (hC : C.Finite) (hclosed : ∀ T ∈ C, IsClosed T)
    (hdis : C.PairwiseDisjoint id)
    (_harc : ∀ T ∈ C, Nonempty (Icc (0 : ℝ) 1 ≃ₜ T))
    {A W : Set X} {p q : X} (hA : IsConnected A)
    (hcover : A ⊆ ⋃₀ C) (hW : A ∩ W = {p, q}) (hpq : p ≠ q)
    (hmarks : ∀ T ∈ C, ∃ e : Icc (0 : ℝ) 1 ≃ₜ T,
      T ∩ W = {(e 0 : X), (e 1 : X)}) :
    A ∈ C := by
  obtain ⟨T, ⟨hTC, hAT⟩, -⟩ :=
    existsUnique_subset_of_isConnected_of_finite_closed_partition hA hC hclosed hdis hcover
  obtain ⟨e, hTW⟩ := hmarks T hTC
  have hpA : p ∈ A := by
    have : p ∈ A ∩ W := by rw [hW]; simp
    exact this.1
  have hqA : q ∈ A := by
    have : q ∈ A ∩ W := by rw [hW]; simp
    exact this.1
  have hpW : p ∈ W := by
    have : p ∈ A ∩ W := by rw [hW]; simp
    exact this.2
  have hqW : q ∈ W := by
    have : q ∈ A ∩ W := by rw [hW]; simp
    exact this.2
  have hpT : p ∈ T := hAT hpA
  have hqT : q ∈ T := hAT hqA
  have hpEnds : p = (e 0 : X) ∨ p = (e 1 : X) := by
    have hp : p ∈ T ∩ W := ⟨hpT, hpW⟩
    rw [hTW] at hp
    simpa using hp
  have hqEnds : q = (e 0 : X) ∨ q = (e 1 : X) := by
    have hq : q ∈ T ∩ W := ⟨hqT, hqW⟩
    rw [hTW] at hq
    simpa using hq
  have hends : (e 0 : X) ∈ A ∧ (e 1 : X) ∈ A := by
    rcases hpEnds with hp0 | hp1 <;> rcases hqEnds with hq0 | hq1
    · exact (hpq (hp0.trans hq0.symm)).elim
    · exact ⟨hp0 ▸ hpA, hq1 ▸ hqA⟩
    · exact ⟨hq0 ▸ hqA, hp1 ▸ hpA⟩
    · exact (hpq (hp1.trans hq1.symm)).elim
  have heq := eq_of_preconnected_of_mem_endpoints (e := e) hA.isPreconnected hAT
    hends.1 hends.2
  rw [heq]
  exact hTC

end DifferentialGeometry.Topology
