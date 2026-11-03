/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

variable {X ι : Type*} [TopologicalSpace X]

theorem isClosed_sdiff_connectedComponentIn_of_finite_closed_cover
    {S : Set X} {t : Set ι} (ht : t.Finite) (C : ι → Set X)
    (hclosed : ∀ i ∈ t, IsClosed (C i)) (hconn : ∀ i ∈ t, IsPreconnected (C i))
    (hcover : S = ⋃ i ∈ t, C i) (x : X) :
    IsClosed (S \ connectedComponentIn S x) := by
  classical
  let d := {i ∈ t | ¬C i ⊆ connectedComponentIn S x}
  have hsub (i : ι) (hi : i ∈ t) : C i ⊆ S := by
    rw [hcover]
    exact subset_iUnion_of_subset i (subset_iUnion_of_subset hi Subset.rfl)
  have hdis (i : ι) (hi : i ∈ d) : Disjoint (C i) (connectedComponentIn S x) := by
    rw [disjoint_left]
    intro p hpC hp
    apply hi.2
    have hCp := (hconn i hi.1).subset_connectedComponentIn hpC (hsub i hi.1)
    rwa [← connectedComponentIn_eq hp] at hCp
  have heq : S \ connectedComponentIn S x = ⋃ i ∈ d, C i := by
    ext p
    constructor
    · rintro ⟨hpS, hpnot⟩
      rw [hcover] at hpS
      obtain ⟨i, hi, hpC⟩ := mem_iUnion₂.mp hpS
      exact mem_iUnion₂.mpr ⟨i, ⟨hi, fun h => hpnot (h hpC)⟩, hpC⟩
    · intro hp
      obtain ⟨i, hi, hpC⟩ := mem_iUnion₂.mp hp
      exact ⟨hsub i hi.1 hpC, fun h => Set.disjoint_left.mp (hdis i hi) hpC h⟩
  rw [heq]
  exact (ht.subset fun _ hi => hi.1).isClosed_biUnion fun i hi => hclosed i hi.1

theorem IsPreconnected.subset_of_finite_disjoint_closed_cover
    {C : Set X} {F : ι → Set X} [Finite ι] [Nonempty ι]
    (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    (hcover : (⋃ i, F i) = Cᶜ) {S : Set X} (hS : IsPreconnected S)
    (hSne : S.Nonempty) (hSC : S ⊆ Cᶜ) : ∃ i, S ⊆ F i := by
  classical
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcover ▸ hSC hx₀)
  refine ⟨i₀, fun y hy => ?_⟩
  by_contra hyi
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp (hcover ▸ hSC hy)
  have hne : i₁ ≠ i₀ := fun h => hyi (h ▸ hi₁)
  let V : Set X := ⋃ i ∈ ({i₀}ᶜ : Set ι), F i
  have hV : IsClosed V := (Set.toFinite _).isClosed_biUnion fun i _ => hclosed i
  have hdisjV : Disjoint (F i₀) V := by
    rw [Set.disjoint_left]
    rintro x hx hxV
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxV
    exact (hdisj (Ne.symm (by simpa using hj))).le_bot ⟨hx, hxj⟩
  have hinter : S ∩ (F i₀ ∩ V) = ∅ := by
    rw [show F i₀ ∩ V = ∅ from Set.disjoint_iff_inter_eq_empty.mp hdisjV]
    simp
  have hsub : S ⊆ F i₀ ∪ V := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover ▸ hSC hz)
    by_cases hji : j = i₀
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, by simpa using hji, hj⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS (F i₀) V (hclosed i₀) hV hsub
    hinter with h | h
  · exact hyi (h hy)
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (h hx₀)
    exact (hdisj (Ne.symm (by simpa using hj))).le_bot ⟨hi₀, hxj⟩

end DifferentialGeometry.Topology
