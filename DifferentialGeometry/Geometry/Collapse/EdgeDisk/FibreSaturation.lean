module

public import DifferentialGeometry.Topology.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Maps.SaturatedFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

theorem preimage_singleton_subset_of_frontier {X B : Type*} [TopologicalSpace X] (f : X → B)
    {S : Set X} (hconn : ∀ x : X, IsPreconnected (f ⁻¹' {f x}))
    (hfront : ∀ x ∈ frontier S, f ⁻¹' {f x} ⊆ S) :
    ∀ x ∈ S, f ⁻¹' {f x} ⊆ S := by
  intro x hx y hy
  by_cases hmeet : (f ⁻¹' {f x} ∩ frontier S).Nonempty
  · obtain ⟨z, hzD, hzF⟩ := hmeet
    have h := hfront z hzF
    rw [show f z = f x from hzD] at h
    exact h hy
  · have hdisj : Disjoint (f ⁻¹' {f x}) (frontier S) :=
      disjoint_left.mpr fun z hz hzF => hmeet ⟨z, hz, hzF⟩
    rcases DifferentialGeometry.Topology.isPreconnected_subset_interior_or_subset_compl_closure
      (hconn x) hdisj with h | h
    · exact interior_subset (h hy)
    · exact absurd (subset_closure hx) (h (mem_preimage.mpr rfl))

theorem saturated_closed_image_of_frontier {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {f : X → B} (hf : IsProperMap f) {S : Set X} (hS : IsClosed S)
    (hconn : ∀ x : X, IsPreconnected (f ⁻¹' {f x}))
    (hfront : ∀ x ∈ frontier S, f ⁻¹' {f x} ⊆ S) :
    f ⁻¹' (f '' S) = S ∧ IsClosed (f '' S) := by
  obtain ⟨hcl, hpre⟩ := DifferentialGeometry.Topology.isClosed_image_and_preimage_image_eq f hf S hS
    fun x y hxy hx => preimage_singleton_subset_of_frontier f hconn hfront x hx
      (mem_preimage.mpr hxy.symm)
  exact ⟨hpre, hcl⟩

theorem range_eq_of_range_subset_of_isEmbedding {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {P Q X : Type*} [TopologicalSpace P]
    [ChartedSpace F P] [CompactSpace P] [Nonempty P] [TopologicalSpace Q] [ChartedSpace F Q]
    [T2Space Q] [ConnectedSpace Q] [TopologicalSpace X] {c : P → X} {d : Q → X}
    (hc : Continuous c) (hcinj : Injective c) (hd : Topology.IsEmbedding d)
    (hsub : range c ⊆ range d) : range c = range d := by
  let e := hd.toHomeomorph
  let h : P → Q := fun x => e.symm ⟨c x, hsub (mem_range_self x)⟩
  have hcont : Continuous h :=
    e.symm.continuous.comp (hc.subtype_mk fun x => hsub (mem_range_self x))
  have hinj : Injective h := by
    intro x y hxy
    have := congrArg (fun z => (e z : X)) hxy
    simp only [h, Homeomorph.apply_symm_apply] at this
    exact hcinj this
  have hsurj := DifferentialGeometry.Topology.surjective_of_continuous_injective (E := F) hcont hinj
  apply Subset.antisymm hsub
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ?_⟩
  have h1 := congrArg (fun z => (e z : X)) hx
  have h2 : ((e y : range d) : X) = d y := rfl
  simp only [h, Homeomorph.apply_symm_apply] at h1
  rw [h1, h2]

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
