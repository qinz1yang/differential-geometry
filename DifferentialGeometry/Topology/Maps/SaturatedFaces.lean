module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

set_option autoImplicit false
open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem frontier_saturated_of_eq_preimage {M B : Type*} [TopologicalSpace M] {f : M → B}
    {Z : Set M} {T : Set B} (h : frontier Z = f ⁻¹' T) {p q : M} (hpq : f p = f q)
    (hp : p ∈ frontier Z) : q ∈ frontier Z := by
  rw [h] at hp ⊢
  change f q ∈ T
  rw [← hpq]
  exact hp

theorem isPreconnected_subset_interior_or_subset_compl_closure {X : Type*} [TopologicalSpace X]
    {s A : Set X} (hs : IsPreconnected s) (h : Disjoint s (frontier A)) :
    s ⊆ interior A ∨ s ⊆ (closure A)ᶜ := by
  apply hs.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
  · exact Set.disjoint_left.mpr fun x hx hx' => hx' (interior_subset_closure hx)
  · intro x hx
    by_cases hint : x ∈ interior A
    · exact Or.inl hint
    · right
      intro hcl
      exact Set.disjoint_left.mp h hx ⟨hcl, hint⟩

theorem not_mem_interior_of_same_fiber {M B : Type*} [TopologicalSpace M] (f : M → B)
    (X Z : Set M) (hconn : ∀ p ∈ X, IsPreconnected {q | q ∈ X ∧ f q = f p})
    (hsat : ∀ p ∈ X, ∀ q ∈ X, f p = f q → p ∈ frontier Z → q ∈ frontier Z)
    {p q : M} (hp : p ∈ X) (hq : q ∈ X) (hpq : f p = f q) (hpZ : p ∉ interior Z) :
    q ∉ interior Z := by
  by_cases hmeet : ∃ r, (r ∈ X ∧ f r = f p) ∧ r ∈ frontier Z
  · obtain ⟨r, ⟨hrX, hr⟩, hrZ⟩ := hmeet
    have hqZ := hsat r hrX q hq (hr.trans hpq) hrZ
    exact fun hint => hqZ.2 hint
  · have hdisj : Disjoint {r | r ∈ X ∧ f r = f p} (frontier Z) :=
      Set.disjoint_left.mpr fun r hr hrZ => hmeet ⟨r, hr, hrZ⟩
    rcases isPreconnected_subset_interior_or_subset_compl_closure (hconn p hp) hdisj with h | h
    · exact absurd (h ⟨hp, rfl⟩) hpZ
    · exact fun hint => h ⟨hq, hpq.symm⟩ (interior_subset_closure hint)

theorem isClosed_image_and_preimage_image_eq {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] (f : X → B) (hf : IsProperMap f) (A : Set X) (hA : IsClosed A)
    (hsat : ∀ p q, f p = f q → p ∈ A → q ∈ A) :
    IsClosed (f '' A) ∧ f ⁻¹' (f '' A) = A := by
  refine ⟨hf.isClosedMap A hA, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, hpq⟩
    exact hsat p q hpq hp
  · intro hq
    exact ⟨q, hq, rfl⟩

theorem eq_fiber_of_isPreconnected_of_isolated {M B : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace B] (f : M → B) (X S : Set M) (D : Set B) (hX : IsOpen X)
    (hf : ContinuousOn f X) (hS : IsPreconnected S) (hSX : S ∩ X = X ∩ f ⁻¹' D) {w : B}
    (hiso : ∃ O : Set B, IsOpen O ∧ O ∩ D = {w}) (hcpt : IsCompact (X ∩ f ⁻¹' {w}))
    (hne : (X ∩ f ⁻¹' {w}).Nonempty) : S = X ∩ f ⁻¹' {w} := by
  obtain ⟨O, hO, hOD⟩ := hiso
  have hwD : w ∈ D := by
    have : w ∈ O ∩ D := by rw [hOD]; exact rfl
    exact this.2
  have hfibS : X ∩ f ⁻¹' {w} ⊆ S := by
    intro x hx
    have : x ∈ X ∩ f ⁻¹' D := ⟨hx.1, by
      have h := hx.2
      change f x ∈ D
      rw [show f x = w from h]
      exact hwD⟩
    rw [← hSX] at this
    exact this.1
  apply Subset.antisymm _ hfibS
  set u : Set M := X ∩ f ⁻¹' O
  set v : Set M := (X ∩ f ⁻¹' {w})ᶜ
  have hu : IsOpen u := hf.isOpen_inter_preimage hX hO
  have hv : IsOpen v := hcpt.isClosed.isOpen_compl
  by_contra hnot
  obtain ⟨y, hyS, hyfib⟩ := Set.not_subset.mp hnot
  obtain ⟨x₀, hx₀⟩ := hne
  have hsuv : S ⊆ u ∪ v := by
    intro x hx
    by_cases hxf : x ∈ X ∩ f ⁻¹' {w}
    · left
      refine ⟨hxf.1, ?_⟩
      change f x ∈ O
      rw [show f x = w from hxf.2]
      have : w ∈ O ∩ D := by rw [hOD]; exact rfl
      exact this.1
    · exact Or.inr hxf
  obtain ⟨z, hzS, hzu, hzv⟩ := hS u v hu hv hsuv ⟨x₀, hfibS hx₀, (hsuv (hfibS hx₀)).resolve_right
    (fun h => h hx₀)⟩ ⟨y, hyS, hyfib⟩
  apply hzv
  have hzD : z ∈ X ∩ f ⁻¹' D := by rw [← hSX]; exact ⟨hzS, hzu.1⟩
  have hzOD : f z ∈ O ∩ D := ⟨hzu.2, hzD.2⟩
  rw [hOD] at hzOD
  exact ⟨hzu.1, hzOD⟩

theorem exists_isOpen_inter_preimage_eq_singleton_of_hasDerivAt {g : ℝ → ℝ} {a g' : ℝ}
    (hg : HasDerivAt g g' a) (hg' : g' ≠ 0) :
    ∃ O : Set ℝ, IsOpen O ∧ O ∩ g ⁻¹' {g a} = {a} := by
  have h := hg.eventually_ne (c := g a) hg'
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h
  obtain ⟨O, hO, hOopen, haO⟩ := h
  refine ⟨O, hOopen, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hzO, hz⟩
    by_contra hne
    exact hO z hzO hne hz
  · rintro rfl
    exact ⟨haO, rfl⟩

theorem mem_interior_of_forall_pos_of_frontier_exists_eq_zero {X : Type*} [TopologicalSpace X]
    {ι : Type*} {M C : Set X} {f : ι → X → ℝ}
    (hsub : M ∩ C = {x | x ∈ C ∧ ∀ i, 0 ≤ f i x})
    (hfront : ∀ x ∈ frontier M ∩ C, ∃ i, f i x = 0)
    {x : X} (hx : x ∈ C) (hpos : ∀ i, 0 < f i x) : x ∈ interior M := by
  have hxM : x ∈ M := by
    have hmem : x ∈ M ∩ C := by
      rw [hsub]
      exact ⟨hx, fun i => (hpos i).le⟩
    exact hmem.1
  by_contra hxint
  obtain ⟨i, hi⟩ := hfront x ⟨⟨subset_closure hxM, hxint⟩, hx⟩
  exact (hpos i).ne' hi

theorem subset_of_isClosed_of_locally_saturated_fibre
    {X B : Type*} [TopologicalSpace X] {p : X → B} {F : Set X} (hF : IsClosed F)
    (hloc : ∀ x ∈ F, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ p ⁻¹' {p x} ⊆ F)
    {c : B} (hne : (p ⁻¹' {c} ∩ F).Nonempty) (hconn : IsPreconnected (p ⁻¹' {c})) :
    p ⁻¹' {c} ⊆ F := by
  let s : Set X := p ⁻¹' {c}
  let A : Set s := Subtype.val ⁻¹' F
  have hAcl : IsClosed A := hF.preimage continuous_subtype_val
  have hAop : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨O, hO, hxO, hOF⟩ := hloc x.1 hx
    refine ⟨Subtype.val ⁻¹' O, ?_, hO.preimage continuous_subtype_val, hxO⟩
    intro y hy
    have hyp : p y = p x := by
      rw [y.2, x.2]
    exact hOF ⟨hy, hyp⟩
  have hne' : A.Nonempty := by
    obtain ⟨x, hxs, hxF⟩ := hne
    exact ⟨⟨x, hxs⟩, hxF⟩
  have hpre : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hconn
  rcases @isClopen_iff s _ hpre A |>.mp ⟨hAcl, hAop⟩ with h | h
  · rw [h] at hne'
    obtain ⟨x, hx⟩ := hne'
    simp only [mem_empty_iff_false] at hx
  · intro x hx
    have hxA : (⟨x, hx⟩ : s) ∈ A := by
      rw [h]
      exact mem_univ _
    exact hxA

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
    rcases isPreconnected_subset_interior_or_subset_compl_closure
      (hconn x) hdisj with h | h
    · exact interior_subset (h hy)
    · exact absurd (subset_closure hx) (h (mem_preimage.mpr rfl))

theorem saturated_closed_image_of_frontier {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {f : X → B} (hf : IsProperMap f) {S : Set X} (hS : IsClosed S)
    (hconn : ∀ x : X, IsPreconnected (f ⁻¹' {f x}))
    (hfront : ∀ x ∈ frontier S, f ⁻¹' {f x} ⊆ S) :
    f ⁻¹' (f '' S) = S ∧ IsClosed (f '' S) := by
  obtain ⟨hcl, hpre⟩ := isClosed_image_and_preimage_image_eq f hf S hS
    fun x y hxy hx => preimage_singleton_subset_of_frontier f hconn hfront x hx
      (mem_preimage.mpr hxy.symm)
  exact ⟨hpre, hcl⟩

end DifferentialGeometry.Topology
