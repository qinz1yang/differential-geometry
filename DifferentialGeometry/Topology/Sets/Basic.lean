module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Topology.Closure

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

variable {W H Y Z : Type*}

theorem mem_of_factor (E : W → H) (π : H → Y) (J : H → Z)
    (hJ : ∀ v w, π v = π w → J v = J w) (S : Set Z) {p q : W} (hp : J (E p) ∈ S)
    (hpq : π (E q) = π (E p)) : J (E q) ∈ S := by
  rw [hJ _ _ hpq]
  exact hp

theorem preimage_image_eq_of_factor (E : W → H) (π : H → Y) (J : H → Z)
    (hJ : ∀ v w, π v = π w → J v = J w) (S : Set Z) :
    (π ∘ E) ⁻¹' ((π ∘ E) '' {x | J (E x) ∈ S}) = {x | J (E x) ∈ S} := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro q ⟨p, hp, hpq⟩
  exact mem_of_factor E π J hJ S hp hpq.symm

theorem pointwise_sign_of_fibre {W' H' : Type*} {X : Set W'} {f : W' → H'} {R P : Set W'}
    (hRP : Disjoint R P) {h : ℝ} {y : H'} {p : W'} (hp : p ∈ X ∩ f ⁻¹' {y})
    (h1 : h < 0 ↔ X ∩ f ⁻¹' {y} ⊆ R) (h2 : h = 0 ↔ X ∩ f ⁻¹' {y} ⊆ P)
    (h3 : 0 < h ↔ X ∩ f ⁻¹' {y} ⊆ (R ∪ P)ᶜ) :
    (h < 0 ↔ p ∈ R) ∧ (h = 0 ↔ p ∈ P) ∧ (0 < h ↔ p ∉ R ∪ P) := by
  rcases lt_trichotomy h 0 with hlt | heq | hgt
  · have hpR : p ∈ R := h1.mp hlt hp
    refine ⟨⟨fun _ => hpR, fun _ => hlt⟩, ⟨fun h0 => absurd h0 hlt.ne, fun hpP => ?_⟩,
      ⟨fun hg => absurd hg hlt.not_gt, fun hn => absurd (Or.inl hpR) hn⟩⟩
    exact absurd hpP (Set.disjoint_left.mp hRP hpR)
  · have hpP : p ∈ P := h2.mp heq hp
    exact ⟨⟨fun hl => absurd heq hl.ne, fun hpR => absurd hpR (Set.disjoint_right.mp hRP hpP)⟩,
      ⟨fun _ => hpP, fun _ => heq⟩,
      ⟨fun hg => absurd heq hg.ne', fun hn => absurd (Or.inr hpP) hn⟩⟩
  · have hpn : p ∉ R ∪ P := h3.mp hgt hp
    exact ⟨⟨fun hl => absurd hl hgt.not_gt, fun hpR => absurd (Or.inl hpR) hpn⟩,
      ⟨fun h0 => absurd h0 hgt.ne', fun hpP => absurd (Or.inr hpP) hpn⟩,
      ⟨fun _ => hpn, fun _ => hgt⟩⟩

theorem compl_interior_subset_closure_interior {X : Type*} [TopologicalSpace X] {P : Set X}
    (hP : IsClosed P) : (interior P)ᶜ ⊆ closure (interior (interior P)ᶜ) := by
  intro p hp
  rw [_root_.mem_closure_iff]
  intro N hN hpN
  by_contra hne
  have hN0 : N ∩ interior (interior P)ᶜ = ∅ := not_nonempty_iff_eq_empty.mp hne
  have hNP : N ⊆ P := by
    intro q hq
    by_contra hqP
    have hq' : q ∈ interior (interior P)ᶜ :=
      mem_interior.mpr ⟨Pᶜ, fun y hy hyi => hy (interior_subset hyi), hP.isOpen_compl, hqP⟩
    exact (eq_empty_iff_forall_notMem.mp hN0) q ⟨hq, hq'⟩
  exact hp (mem_interior.mpr ⟨N, hNP, hN, hpN⟩)

universe u

theorem mem_right_of_not_mem_left {X : Type u} {U V : Set X} (hc : U ∪ V = Set.univ) {x : X}
    (h : x ∉ U) : x ∈ V := by
  have hx : x ∈ U ∪ V := by
    rw [hc]
    trivial
  exact hx.resolve_left h

end DifferentialGeometry.Topology
