module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology

universe u v w

def twoSidedGluingSetoid {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    {L : Set A} {R : Set B} (a : L ≃ₜ R) : Setoid (A ⊕ B) where
  r x y := x = y ∨ ∃ z : L,
    (x = Sum.inl (z : A) ∧ y = Sum.inr (a z : B)) ∨
      (x = Sum.inr (a z : B) ∧ y = Sum.inl (z : A))
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact Or.inl rfl
    · rintro x y (rfl | ⟨z, hz | hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨z, Or.inr ⟨hz.2, hz.1⟩⟩
      · exact Or.inr ⟨z, Or.inl ⟨hz.2, hz.1⟩⟩
    · rintro x y z (rfl | ⟨w, hw | hw⟩) hyz
      · exact hyz
      · rcases hw with ⟨hx, hy⟩
        rcases hyz with rfl | ⟨w', hw' | hw'⟩
        · exact Or.inr ⟨w, Or.inl ⟨hx, hy⟩⟩
        · rcases hw' with ⟨hy', -⟩
          exact absurd (hy.symm.trans hy') (Sum.inr_ne_inl)
        · rcases hw' with ⟨hy', hz'⟩
          have haw : (a w : B) = (a w' : B) := by simpa using (hy.symm.trans hy')
          have hww : w = w' := a.injective (Subtype.ext haw)
          exact Or.inl (hx.trans (by rw [hww, hz']))
      · rcases hw with ⟨hx, hy⟩
        rcases hyz with rfl | ⟨w', hw' | hw'⟩
        · exact Or.inr ⟨w, Or.inr ⟨hx, hy⟩⟩
        · rcases hw' with ⟨hy', hz'⟩
          have hww : w = w' := Subtype.ext (by simpa using (hy.symm.trans hy'))
          exact Or.inl (hx.trans (by rw [hz', hww]))
        · rcases hw' with ⟨hy', -⟩
          exact absurd (hy.symm.trans hy') (Sum.inl_ne_inr)

theorem quotient_homeomorph_of_cover_by_two_embeddings
    {A : Type u} {B : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace A] [CompactSpace B] [T2Space X]
    {L : Set A} {R : Set B} (a : L ≃ₜ R) {f : A → X} {g : B → X}
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g)
    (hcover : range f ∪ range g = univ)
    (hinter : range f ∩ range g = f '' L)
    (hagree : ∀ z : L, f z = g (a z)) :
    ∃ e : Quotient (twoSidedGluingSetoid a) ≃ₜ X,
      ∀ x : A ⊕ B, e (Quotient.mk'' x) = Sum.elim f g x := by
  let F : A ⊕ B → X := Sum.elim f g
  have hF : ∀ x y : A ⊕ B, twoSidedGluingSetoid a x y → F x = F y := by
    rintro x y (rfl | ⟨z, hz | hz⟩)
    · rfl
    · rcases hz with ⟨rfl, rfl⟩
      exact hagree z
    · rcases hz with ⟨rfl, rfl⟩
      exact (hagree z).symm
  let Φ : Quotient (twoSidedGluingSetoid a) → X := Quotient.lift F hF
  have hcont : Continuous Φ :=
    (hf.continuous.sumElim hg.continuous).quotient_lift hF
  have hinj : Injective Φ := by
    intro p q hpq
    induction p using Quotient.inductionOn with
    | h x =>
      induction q using Quotient.inductionOn with
      | h y =>
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            change f x = f y at hpq
            exact congrArg Quotient.mk'' (congrArg Sum.inl (hf.injective hpq))
          | inr y =>
            change f x = g y at hpq
            have hmem : f x ∈ range f ∩ range g :=
              ⟨mem_range_self x, hpq ▸ mem_range_self y⟩
            rw [hinter] at hmem
            obtain ⟨z, hzL, hfz⟩ := hmem
            have hxz : x = z := (hf.injective hfz).symm
            have hgy : g y = g (a ⟨z, hzL⟩) := by rw [← hpq, hxz, hagree ⟨z, hzL⟩]
            have hyz : y = a ⟨z, hzL⟩ := hg.injective hgy
            subst x
            subst y
            exact Quotient.sound (Or.inr ⟨⟨z, hzL⟩, Or.inl ⟨rfl, rfl⟩⟩)
        | inr x =>
          cases y with
          | inl y =>
            change g x = f y at hpq
            have hmem : f y ∈ range f ∩ range g :=
              ⟨mem_range_self y, hpq.symm ▸ mem_range_self x⟩
            rw [hinter] at hmem
            obtain ⟨z, hzL, hfz⟩ := hmem
            have hyz : y = z := (hf.injective hfz).symm
            have hgx : g x = g (a ⟨z, hzL⟩) := by rw [hpq, hyz, hagree ⟨z, hzL⟩]
            have hxz : x = a ⟨z, hzL⟩ := hg.injective hgx
            subst y
            subst x
            exact (Quotient.sound (Or.inr ⟨⟨z, hzL⟩, Or.inl ⟨rfl, rfl⟩⟩)).symm
          | inr y =>
            change g x = g y at hpq
            exact congrArg Quotient.mk'' (congrArg Sum.inr (hg.injective hpq))
  have hsurj : Surjective Φ := by
    intro y
    have hy : y ∈ range f ∪ range g := hcover ▸ mem_univ y
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Quotient.mk'' (Sum.inl x), rfl⟩
    · exact ⟨Quotient.mk'' (Sum.inr x), rfl⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩) hcont, ?_⟩
  intro x
  rfl

end DifferentialGeometry.Topology
