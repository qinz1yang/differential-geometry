module

public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w

def involutionSetoid {S : Type u} (e : S → S) (he : Function.Involutive e)
    (_hne : ∀ s, e s ≠ s) : Setoid S where
  r s t := s = t ∨ e s = t
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro s t h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← h, he])
    trans := by
      intro s t u h k
      rcases h with h | h
      · simpa [h] using k
      · rcases k with k | k
        · exact Or.inr (h.trans k)
        · exact Or.inl (by rw [← k, ← h, he]) }

noncomputable def involutionQuotientRange {S : Type u} {T : Type v} {A : Type w}
    (e : S → S) (he : Function.Involutive e) (hne : ∀ s, e s ≠ s)
    (a : S → T → A) (φ : S → T ≃ T)
    (h : ∀ s t, a (e s) (φ s t) = a s t) :
    Quotient (involutionSetoid e he hne) → Set A :=
  Quotient.lift (fun s => Set.range (a s)) (by
    intro s t hst
    rcases hst with hst | hst
    · exact congrArg (fun s => Set.range (a s)) hst
    · rw [← hst]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨φ s x, h s x⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(φ s).symm x, by simpa using (h s ((φ s).symm x)).symm⟩)

@[simp]
theorem involutionQuotientRange_mk {S : Type u} {T : Type v} {A : Type w}
    (e : S → S) (he : Function.Involutive e) (hne : ∀ s, e s ≠ s)
    (a : S → T → A) (φ : S → T ≃ T)
    (h : ∀ s t, a (e s) (φ s t) = a s t) (s : S) :
    involutionQuotientRange e he hne a φ h (Quotient.mk _ s) = Set.range (a s) :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold
