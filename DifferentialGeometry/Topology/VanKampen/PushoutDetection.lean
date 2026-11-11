module

public import Mathlib.GroupTheory.PushoutI

@[expose] public section

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Monoid (G i)] [Monoid H]
  {φ : ∀ i, H →* G i} {K : Type*} [Monoid K]

theorem injective_of_comp {L : Type*} [Monoid L] (f : ∀ i, G i →* K) (k : H →* K)
    (hf : ∀ i, (f i).comp (φ i) = k) (i : ι) (g : L →* G i)
    (hg : Function.Injective ((f i).comp g)) :
    Function.Injective ((Monoid.PushoutI.of (φ := φ) i).comp g) := by
  intro x y h
  apply hg
  have := congrArg (Monoid.PushoutI.lift f k hf) h
  simpa only [MonoidHom.coe_comp, Function.comp_apply, Monoid.PushoutI.lift_of] using this

end Monoid.PushoutI
