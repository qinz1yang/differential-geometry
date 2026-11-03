module

public import Mathlib.Algebra.Order.Monoid.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem nsmul_le_of_forall_succ_add_le {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {N : ℕ} {f : Fin (N + 1) → α} {δ : α}
    (h0 : ∀ i, 0 ≤ f i)
    (hstep : ∀ i : Fin N, f i.succ + δ ≤ f i.castSucc) : N • δ ≤ f 0 := by
  have key : ∀ n : ℕ, ∀ g : Fin (n + 1) → α, (∀ i, 0 ≤ g i) →
      (∀ i : Fin n, g i.succ + δ ≤ g i.castSucc) → n • δ + g (Fin.last n) ≤ g 0 := by
    intro n
    induction n with
    | zero =>
        intro g _ _
        simp
    | succ n ih =>
        intro g hg hgs
        have hih := ih (fun j => g j.castSucc) (fun i => hg i.castSucc)
          (fun i => hgs i.castSucc)
        have hlast := hgs (Fin.last n)
        have h1 : n • δ + (g (Fin.last n).succ + δ) ≤
            n • δ + g (Fin.last n).castSucc :=
          add_le_add_right hlast (n • δ)
        calc
          (n + 1) • δ + g (Fin.last (n + 1))
              = (n • δ + g (Fin.last n).succ) + δ := by
                rw [succ_nsmul]
                ac_rfl
          _ = n • δ + (g (Fin.last n).succ + δ) := by ac_rfl
          _ ≤ n • δ + g (Fin.last n).castSucc := h1
          _ ≤ g 0 := hih
  have hkey := key N f h0 hstep
  calc
    N • δ ≤ N • δ + f (Fin.last N) := by
      simpa using add_le_add_right (h0 (Fin.last N)) (N • δ)
    _ ≤ f 0 := hkey

end DifferentialGeometry
