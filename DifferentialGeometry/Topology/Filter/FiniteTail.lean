module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

theorem exists_forall_two_tail_of_finite {J Y : Type*} [Finite J] {S : J → Set Y}
    (Q : J → ℕ → ℕ → Y → Prop)
    (hlocal : ∀ j, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ y ∈ S j, Q j a b y) :
    ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ j, ∀ y ∈ S j, Q j a b y := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  choose Nj hNj using hlocal
  refine ⟨Finset.univ.sup Nj, ?_⟩
  intro a ha b hb j y hy
  have hj : Nj j ≤ Finset.univ.sup Nj :=
    Finset.le_sup (f := Nj) (Finset.mem_univ j)
  exact hNj j a (hj.trans ha) b (hj.trans hb) y hy

end DifferentialGeometry
