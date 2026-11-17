module

public import Mathlib.GroupTheory.CoprodI

@[expose] public section

set_option autoImplicit false

namespace Monoid.CoprodI.NeWord

theorem prod_ne_one {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] {i j : ι}
    (w : NeWord M i j) : w.prod ≠ 1 := by
  classical
  intro h
  have hw : w.toWord = Monoid.CoprodI.Word.empty := by
    rw [← Monoid.CoprodI.Word.equiv.apply_symm_apply w.toWord]
    change Monoid.CoprodI.Word.equiv w.prod = _
    rw [h]
    change (1 : Monoid.CoprodI M) • (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word M) = _
    exact one_smul _ _
  exact w.toList_ne_nil (congrArg Monoid.CoprodI.Word.toList hw)

end Monoid.CoprodI.NeWord
