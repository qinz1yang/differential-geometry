module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Analysis.Real

theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ x, 0 < f x) :
    ∃ m > 0, ∀ x, m ≤ f x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
  · obtain ⟨x₀, hx₀⟩ := Finite.exists_min f
    exact ⟨f x₀, hf x₀, hx₀⟩

theorem exists_pos_le_one_and_le_of_finite {n : ℕ} (δ₀ : ℝ) (δ : Fin n → ℝ)
    (hδ₀ : 0 < δ₀) (hδ : ∀ m, 0 < δ m) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ δ₀ ∧ ∀ m, ε ≤ δ m := by
  let d : Option (Fin n) → ℝ := fun i => i.elim δ₀ δ
  have hd (i : Option (Fin n)) : 0 < d i := by
    cases i with
    | none => exact hδ₀
    | some m => exact hδ m
  have hne : (Finset.univ : Finset (Option (Fin n))).Nonempty := ⟨none, Finset.mem_univ none⟩
  let ε := min (Finset.univ.inf' hne d) 1
  have hε : 0 < ε := lt_min ((Finset.lt_inf'_iff hne).mpr fun i hi => by
    simp only [Finset.mem_univ] at hi
    cases hi
    exact hd i) one_pos
  have hi (i : Option (Fin n)) : ε ≤ d i :=
    (min_le_left _ _).trans (Finset.inf'_le d (Finset.mem_univ i))
  exact ⟨ε, hε, min_le_right _ _, hi none, fun m => hi (some m)⟩

end DifferentialGeometry.Analysis.Real
