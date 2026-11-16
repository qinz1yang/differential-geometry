module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

namespace DifferentialGeometry.Analysis.Order

theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ δ, 0 < δ ∧ ∀ i, δ ≤ d i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
    exact ⟨d i₀, hd i₀, hi₀⟩

end DifferentialGeometry.Analysis.Order
