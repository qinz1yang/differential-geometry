module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_monotone_ge_finset
    {ι : Type*} [Finite ι] (Θ : ι → ℕ → ℝ) :
    ∃ T₀ : ℕ → ℝ, Monotone T₀ ∧ ∀ i n, Θ i n ≤ T₀ n := by
  let hF : Fintype ι := Fintype.ofFinite ι
  by_cases hι : Nonempty ι
  · have hne : (@Finset.univ ι hF).Nonempty :=
      ⟨Classical.arbitrary ι, @Finset.mem_univ ι hF _⟩
    let T₀ : ℕ → ℝ := fun n =>
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k =>
        (@Finset.univ ι hF).sup' hne fun i => Θ i k
    refine ⟨T₀, ?_, ?_⟩
    · intro m n hmn
      dsimp [T₀]
      refine Finset.sup'_le _ _ fun k hk => ?_
      refine Finset.le_sup' (fun k => (@Finset.univ ι hF).sup' hne fun i => Θ i k) ?_
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn))
    · intro i n
      dsimp [T₀]
      have h1 : Θ i n ≤ (@Finset.univ ι hF).sup' hne (fun i => Θ i n) :=
        Finset.le_sup' (fun i => Θ i n) (@Finset.mem_univ ι hF i)
      have h2 : (@Finset.univ ι hF).sup' hne (fun i => Θ i n) ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
            (fun k => (@Finset.univ ι hF).sup' hne (fun i => Θ i k)) :=
        Finset.le_sup' (fun k => (@Finset.univ ι hF).sup' hne (fun i => Θ i k))
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact h1.trans h2
  · refine ⟨fun _ => 0, monotone_const, ?_⟩
    intro i
    exact (hι ⟨i⟩).elim

end DifferentialGeometry.Analysis
