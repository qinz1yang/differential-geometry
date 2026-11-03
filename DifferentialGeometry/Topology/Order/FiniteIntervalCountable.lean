module

public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace Set

theorem Countable.of_finite_inter_Icc {s : Set ℝ}
    (h : ∀ a b : ℝ, (s ∩ Icc a b).Finite) : s.Countable := by
  have hcover : s ⊆ ⋃ n : ℕ, s ∩ Icc (-(n : ℝ)) n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine mem_iUnion.2 ⟨n, hx, ?_⟩
    constructor
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  exact (countable_iUnion fun n : ℕ => (h (-(n : ℝ)) n).countable).mono hcover

end Set
