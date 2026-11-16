module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Insert

@[expose] public section

namespace Finset

theorem exists_pos_forall_le_of_pos {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 < f i) : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ t, e ≤ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert j t hj ih =>
    obtain ⟨e, he, hle⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min e (f j), lt_min he (hf j (Finset.mem_insert_self j t)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

end Finset
