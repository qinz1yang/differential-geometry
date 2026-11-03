module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_forall_norm_le_of_isCompact
    {ι X F : Type*} [Finite ι] [TopologicalSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {f : ι → X → F}
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, ‖f i x‖ ≤ C := by
  classical
  have hb : ∀ i : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f i x‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf i)
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  by_cases hι : Nonempty ι
  · choose C hC_nn hC using hb
    obtain ⟨i₀, -, hi₀⟩ := Set.exists_max_image (Set.univ : Set ι) C
      (Set.finite_univ) (by obtain ⟨i⟩ := hι; exact ⟨i, Set.mem_univ i⟩)
    exact ⟨C i₀, hC_nn i₀, fun x hx i => (hC i x hx).trans (hi₀ i (Set.mem_univ i))⟩
  · exact ⟨0, le_rfl, fun _ _ i => (hι ⟨i⟩).elim⟩

namespace Calculus

theorem exists_nonneg_abs_bound_of_finite_continuousOn {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → X → ℝ}
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, |f i x| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_forall_norm_le_of_isCompact (K := K) hK (f := f) hf
  exact ⟨C, hC_nn, fun x hx i => by simpa only [Real.norm_eq_abs] using hC x hx i⟩

end Calculus

end DifferentialGeometry.Analysis
