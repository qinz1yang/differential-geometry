module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.ODE.Comparison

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
    {K : Set X} (hK : IsCompact K) {ι : Type*} [Finite ι] {f : ι → X → ℝ}
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i, |f i x| ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_forall_norm_le_of_isCompact (K := K) hK (f := f) hf
  exact ⟨C, hC_nn, fun x hx i => by simpa only [Real.norm_eq_abs] using hC x hx i⟩

theorem exists_scalar_function_pos_time_zero_le_one_not_le_one :
    ∃ R : ℝ → ℝ, (∀ t ≤ 0, 0 < R t) ∧ R 0 ≤ 1 ∧ ¬ (∀ t ≤ 0, R t ≤ 1) :=
  ⟨fun t => if t = 0 then 1 else 2, fun t _ => by by_cases h : t = 0 <;> simp [h],
    by simp, fun h => by
      have h1 := h (-1) (by norm_num)
      norm_num at h1⟩

theorem scale_comparison_hypotheses_satisfiable :
    (∀ t ≤ (0 : ℝ), 0 < (fun _ : ℝ => (1 : ℝ)) t) ∧
      (∀ t ≤ (0 : ℝ), ∀ s ∈ Set.Icc (t - (2 * (1 / 2 : ℝ) * (fun _ : ℝ => (1 : ℝ)) t)⁻¹) t,
        (fun _ : ℝ => (1 : ℝ)) s ≤ (fun _ : ℝ => (1 : ℝ)) t) ∧
      (fun _ : ℝ => (1 : ℝ)) 0 ≤ 1 ∧
      (∀ t ≤ (0 : ℝ), (fun _ : ℝ => (1 : ℝ)) t ≤ 1) :=
  ⟨fun _ _ => one_pos,
    fun _ _ _ _ => le_refl 1,
    le_refl 1,
    fun t ht => (DifferentialGeometry.Analysis.ODE.le_one_of_time_zero_le_one_of_retrograde_scale_comparison (R := fun _ : ℝ => (1 : ℝ))
      (eta := 1 / 2) (by norm_num) (fun _ _ => one_pos) (fun _ _ _ _ => le_refl 1)
      (le_refl 1)) t ht⟩

theorem compact_nonneg_upper_bound
    {M : Type*} [TopologicalSpace M] [CompactSpace M] (f : M -> Real) (hf : Continuous f) :
    ∃ C : Real, 0 <= C ∧ ∀ x : M, f x <= C := by
  classical
  by_cases hne : Nonempty M
  · have hcompact : IsCompact (Set.univ : Set M) := isCompact_univ
    rcases hcompact.exists_isMaxOn
        (show (Set.univ : Set M).Nonempty from ⟨Classical.choice hne, trivial⟩)
        hf.continuousOn with
      ⟨x0, _hx0, hmax⟩
    refine ⟨max 0 (f x0), le_max_left _ _, ?_⟩
    intro x
    exact le_trans (hmax trivial) (le_max_right _ _)
  · refine ⟨0, le_rfl, ?_⟩
    intro x
    exact False.elim (hne ⟨x⟩)

end Calculus

end DifferentialGeometry.Analysis
