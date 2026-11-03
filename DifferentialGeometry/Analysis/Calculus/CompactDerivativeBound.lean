module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_iteratedFDeriv_bound_on_compact
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j < k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  classical
  have hcont : ∀ j : ℕ, ContinuousOn (fun x => iteratedFDeriv ℝ j f x) K := by
    intro j x hx
    exact ((hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (k := j) (by exact_mod_cast le_top)).continuousWithinAt
  have hterm : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ Cj := by
    intro j
    rcases Set.eq_empty_or_nonempty K with hK0 | hKne
    · exact ⟨0, le_rfl, by simp [hK0]⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn (hcont j))
      exact ⟨‖iteratedFDeriv ℝ j f x₀‖, norm_nonneg _, fun x hx => hx₀ hx⟩
  choose Cj hCj0 hCjb using hterm
  refine ⟨∑ j ∈ Finset.range k, Cj j, Finset.sum_nonneg fun j _ => hCj0 j, ?_⟩
  intro j hj x hx
  exact (hCjb j x hx).trans
    (Finset.single_le_sum (f := fun i => Cj i) (fun i _ => hCj0 i) (Finset.mem_range.mpr hj))

theorem exists_iteratedFDeriv_bound_of_hasCompactSupport
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  classical
  obtain ⟨C, hC0, hCb⟩ :=
    exists_iteratedFDeriv_bound_on_compact isOpen_univ hfc.isCompact (subset_univ _)
      hf.contDiffOn (k + 1)
  refine ⟨C, hC0, fun j hj x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hCb j (Nat.lt_succ_of_le hj) x hx
  · have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    have hzero : iteratedFDeriv ℝ j f x = 0 := by
      have heq : f =ᶠ[𝓝 x] (fun _ : E => (0 : F)) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds hx) ?_
        intro y hy
        have hy' : y ∉ Function.support f := fun h => hy (subset_tsupport f h)
        simpa [Function.mem_support] using hy'
      have hx' := (heq.iteratedFDeriv ℝ j).eq_of_nhds
      simpa using hx'
    rw [hzero, norm_zero]
    exact hC0

end Calculus
end Analysis
end DifferentialGeometry
