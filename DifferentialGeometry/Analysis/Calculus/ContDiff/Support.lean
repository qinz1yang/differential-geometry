module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

open Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : E → F} {s t : Set E}

theorem ContDiffOn.contDiffOn_of_tsupport_subset (hf : ContDiffOn 𝕜 n f (s ∩ t))
    (hs : IsOpen s) (hfs : tsupport f ∩ t ⊆ s) : ContDiffOn 𝕜 n f t := by
  intro x hx
  by_cases hfx : x ∈ tsupport f
  · have hxs : x ∈ s := hfs ⟨hfx, hx⟩
    apply (contDiffWithinAt_inter (hs.mem_nhds hxs)).mp
    exact (hf x ⟨hxs, hx⟩).mono (by rw [inter_comm])
  · exact contDiffAt_const.contDiffWithinAt.congr_of_eventuallyEq
      (Filter.EventuallyEq.filter_mono (notMem_tsupport_iff_eventuallyEq.mp hfx)
        nhdsWithin_le_nhds) (image_eq_zero_of_notMem_tsupport hfx)

theorem ContDiffOn.contDiff_of_tsupport_subset (hf : ContDiffOn 𝕜 n f s)
    (hs : IsOpen s) (hfs : tsupport f ⊆ s) : ContDiff 𝕜 n f := by
  rw [← contDiffOn_univ]
  apply ContDiffOn.contDiffOn_of_tsupport_subset (s := s)
  · simpa only [inter_univ] using hf
  · exact hs
  · simpa only [inter_univ] using hfs

theorem ContDiffOn.indicator_of_tsupport_subset (hf : ContDiffOn 𝕜 n f (s ∩ t))
    (hs : IsOpen s) (hfs : tsupport f ∩ t ⊆ s) :
    ContDiffOn 𝕜 n ((s ∩ t).indicator f) t := by
  classical
  have hsub : tsupport ((s ∩ t).indicator f) ⊆ tsupport f := by
    apply closure_mono
    rw [support_indicator]
    exact inter_subset_right
  apply ContDiffOn.contDiffOn_of_tsupport_subset
    (hf.congr fun x hx => indicator_of_mem hx f) hs
  intro x hx
  exact hfs ⟨hsub hx.1, hx.2⟩

namespace DifferentialGeometry.Analysis

theorem exists_fderiv_fderiv_bound_of_contDiff_two_of_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x,
      ‖fderiv ℝ f x‖ ≤ A ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by norm_num)
  have hs1 : HasCompactSupport (fderiv ℝ f) := hs.fderiv ℝ
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hs1.fderiv ℝ
  obtain ⟨A, hA⟩ := hD.continuous.bounded_above_of_compact_support hs1
  obtain ⟨B, hB⟩ := hDD.continuous.bounded_above_of_compact_support hs2
  exact ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _, fun x =>
    ⟨(hA x).trans (le_max_left _ _), (hB x).trans (le_max_left _ _)⟩⟩

theorem time_spatial_derivatives_eq_zero_of_notMem_tsupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ × E → ℝ) {z : ℝ × E} (hz : z ∉ tsupport ψ) :
    deriv (fun t => ψ (t, z.2)) z.1 = 0 ∧
      fderiv ℝ (fun y => ψ (z.1, y)) z.2 = 0 := by
  have ht : z.1 ∉ tsupport (fun t => ψ (t, z.2)) := by
    intro ht
    exact hz (tsupport_comp_subset_preimage ψ
      (continuous_id.prodMk continuous_const) ht)
  have hx : z.2 ∉ tsupport (fun y => ψ (z.1, y)) := by
    intro hx
    exact hz (tsupport_comp_subset_preimage ψ
      (continuous_const.prodMk continuous_id) hx)
  exact ⟨deriv_of_notMem_tsupport ht, fderiv_of_notMem_tsupport ℝ hx⟩

end DifferentialGeometry.Analysis
