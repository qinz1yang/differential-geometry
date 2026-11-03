module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Calculus.Inverse.InverseHessianBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_eventually_norm_second_fderiv_symm_le
    (e : OpenPartialHomeomorph ℂ ℂ) {a : ℂ}
    (ha : a ∈ e.source) (hea : e a = 0)
    (he : ContDiffOn ℝ 1 (e : ℂ → ℂ) e.source)
    (hi : ContDiffOn ℝ 1 (e.symm : ℂ → ℂ) e.target)
    (he2 : ContDiffOn ℝ 2 (e : ℂ → ℂ) (e.source \ {a}))
    (hi2 : ContDiffOn ℝ 2 (e.symm : ℂ → ℂ) (e.target \ {0}))
    (hbound : ∃ C > 0, ∀ᶠ z in 𝓝[≠] a,
      ‖fderiv ℝ (fderiv ℝ (e : ℂ → ℂ)) z‖ ≤ C) :
    ∃ K > 0, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      ‖fderiv ℝ (fderiv ℝ (e.symm : ℂ → ℂ)) w‖ ≤ K := by
  have _he_source : ContDiffOn ℝ 1 (e : ℂ → ℂ) e.source := he
  obtain ⟨C, hC, hCb⟩ := hbound
  have h0 : (0 : ℂ) ∈ e.target := hea ▸ e.map_source ha
  have hi0 : e.symm 0 = a := by rw [← hea]; exact e.left_inv ha
  have hi1 : ContDiffAt ℝ 1 (e.symm : ℂ → ℂ) 0 :=
    hi.contDiffAt (e.open_target.mem_nhds h0)
  have hneq {w : ℂ} (hw : w ∈ e.target) (hw0 : w ≠ 0) : e.symm w ≠ a := by
    intro h
    apply hw0
    exact (e.right_inv hw).symm.trans ((congrArg e h).trans hea)
  have ht : Tendsto (e.symm : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [hi0] using hi1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds h0),
        (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0)] with w hw hw0
      exact hneq hw hw0
  let D := ‖fderiv ℝ (e.symm : ℂ → ℂ) 0‖ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDb : ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ (e.symm : ℂ → ℂ) w‖ ≤ D := by
    have hh : ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ (e.symm : ℂ → ℂ) w‖ < D :=
      (hi1.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds (by
        dsimp only [D]
        linarith))
    exact hh.mono fun _ hw => hw.le
  refine ⟨C * D ^ 3, by positivity, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds h0),
    (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0), ht.eventually hCb,
    hDb.filter_mono nhdsWithin_le_nhds] with w hw hw0 hwC hwD
  have hwe : ContDiffAt ℝ 2 (e : ℂ → ℂ) (e.symm w) :=
    he2.contDiffAt ((e.open_source.sdiff isClosed_singleton).mem_nhds
      ⟨e.map_target hw, hneq hw hw0⟩)
  have hwi : ContDiffAt ℝ 2 (e.symm : ℂ → ℂ) w :=
    hi2.contDiffAt ((e.open_target.sdiff isClosed_singleton).mem_nhds ⟨hw, hw0⟩)
  exact (norm_second_fderiv_inverse_le e hw hwe hwi).trans
    (mul_le_mul hwC (pow_le_pow_left₀ (norm_nonneg _) hwD 3)
      (pow_nonneg (norm_nonneg _) 3) hC.le)

end DifferentialGeometry.Analysis
