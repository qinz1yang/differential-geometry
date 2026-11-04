module

public import Mathlib.Analysis.Calculus.FDeriv.Norm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry

theorem contDiffOn_radial_of_eventually_const {f : ℝ → ℝ} {ε R : ℝ}
    (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioo 0 R))
    (hconst : ∀ r ∈ Set.Ioo 0 ε, f r = f 0) :
    ContDiffOn ℝ ∞ (fun z : ℂ => f ‖z‖) {z : ℂ | ‖z‖ < R} := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    rw [contDiffWithinAt_iff_contDiffAt]
    · have he : (fun w : ℂ => f ‖w‖) =ᶠ[𝓝 (0 : ℂ)] fun _ => f 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const
          (show ‖(0 : ℂ)‖ < ε by simpa using hε)] with w hw
        by_cases hw0 : w = 0
        · simp [hw0]
        · exact hconst ‖w‖ ⟨norm_pos_iff.mpr hw0, hw⟩
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz0
    have hfz : ContDiffAt ℝ ∞ f ‖z‖ :=
      hf.contDiffAt (Ioo_mem_nhds (norm_pos_iff.mpr hz0) hz)
    exact (hfz.comp z hn).contDiffWithinAt

theorem contDiff_radial_of_eventually_const {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (hconst : ∀ r ∈ Set.Ioo 0 ε, f r = f 0) :
    ContDiff ℝ ∞ (fun z : ℂ => f ‖z‖) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : (fun w : ℂ => f ‖w‖) =ᶠ[𝓝 (0 : ℂ)] fun _ => f 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖(0 : ℂ)‖ < ε by simpa using hε)] with w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact hconst ‖w‖ ⟨norm_pos_iff.mpr hw0, hw⟩
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hfz : ContDiffAt ℝ ∞ f ‖z‖ :=
      hf.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hz))
    exact hfz.comp z hn

end DifferentialGeometry
