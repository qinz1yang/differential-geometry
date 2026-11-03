module

public import DifferentialGeometry.Analysis.ODE.AreaUpperBarrier

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem hasLocalSmoothUpperBarrier_of_smooth_majorant
    {A F : ℝ → ℝ} {S U : Set ℝ} {t₀ d b : ℝ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (heq : F t₀ = A t₀) (hle : ∀ s ∈ U ∩ S, A s ≤ F s)
    (hd : HasDerivAt F d t₀) (hdb : d < b) :
    hasLocalSmoothUpperBarrier A S t₀ b :=
  ⟨U, F, hU, ht₀, hF, heq, hle, by rw [hd.deriv]; exact hdb⟩

theorem hasDerivAt_of_contDiffOn_infty
    {F : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) : HasDerivAt F (deriv F t₀) t₀ :=
  ((hF.contDiffAt (hU.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt

theorem hasLocalSmoothUpperBarrier_of_smooth_majorant_deriv
    {A F : ℝ → ℝ} {S U : Set ℝ} {t₀ b : ℝ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (heq : F t₀ = A t₀) (hle : ∀ s ∈ U ∩ S, A s ≤ F s)
    (hdb : deriv F t₀ < b) :
    hasLocalSmoothUpperBarrier A S t₀ b :=
  ⟨U, F, hU, ht₀, hF, heq, hle, hdb⟩

theorem deriv_eq_of_hasDerivAt {F : ℝ → ℝ} {d t₀ : ℝ} (hd : HasDerivAt F d t₀) :
    deriv F t₀ = d := hd.deriv

theorem hasLocalSmoothUpperBarrier_mono {A : ℝ → ℝ} {S : Set ℝ} {t₀ b b' : ℝ}
    (h : hasLocalSmoothUpperBarrier A S t₀ b) (hb : b ≤ b') :
    hasLocalSmoothUpperBarrier A S t₀ b' := by
  obtain ⟨U, F, hU, ht₀, hF, heq, hle, hd⟩ := h
  exact ⟨U, F, hU, ht₀, hF, heq, hle, lt_of_lt_of_le hd hb⟩

theorem not_nonnegative_of_smooth_majorants_pi_shift
    (A : ℝ → ℝ) (T c : ℝ) (hT : 0 < T + c)
    (hcontinuous : ContinuousOn A (Ici T))
    (hnonnegative : ∀ t ∈ Ici T, 0 ≤ A t)
    (hmaj : ∀ t ∈ Ici T, ∃ (U : Set ℝ) (F : ℝ → ℝ) (d : ℝ),
      IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ F t = A t ∧
        (∀ s ∈ U ∩ Ici T, A s ≤ F s) ∧ HasDerivAt F d t ∧
        d < 3 * A t / (4 * (t + c)) - Real.pi) : False := by
  refine not_nonnegative_area_upper_barriers_pi_shift A T c hT hcontinuous hnonnegative ?_
  intro t ht
  obtain ⟨U, F, d, hU, htU, hF, heq, hle, hd, hdb⟩ := hmaj t ht
  exact hasLocalSmoothUpperBarrier_of_smooth_majorant hU htU hF heq hle hd hdb

end DifferentialGeometry.Analysis
