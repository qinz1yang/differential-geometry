module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff

namespace DifferentialGeometry

def smoothTransitionProfile (s : ℝ) : ℝ :=
  s * Real.smoothTransition (s - 1)

theorem smoothTransitionProfile_contDiff :
    ContDiff ℝ ∞ smoothTransitionProfile :=
  contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem smoothTransitionProfile_eq_zero {s : ℝ} (hs : s ≤ 1) :
    smoothTransitionProfile s = 0 := by
  rw [smoothTransitionProfile,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs), mul_zero]

theorem smoothTransitionProfile_eq_self {s : ℝ} (hs : 2 ≤ s) :
    smoothTransitionProfile s = s := by
  rw [smoothTransitionProfile,
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem smoothTransitionProfile_nonneg (s : ℝ) :
    0 ≤ smoothTransitionProfile s := by
  by_cases hs : s ≤ 1
  · rw [smoothTransitionProfile_eq_zero hs]
  · rw [smoothTransitionProfile]
    exact mul_nonneg (by linarith : 0 ≤ s) (Real.smoothTransition.nonneg _)

theorem smoothTransitionProfile_le_self {s : ℝ} (hs : 0 ≤ s) :
    smoothTransitionProfile s ≤ s := by
  by_cases h1 : s ≤ 1
  · rw [smoothTransitionProfile_eq_zero h1]
    exact hs
  · rw [smoothTransitionProfile]
    calc
      s * Real.smoothTransition (s - 1) ≤ s * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hs
      _ = s := mul_one s

theorem smoothTransitionProfile_monotone :
    Monotone smoothTransitionProfile := by
  intro a b hab
  by_cases hb : b ≤ 1
  · rw [smoothTransitionProfile_eq_zero hb,
      smoothTransitionProfile_eq_zero (hab.trans hb)]
  · by_cases ha : a ≤ 1
    · rw [smoothTransitionProfile_eq_zero ha]
      exact smoothTransitionProfile_nonneg b
    · rw [smoothTransitionProfile]
      calc
        a * Real.smoothTransition (a - 1) ≤
            b * Real.smoothTransition (a - 1) :=
          mul_le_mul_of_nonneg_right hab (Real.smoothTransition.nonneg _)
        _ ≤ b * Real.smoothTransition (b - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.smoothTransition.monotone (sub_le_sub_right hab 1))
            (by linarith : 0 ≤ b)

theorem smoothTransitionProfile_deriv_eq_zero {s : ℝ} (hs : s < 1) :
    deriv smoothTransitionProfile s = 0 := by
  have hloc : smoothTransitionProfile =ᶠ[nhds s] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact smoothTransitionProfile_eq_zero hy.le
  rw [hloc.deriv_eq, deriv_const]

theorem smoothTransitionProfile_deriv_eq_one {s : ℝ} (hs : 2 < s) :
    deriv smoothTransitionProfile s = 1 := by
  have hloc : smoothTransitionProfile =ᶠ[nhds s] id := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact smoothTransitionProfile_eq_self hy.le
  rw [hloc.deriv_eq, deriv_id]

theorem smoothTransitionProfile_second_deriv_eq_zero_of_lt_one
    {s : ℝ} (hs : s < 1) :
    deriv (deriv smoothTransitionProfile) s = 0 := by
  have hloc : deriv smoothTransitionProfile =ᶠ[nhds s] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact smoothTransitionProfile_deriv_eq_zero hy
  rw [hloc.deriv_eq, deriv_const]

theorem smoothTransitionProfile_second_deriv_eq_zero_of_two_lt
    {s : ℝ} (hs : 2 < s) :
    deriv (deriv smoothTransitionProfile) s = 0 := by
  have hloc : deriv smoothTransitionProfile =ᶠ[nhds s] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact smoothTransitionProfile_deriv_eq_one hy
  rw [hloc.deriv_eq, deriv_const]

theorem exists_smoothTransitionProfile_deriv_bounds :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ s : ℝ, |deriv smoothTransitionProfile s| ≤ C) ∧
      (∀ s : ℝ, |deriv (deriv smoothTransitionProfile) s| ≤ C) := by
  have hderivSmooth : ContDiff ℝ ∞ (deriv smoothTransitionProfile) :=
    (contDiff_infty_iff_deriv.mp smoothTransitionProfile_contDiff).2
  have hderivCont : Continuous (deriv smoothTransitionProfile) :=
    hderivSmooth.continuous
  have hsecondCont : Continuous (deriv (deriv smoothTransitionProfile)) :=
    ((contDiff_infty_iff_deriv.mp hderivSmooth).2).continuous
  obtain ⟨s₁, -, hs₁⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
      (Set.nonempty_Icc.2 (by norm_num)) hderivCont.norm.continuousOn
  obtain ⟨s₂, -, hs₂⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
      (Set.nonempty_Icc.2 (by norm_num)) hsecondCont.norm.continuousOn
  let C := max 1 (max |deriv smoothTransitionProfile s₁|
    |deriv (deriv smoothTransitionProfile) s₂|)
  refine ⟨C, le_max_left _ _, ?_, ?_⟩
  · intro s
    by_cases hslo : s < 1
    · rw [smoothTransitionProfile_deriv_eq_zero hslo, abs_zero]
      exact le_trans (by norm_num) (le_max_left _ _)
    · by_cases hshi : 2 < s
      · rw [smoothTransitionProfile_deriv_eq_one hshi, abs_one]
        exact le_max_left _ _
      · push Not at hslo hshi
        have hmax := Filter.eventually_principal.mp hs₁ s (Set.mem_Icc.2 ⟨hslo, hshi⟩)
        exact hmax.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro s
    by_cases hslo : s < 1
    · rw [smoothTransitionProfile_second_deriv_eq_zero_of_lt_one hslo, abs_zero]
      exact le_trans (by norm_num) (le_max_left _ _)
    · by_cases hshi : 2 < s
      · rw [smoothTransitionProfile_second_deriv_eq_zero_of_two_lt hshi, abs_zero]
        exact le_trans (by norm_num) (le_max_left _ _)
      · push Not at hslo hshi
        have hmax := Filter.eventually_principal.mp hs₂ s (Set.mem_Icc.2 ⟨hslo, hshi⟩)
        exact hmax.trans (le_trans (le_max_right _ _) (le_max_right _ _))

theorem exists_contDiff_monotone_profile_deriv_bounds :
    ∃ φ : ℝ → ℝ, ∃ C : ℝ,
      ContDiff ℝ ∞ φ ∧ Monotone φ ∧
      (∀ s, s ≤ 1 → φ s = 0) ∧
      (∀ s, 2 ≤ s → φ s = s) ∧
      (∀ s, 0 ≤ φ s) ∧
      (∀ s, 0 ≤ s → φ s ≤ s) ∧
      0 ≤ C ∧
      (∀ s, |deriv φ s| ≤ C) ∧
      ∀ s, |deriv (deriv φ) s| ≤ C := by
  obtain ⟨C, hC, hfirst, hsecond⟩ := exists_smoothTransitionProfile_deriv_bounds
  exact ⟨smoothTransitionProfile, C, smoothTransitionProfile_contDiff,
    smoothTransitionProfile_monotone,
    fun _ hs => smoothTransitionProfile_eq_zero hs,
    fun _ hs => smoothTransitionProfile_eq_self hs,
    smoothTransitionProfile_nonneg,
    fun _ hs => smoothTransitionProfile_le_self hs,
    le_trans (by norm_num) hC, hfirst, hsecond⟩

end DifferentialGeometry

end
