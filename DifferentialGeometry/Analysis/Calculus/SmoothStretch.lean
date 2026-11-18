module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.Manifold.InverseFunction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

def smoothStep (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

def smoothStretch (a s₀ μ t : ℝ) : ℝ :=
  a * t + smoothStep t * (s₀ + (μ - a) * t)

theorem smoothStep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothStep_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t := Real.smoothTransition.nonneg _

theorem monotone_smoothStep : Monotone smoothStep := fun s t hst =>
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem smoothStretch_of_le (a s₀ μ : ℝ) {t : ℝ} (ht : t ≤ 1 / 4) :
    smoothStretch a s₀ μ t = a * t := by
  rw [smoothStretch, smoothStep_of_le ht, zero_mul, add_zero]

theorem smoothStretch_of_ge (a s₀ μ : ℝ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    smoothStretch a s₀ μ t = s₀ + μ * t := by
  rw [smoothStretch, smoothStep_of_ge ht, one_mul]
  ring

theorem smoothStretch_zero (a s₀ μ : ℝ) : smoothStretch a s₀ μ 0 = 0 := by
  rw [smoothStretch_of_le a s₀ μ (by norm_num), mul_zero]

theorem smoothStretch_one (a s₀ μ : ℝ) : smoothStretch a s₀ μ 1 = s₀ + μ := by
  rw [smoothStretch_of_ge a s₀ μ (by norm_num), mul_one]

theorem contDiff_smoothStretch (a s₀ μ : ℝ) : ContDiff ℝ ∞ (smoothStretch a s₀ μ) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_smoothStep.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem continuous_smoothStretch (a s₀ μ : ℝ) : Continuous (smoothStretch a s₀ μ) :=
  (contDiff_smoothStretch a s₀ μ).continuous

theorem hasDerivAt_smoothStretch (a s₀ μ t : ℝ) :
    HasDerivAt (smoothStretch a s₀ μ)
      (a + (deriv smoothStep t * (s₀ + (μ - a) * t) + smoothStep t * (μ - a))) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * t) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt smoothStep (deriv smoothStep t) t :=
    ((contDiff_smoothStep.differentiable (by simp)) t).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => s₀ + (μ - a) * t) (μ - a) t := by
    simpa using ((hasDerivAt_id t).const_mul (μ - a)).const_add s₀
  exact h1.add (h2.mul h3)

theorem isLocalDiffeomorphAt_of_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t d : ℝ}
    (hd : HasDerivAt f d t) (hd0 : d ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f t := by
  let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0)
  have ha : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) f t (A : ℝ →L[ℝ] ℝ) :=
    (hd.hasFDerivAt_equiv hd0).hasMFDerivAt
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_hasMFDerivAt_equiv
    f hf.contMDiff t A ha

theorem isLocalDiffeomorphAt_of_contDiffAt_of_hasDerivAt {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y) {x d : ℝ} (hx : x ∈ U) (hd : HasDerivAt g d x)
    (h0 : d ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g x := by
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h0)
  refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    g (U := U) (fun y hy => (hg y hy).contMDiffAt.contMDiffWithinAt) hU x hx A ?_
  refine hd.hasFDerivAt.hasMFDerivAt.congr_mfderiv ?_
  ext
  simp [A, ContinuousLinearEquiv.unitsEquivAut_apply]

variable {a s₀ μ : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hs₀ : 0 < s₀)
include ha haμ hs₀

theorem deriv_smoothStretch_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < deriv (smoothStretch a s₀ μ) t := by
  rw [(hasDerivAt_smoothStretch a s₀ μ t).deriv]
  have h1 : 0 ≤ deriv smoothStep t := monotone_smoothStep.deriv_nonneg
  have h2 : 0 < s₀ + (μ - a) * t := by nlinarith
  have h3 := smoothStep_nonneg t
  have h4 : 0 ≤ μ - a := by linarith
  have := mul_nonneg h1 h2.le
  have := mul_nonneg h3 h4
  linarith

theorem strictMonoOn_smoothStretch : StrictMonoOn (smoothStretch a s₀ μ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_smoothStretch a s₀ μ).continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  exact deriv_smoothStretch_pos ha haμ hs₀ (le_of_lt ht)

theorem smoothStretch_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothStretch a s₀ μ t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [smoothStretch_zero]
  · rw [← smoothStretch_zero a s₀ μ]
    simpa [smoothStretch_zero] using
      (strictMonoOn_smoothStretch ha haμ hs₀ (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht).le

theorem smoothStretch_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    smoothStretch a s₀ μ t ≤ s₀ + μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [smoothStretch_one]
  · rw [← smoothStretch_one a s₀ μ]
    exact (strictMonoOn_smoothStretch ha haμ hs₀ (mem_Ici.mpr ht0) (mem_Ici.mpr zero_le_one) ht).le

theorem smoothStretch_injOn : InjOn (smoothStretch a s₀ μ) (Ici 0) :=
  (strictMonoOn_smoothStretch ha haμ hs₀).injOn

omit ha haμ hs₀ in
theorem exists_smoothStretch_eq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ s₀ + μ) :
    ∃ t ∈ Icc (0 : ℝ) 1, smoothStretch a s₀ μ t = h := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_smoothStretch a s₀ μ).continuousOn
  rw [smoothStretch_zero, smoothStretch_one] at hivt
  exact hivt ⟨h0, h1⟩

theorem smoothStretch_image_Icc :
    smoothStretch a s₀ μ '' Icc 0 1 = Icc 0 (s₀ + μ) := by
  apply Set.Subset.antisymm
  · rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
    constructor
    · rcases ht0.eq_or_lt with rfl | ht0'
      · rw [smoothStretch_zero]
      · simpa [smoothStretch_zero] using
          (strictMonoOn_smoothStretch ha haμ hs₀ (mem_Ici.mpr le_rfl)
            (mem_Ici.mpr ht0) ht0').le
    · rcases ht1.eq_or_lt with rfl | ht1'
      · rw [smoothStretch_one]
      · simpa [smoothStretch_one] using
          (strictMonoOn_smoothStretch ha haμ hs₀ (mem_Ici.mpr ht0)
            (mem_Ici.mpr zero_le_one) ht1').le
  · intro y hy
    have hivt := intermediate_value_Icc (zero_le_one' ℝ)
      (continuous_smoothStretch a s₀ μ).continuousOn
    rw [smoothStretch_zero, smoothStretch_one] at hivt
    exact hivt hy

theorem isLocalDiffeomorphAt_smoothStretch {t : ℝ} (ht : 0 ≤ t) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (smoothStretch a s₀ μ) t :=
  isLocalDiffeomorphAt_of_hasDerivAt (contDiff_smoothStretch a s₀ μ)
    (hasDerivAt_smoothStretch a s₀ μ t).differentiableAt.hasDerivAt
    (deriv_smoothStretch_pos ha haμ hs₀ ht).ne'

theorem isLocalDiffeomorphAt_signedSmoothStretch {σ : ℝ} (hσ : σ ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun r => σ * smoothStretch a s₀ μ (r - 1)) r := by
  have hd : HasDerivAt (fun r => σ * smoothStretch a s₀ μ (r - 1))
      (σ * deriv (smoothStretch a s₀ μ) (r - 1)) r := by
    have h := ((hasDerivAt_smoothStretch a s₀ μ (r - 1)).differentiableAt.hasDerivAt.comp r
      ((hasDerivAt_id r).sub_const 1))
    simpa using h.const_mul σ
  refine isLocalDiffeomorphAt_of_hasDerivAt
    (contDiff_const.mul ((contDiff_smoothStretch a s₀ μ).comp (contDiff_id.sub contDiff_const))) hd ?_
  exact mul_ne_zero hσ (deriv_smoothStretch_pos ha haμ hs₀ (by linarith)).ne'

omit ha haμ hs₀ in
theorem exists_smooth_strictMonoOn_Icc_eqOn {a s₀ μ : ℝ} (ha : 0 < a) (haμ : a ≤ μ)
    (hs₀ : 0 < s₀) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMonoOn g (Ici 0) ∧
      (∀ t, t ≤ 1 / 4 → g t = a * t) ∧
      (∀ t, 1 / 2 ≤ t → g t = s₀ + μ * t) ∧
      g '' Icc 0 1 = Icc 0 (s₀ + μ) :=
  ⟨smoothStretch a s₀ μ, contDiff_smoothStretch a s₀ μ,
    strictMonoOn_smoothStretch ha haμ hs₀,
    fun _ ht => smoothStretch_of_le a s₀ μ ht,
    fun _ ht => smoothStretch_of_ge a s₀ μ ht,
    smoothStretch_image_Icc ha haμ hs₀⟩

end DifferentialGeometry.Analysis
