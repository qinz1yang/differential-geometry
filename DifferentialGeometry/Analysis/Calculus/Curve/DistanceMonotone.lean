module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis

theorem exists_strictMonoOn_dist_of_hasDerivWithinAt_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {gamma : ℝ → E} {S : ℝ} (hS : 0 < S) {v : E} (hv : v ≠ 0)
    (hC : ContDiffOn ℝ 1 gamma (Icc 0 S))
    (hd : HasDerivWithinAt gamma v (Icc 0 S) 0) :
    ∃ s₁ ∈ Ioc 0 S, StrictMonoOn (fun s => ‖gamma s - gamma 0‖) (Icc 0 s₁) := by
  have hδ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) S) := uniqueDiffOn_Icc hS
  have hcont : ContinuousOn (derivWithin gamma (Icc 0 S)) (Icc 0 S) :=
    hC.continuousOn_derivWithin hU le_rfl
  have hder0 : derivWithin gamma (Icc 0 S) 0 = v := hd.derivWithin (hU 0 ⟨le_rfl, hS.le⟩)
  obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s₀ ∈ Ioc 0 S, ∀ s ∈ Icc 0 s₀,
      ‖derivWithin gamma (Icc 0 S) s - v‖ ≤ ‖v‖ / 8 := by
    have h0 := hcont 0 ⟨le_rfl, hS.le⟩
    have : ∀ᶠ s in 𝓝[Icc 0 S] 0, ‖derivWithin gamma (Icc 0 S) s - v‖ < ‖v‖ / 8 := by
      have := h0.eventually (ball_mem_nhds (derivWithin gamma (Icc 0 S) 0) (by linarith : 0 < ‖v‖ / 8))
      filter_upwards [this] with s hs
      rw [dist_eq_norm, hder0] at hs
      exact hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp this
    refine ⟨min (ε / 2) S, ⟨lt_min (by linarith) hS, min_le_right _ _⟩, fun s hs => ?_⟩
    have hsS : s ∈ Icc 0 S := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    have hsε : s ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (hs.2.trans (min_le_left _ _)) (by linarith)
    exact (hεs ⟨hsε, hsS⟩).le
  have hs₀S : s₀ ≤ S := hs₀.2
  have hs₀pos : 0 < s₀ := hs₀.1
  refine ⟨s₀, hs₀, ?_⟩
  have hgam : ∀ x ∈ Ioo (0 : ℝ) S, HasDerivAt gamma (derivWithin gamma (Icc 0 S) x) x := by
    intro x hx
    have hmem : Icc (0 : ℝ) S ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdw : DifferentiableWithinAt ℝ gamma (Icc 0 S) x :=
      (hC.differentiableOn (by norm_num)) x ⟨hx.1.le, hx.2.le⟩
    have hda : DifferentiableAt ℝ gamma x := hdw.differentiableAt hmem
    have := hda.hasDerivAt
    rwa [← derivWithin_of_mem_nhds hmem] at this
  have hdisp : ∀ x ∈ Icc 0 s₀, ‖gamma x - gamma 0 - x • v‖ ≤ (‖v‖ / 8) * x := by
    intro x hx
    have hconv : Convex ℝ (Icc (0 : ℝ) x) := convex_Icc 0 x
    have hφ : ∀ y ∈ Icc (0 : ℝ) x, HasDerivWithinAt (fun y => gamma y - y • v)
        (derivWithin gamma (Icc 0 S) y - v) (Icc 0 x) y := by
      intro y hy
      have hyS : y ∈ Icc 0 S := ⟨hy.1, hy.2.trans (hx.2.trans hs₀S)⟩
      have h1 : HasDerivWithinAt gamma (derivWithin gamma (Icc 0 S) y) (Icc 0 S) y :=
        ((hC.differentiableOn (by norm_num)) y hyS).hasDerivWithinAt
      have h2 := h1.mono (show Icc (0 : ℝ) x ⊆ Icc 0 S from
        Icc_subset_Icc le_rfl (hx.2.trans hs₀S))
      have h3 : HasDerivWithinAt (fun y : ℝ => y • v) v (Icc 0 x) y := by
        simpa using ((hasDerivWithinAt_id y (Icc 0 x)).smul_const v)
      exact h2.sub h3
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hφ
      (C := ‖v‖ / 8) (fun y hy => hs₀' y ⟨hy.1, hy.2.trans hx.2⟩)
      (⟨le_rfl, hx.1⟩ : (0 : ℝ) ∈ Icc 0 x) (⟨hx.1, le_rfl⟩ : x ∈ Icc 0 x)
    calc ‖gamma x - gamma 0 - x • v‖ = ‖(gamma x - x • v) - (gamma 0 - (0 : ℝ) • v)‖ := by
          congr 1
          rw [zero_smul]
          abel
      _ ≤ ‖v‖ / 8 * ‖x - 0‖ := this
      _ = ‖v‖ / 8 * x := by rw [sub_zero, Real.norm_of_nonneg hx.1]
  set z₀ := gamma 0 with hz₀
  have hmono : StrictMonoOn (fun s => ‖gamma s - z₀‖ ^ 2) (Icc 0 s₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 s₀)
    · have : ContinuousOn gamma (Icc 0 S) := hC.continuousOn
      exact ((this.mono (Icc_subset_Icc le_rfl hs₀S)).sub continuousOn_const).norm.pow 2
    · intro x hx
      rw [interior_Icc] at hx
      have hxS : x ∈ Ioo 0 S := ⟨hx.1, hx.2.trans_le hs₀S⟩
      have hder := ((hgam x hxS).sub_const z₀).norm_sq
      rw [hder.deriv]
      have hxI : x ∈ Icc 0 s₀ := ⟨hx.1.le, hx.2.le⟩
      set e₁ : E := gamma x - z₀ - x • v with he₁
      set e₂ : E := derivWithin gamma (Icc 0 S) x - v with he₂
      have hb₁ : ‖e₁‖ ≤ ‖v‖ / 8 * x := hdisp x hxI
      have hb₂ : ‖e₂‖ ≤ ‖v‖ / 8 := hs₀' x hxI
      have hp : gamma x - z₀ = x • v + e₁ := by rw [he₁]; abel
      have hq : derivWithin gamma (Icc 0 S) x = v + e₂ := by rw [he₂]; abel
      rw [hp, hq]
      have hx0 : 0 < x := hx.1
      have a1 : inner ℝ (x • v) v = x * ‖v‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have a2 : |inner ℝ (x • v) e₂| ≤ x * ‖v‖ * (‖v‖ / 8) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hx0.le]
        exact mul_le_mul_of_nonneg_left hb₂ (by positivity)
      have a3 : |inner ℝ e₁ v| ≤ ‖v‖ / 8 * x * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb₁ hδ.le)
      have a4 : |inner ℝ e₁ e₂| ≤ ‖v‖ / 8 * x * (‖v‖ / 8) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity))
      rw [inner_add_left, inner_add_right, inner_add_right, a1]
      have h2 := (abs_le.mp a2).1
      have h3 := (abs_le.mp a3).1
      have h4 := (abs_le.mp a4).1
      have hxd : 0 < x * ‖v‖ ^ 2 := by positivity
      nlinarith [hxd]
  intro a ha b hb hab
  have := hmono ha hb hab
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

end DifferentialGeometry.Analysis
