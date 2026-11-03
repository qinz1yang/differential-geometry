module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.StrongConvergence
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Convergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem tendsto_integral_quadratic_of_tendsto_timeH1
    {L : ℝ} {J : Set ℝ} {K : Set E}
    {Q : ℝ → E → E →L[ℝ] E}
    (hQ : ContinuousOn (fun p : ℝ × E => Q p.1 p.2) (J ×ˢ K))
    (hJc : IsCompact J) (hKc : IsCompact K)
    {τ : ℕ → ℝ → ℝ} {τLim : ℝ → ℝ}
    (hτc : ∀ n, ContinuousOn (τ n) (Icc (0 : ℝ) L))
    (hτLimc : ContinuousOn τLim (Icc (0 : ℝ) L))
    (hτ : TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) => τ n r.1)
      (fun r => τLim r.1) atTop)
    (hτJ : ∀ n (r : Icc (0 : ℝ) L), τ n r.1 ∈ J)
    (hτLimJ : ∀ r : Icc (0 : ℝ) L, τLim r.1 ∈ J)
    {u : ℕ → timeH1 E L} {uLim : timeH1 E L}
    (hu : Tendsto u atTop (𝓝 uLim))
    (huK : ∀ n (r : Icc (0 : ℝ) L), (u n).toFun r.1 ∈ K)
    (huLimK : ∀ r : Icc (0 : ℝ) L, uLim.toFun r.1 ∈ K)
    (hL : 0 ≤ L) :
    Tendsto
      (fun n => ∫ r in (0 : ℝ)..L,
        (1 / 2 : ℝ) * inner ℝ
          (Q (τ n r) ((u n).toFun r) ((u n).deriv r))
          ((u n).deriv r))
      atTop
      (𝓝 (∫ r in (0 : ℝ)..L,
        (1 / 2 : ℝ) * inner ℝ
          (Q (τLim r) (uLim.toFun r) (uLim.deriv r))
          (uLim.deriv r))) := by
  let A : ℕ → ℝ → E →L[ℝ] E := fun n r =>
    (1 / 2 : ℝ) • Q (τ n r) ((u n).toFun r)
  let ALim : ℝ → E →L[ℝ] E := fun r =>
    (1 / 2 : ℝ) • Q (τLim r) (uLim.toFun r)
  have htoFun : TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) => (u n).toFun r.1)
      (fun r => uLim.toFun r.1) atTop :=
    DifferentialGeometry.Analysis.timeH1_tendstoUniformly u uLim hu
  have hpairUniform : TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) => (τ n r.1, (u n).toFun r.1))
      (fun r => (τLim r.1, uLim.toFun r.1)) atTop := by
    have htwo := hτ.prodMk htoFun
    rw [tendstoUniformly_iff_tendsto] at htwo ⊢
    have hdiag : Tendsto (fun n : ℕ => (n, n)) atTop (atTop ×ˢ atTop) :=
      tendsto_id.prodMk tendsto_id
    have hpull : Tendsto (fun q : ℕ × Icc (0 : ℝ) L => ((q.1, q.1), q.2))
        (atTop ×ˢ ⊤) ((atTop ×ˢ atTop) ×ˢ ⊤) :=
      (hdiag.comp tendsto_fst).prodMk tendsto_snd
    exact htwo.comp hpull
  have hpair (n : ℕ) : ContinuousOn
      (fun r : ℝ => (τ n r, (u n).toFun r)) (Icc (0 : ℝ) L) :=
    (hτc n).prodMk (u n).continuousOn_toFun
  have hpairLim : ContinuousOn
      (fun r : ℝ => (τLim r, uLim.toFun r)) (Icc (0 : ℝ) L) :=
    hτLimc.prodMk uLim.continuousOn_toFun
  have hAcont (n : ℕ) : ContinuousOn (A n) (Icc (0 : ℝ) L) := by
    change ContinuousOn
      ((1 / 2 : ℝ) • fun r => Q (τ n r) ((u n).toFun r))
      (Icc (0 : ℝ) L)
    exact (hQ.comp (hpair n) fun r hr =>
      ⟨hτJ n ⟨r, hr⟩, huK n ⟨r, hr⟩⟩).const_smul _
  have hALimCont : ContinuousOn ALim (Icc (0 : ℝ) L) := by
    change ContinuousOn
      ((1 / 2 : ℝ) • fun r => Q (τLim r) (uLim.toFun r))
      (Icc (0 : ℝ) L)
    exact (hQ.comp hpairLim fun r hr =>
      ⟨hτLimJ ⟨r, hr⟩, huLimK ⟨r, hr⟩⟩).const_smul _
  have hA (n : ℕ) : AEStronglyMeasurable (A n) (timeMeasure L) := by
    simpa only [timeMeasure] using
      (hAcont n).aestronglyMeasurable measurableSet_Icc
  have hALim : AEStronglyMeasurable ALim (timeMeasure L) := by
    simpa only [timeMeasure] using
      hALimCont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hCraw⟩ := (hJc.prod hKc).exists_bound_of_continuousOn hQ
  let C₀ : NNReal := Real.toNNReal (max C 0)
  have hC₀coe : (C₀ : ℝ) = max C 0 := Real.coe_toNNReal _ (le_max_right C 0)
  have hCbound : ∀ p ∈ J ×ˢ K, ‖(1 / 2 : ℝ) • Q p.1 p.2‖ ≤ (C₀ : ℝ) := by
    intro p hp
    have hnorm : ‖Q p.1 p.2‖ ≤ C := hCraw p hp
    have hC0 : 0 ≤ C := (norm_nonneg _).trans hnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hC₀coe]
    nlinarith [le_max_left C 0]
  have hC : ∀ n, ∀ᵐ r ∂timeMeasure L, ‖A n r‖ ≤ (C₀ : ℝ) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hCbound (τ n r, (u n).toFun r)
      ⟨hτJ n ⟨r, hr⟩, huK n ⟨r, hr⟩⟩
  have hCLim : ∀ᵐ r ∂timeMeasure L, ‖ALim r‖ ≤ (C₀ : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hCbound (τLim r, uLim.toFun r)
      ⟨hτLimJ ⟨r, hr⟩, huLimK ⟨r, hr⟩⟩
  have hQuc : UniformContinuousOn (fun p : ℝ × E => Q p.1 p.2) (J ×ˢ K) :=
    (hJc.prod hKc).uniformContinuousOn_of_continuous hQ
  have hQuniform : TendstoUniformly
      (fun n (r : Icc (0 : ℝ) L) => Q (τ n r.1) ((u n).toFun r.1))
      (fun r => Q (τLim r.1) (uLim.toFun r.1)) atTop :=
    hQuc.comp_tendstoUniformly
      (s := J ×ˢ K)
      (F := fun n (r : Icc (0 : ℝ) L) => (τ n r.1, (u n).toFun r.1))
      (f := fun r => (τLim r.1, uLim.toFun r.1))
      (fun n r => ⟨hτJ n r, huK n r⟩)
      (fun r => ⟨hτLimJ r, huLimK r⟩)
      hpairUniform
  have hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ r ∂timeMeasure L, ‖A n r - ALim r‖ ≤ δ := by
    intro δ hδ
    have hδ2 : 0 < 2 * δ := by positivity
    have hunif : TendstoUniformly
        (fun n (r : Icc (0 : ℝ) L) => A n r.1) (fun r => ALim r.1) atTop := by
      rw [Metric.tendstoUniformly_iff] at hQuniform ⊢
      intro ε hε
      have hε2 : 0 < 2 * ε := by positivity
      filter_upwards [hQuniform (2 * ε) hε2] with n hn r
      have hnr := hn r
      rw [dist_eq_norm] at hnr ⊢
      dsimp only [A, ALim]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hev' := (Metric.tendstoUniformly_iff.1 hunif) δ hδ
    filter_upwards [hev'] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [dist_eq_norm, norm_sub_rev] using (hn ⟨r, hr⟩).le
  have hdv : Tendsto (fun n => (u n).deriv) atTop (𝓝 uLim.deriv) :=
    ((timeH1.timeDeriv E L).continuous.tendsto uLim).comp hu
  have hq := timeQuad_strong A ALim hA hALim (fun _ => C₀) C₀ hC hCLim hconv
    (fun n => (u n).deriv) uLim.deriv hdv
  have hlimEq := timeQuad_eq_integral ALim hALim C₀ hCLim hL uLim.deriv
  have hseqEq :
      (fun n => timeQuad (A n) (hA n) C₀ (hC n) ((u n).deriv)) =
        (fun n => ∫ r in (0 : ℝ)..L,
          inner ℝ (A n r ((u n).deriv r)) ((u n).deriv r)) := by
    funext n
    exact timeQuad_eq_integral (A n) (hA n) C₀ (hC n) hL ((u n).deriv)
  rw [hlimEq, hseqEq] at hq
  dsimp only [A, ALim] at hq
  simpa only [smul_apply, real_inner_smul_left] using hq

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
