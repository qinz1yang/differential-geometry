import Mathlib.Topology.MetricSpace.Pseudo.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Convergence
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.StrongConvergence

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {L : ℝ}


namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem intervalIntegrable_quadratic_of_continuousOn
    (hL : 0 ≤ L) {A : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Icc 0 L)) (u : timeH1 E L) :
    IntervalIntegrable
      (fun r => inner ℝ (A r (u.deriv r)) (u.deriv r)) volume 0 L := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hAmeas : AEStronglyMeasurable A (timeMeasure L) := by
    simpa only [timeMeasure] using hA.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  have hC : ∀ᵐ r ∂timeMeasure L, ‖A r‖ ≤ (C : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have h : ‖A r‖ ≤ max C₀ 0 := (hC₀ r hr).trans (le_max_left _ _)
    rw [show (C : ℝ) = max C₀ 0 by rfl]
    exact h
  exact timeQuad_int A hAmeas C hC hL u.deriv

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem tendsto_intervalIntegral_quadratic_of_tendsto_timeH1
    (hL : 0 ≤ L) (hK : IsCompact K)
    {A : ℕ → ℝ → E →L[ℝ] E} {ALim : ℝ → E →L[ℝ] E}
    (hAcont : ∀ n, ContinuousOn (fun p : ℝ × E => A n p.1) (Icc 0 L ×ˢ K))
    (hA : ContinuousOn (fun p : ℝ × E => ALim p.1) (Icc 0 L ×ˢ K))
    (hconv : TendstoUniformlyOn (fun n r => A n r) ALim atTop (Icc 0 L))
    {u : ℕ → timeH1 E L} {uLim : timeH1 E L}
    (huK : ∀ n r, r ∈ Icc 0 L → (u n).toFun r ∈ K)
    (hu : Tendsto u atTop (𝓝 uLim)) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..L,
      (1 / 2) * inner ℝ (A n r ((u n).deriv r)) ((u n).deriv r)) atTop
      (𝓝 (∫ r in (0 : ℝ)..L,
        (1 / 2) * inner ℝ (ALim r (uLim.deriv r)) (uLim.deriv r))) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hJc : IsCompact (Icc (0 : ℝ) L) := isCompact_Icc
  have hKprod : IsCompact (Icc (0 : ℝ) L ×ˢ K) := hJc.prod hK
  let Cb : ℕ → ℝ := fun n =>
    Classical.choose (hKprod.exists_bound_of_continuousOn (hAcont n))
  have hCb : ∀ n p, p ∈ Icc (0 : ℝ) L ×ˢ K → ‖A n p.1‖ ≤ Cb n := fun n =>
    Classical.choose_spec (hKprod.exists_bound_of_continuousOn (hAcont n))
  let CbLim : ℝ := Classical.choose (hKprod.exists_bound_of_continuousOn hA)
  have hCbLim : ∀ p, p ∈ Icc (0 : ℝ) L ×ˢ K → ‖ALim p.1‖ ≤ CbLim :=
    Classical.choose_spec (hKprod.exists_bound_of_continuousOn hA)
  let Cseq : ℕ → ℝ≥0 := fun n => ⟨max (Cb n) 0, le_max_right _ _⟩
  let Clim : ℝ≥0 := ⟨max CbLim 0, le_max_right _ _⟩
  have hlimK : ∀ r ∈ Icc (0 : ℝ) L, uLim.toFun r ∈ K := by
    intro r hr
    exact hK.isClosed.mem_of_tendsto
      ((DifferentialGeometry.Analysis.timeH1_tendstoUniformly u uLim hu).tendsto_at ⟨r, hr⟩)
      (Eventually.of_forall fun n => huK n r hr)
  have hCseq : ∀ n, ∀ᵐ r ∂timeMeasure L, ‖A n r‖ ≤ (Cseq n : ℝ) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have h : ‖A n r‖ ≤ max (Cb n) 0 :=
      (hCb n (r, (u n).toFun r) ⟨hr, huK n r hr⟩).trans (le_max_left _ _)
    rw [show (Cseq n : ℝ) = max (Cb n) 0 by rfl]
    exact h
  have hClim : ∀ᵐ r ∂timeMeasure L, ‖ALim r‖ ≤ (Clim : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have h : ‖ALim r‖ ≤ max CbLim 0 :=
      (hCbLim (r, uLim.toFun r) ⟨hr, hlimK r hr⟩).trans (le_max_left _ _)
    rw [show (Clim : ℝ) = max CbLim 0 by rfl]
    exact h
  have hAmeas : ∀ n, AEStronglyMeasurable (A n) (timeMeasure L) := by
    intro n
    have hpair : ContinuousOn (fun r : ℝ => (r, (u n).toFun r)) (Icc (0 : ℝ) L) :=
      continuousOn_id.prodMk (u n).continuousOn_toFun
    have hc : ContinuousOn (A n) (Icc (0 : ℝ) L) := by
      convert (hAcont n).comp hpair (by
        intro r hr
        exact ⟨hr, huK n r hr⟩) using 1
      funext r
      rfl
    simpa only [timeMeasure] using hc.aestronglyMeasurable measurableSet_Icc
  have hAmeasLim : AEStronglyMeasurable ALim (timeMeasure L) := by
    have hpair : ContinuousOn (fun r : ℝ => (r, uLim.toFun r)) (Icc (0 : ℝ) L) :=
      continuousOn_id.prodMk uLim.continuousOn_toFun
    have hc : ContinuousOn ALim (Icc (0 : ℝ) L) := by
      convert hA.comp hpair (by
        intro r hr
        exact ⟨hr, hlimK r hr⟩) using 1
      funext r
      rfl
    simpa only [timeMeasure] using hc.aestronglyMeasurable measurableSet_Icc
  have hconvAE : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ r ∂timeMeasure L, ‖A n r - ALim r‖ ≤ δ := by
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have h := (hn r hr).le
    simpa only [dist_eq_norm, norm_sub_rev] using h
  have hdu : Tendsto (fun n => (u n).deriv) atTop (𝓝 uLim.deriv) :=
    ((timeH1.timeDeriv E L).continuous.tendsto uLim).comp hu
  have hquad := timeQuad_strong A ALim hAmeas hAmeasLim Cseq Clim hCseq hClim
    hconvAE (fun n => (u n).deriv) uLim.deriv hdu
  have hseq : (fun n => ∫ r in (0 : ℝ)..L,
      (1 / 2) * inner ℝ (A n r ((u n).deriv r)) ((u n).deriv r)) =
      (fun n => (1 / 2) * timeQuad (A n) (hAmeas n) (Cseq n) (hCseq n)
        ((u n).deriv)) := by
    funext n
    rw [timeQuad_eq_integral (A n) (hAmeas n) (Cseq n) (hCseq n) hL]
    rw [intervalIntegral.integral_const_mul]
  have hlim : (fun n => (1 / 2) * timeQuad (A n) (hAmeas n) (Cseq n) (hCseq n)
      ((u n).deriv)) = fun n => ∫ r in (0 : ℝ)..L,
      (1 / 2) * inner ℝ (A n r ((u n).deriv r)) ((u n).deriv r) := hseq.symm
  have hscaled : Tendsto (fun n => (1 / 2) * timeQuad (A n) (hAmeas n) (Cseq n)
      (hCseq n) ((u n).deriv)) atTop
      (𝓝 ((1 / 2) * timeQuad ALim hAmeasLim Clim hClim uLim.deriv)) :=
    hquad.const_mul (1 / 2)
  rw [hlim] at hscaled
  have hlimEq : (1 / 2) * timeQuad ALim hAmeasLim Clim hClim uLim.deriv =
      ∫ r in (0 : ℝ)..L,
        (1 / 2) * inner ℝ (ALim r (uLim.deriv r)) (uLim.deriv r) := by
    rw [timeQuad_eq_integral ALim hAmeasLim Clim hClim hL]
    rw [intervalIntegral.integral_const_mul]
  simpa only [hlimEq] using hscaled
