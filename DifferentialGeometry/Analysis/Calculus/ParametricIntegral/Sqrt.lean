module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

private lemma hasDerivAt_slice_fst {G : ℝ × ℝ → ℝ} {s t : ℝ}
    (h : DifferentiableAt ℝ G (s, t)) :
    HasDerivAt (fun u : ℝ => G (u, t)) (fderiv ℝ G (s, t) (1, 0)) s := by
  have hcomp : HasFDerivAt (fun u : ℝ => G (u, t))
      ((fderiv ℝ G (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    h.hasFDerivAt.comp s (hasFDerivAt_prodMk_left s t)
  have hd := hcomp.hasDerivAt
  simpa only [ContinuousLinearMap.inl, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    zero_apply, add_zero] using hd

private lemma fderiv_apply_one_of_hasDerivAt {f : ℝ → ℝ} {c x : ℝ}
    (h : HasDerivAt f c x) : fderiv ℝ f x 1 = c := by
  rw [h.hasFDerivAt.fderiv]
  simp

private lemma hasDerivAt_sqrt_slice {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {s t : ℝ} (hpos : 0 < G (s, t)) :
    HasDerivAt (fun u : ℝ => Real.sqrt (G (u, t)))
      (fderiv ℝ G (s, t) (1, 0) / (2 * Real.sqrt (G (s, t)))) s := by
  have hd : DifferentiableAt ℝ G (s, t) :=
    (hG.differentiable (by norm_num)).differentiableAt
  exact (hasDerivAt_slice_fst hd).sqrt (ne_of_gt hpos)

theorem second_deriv_integral_sqrt_eq_half_integral_second {G : ℝ × ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hG : ContDiff ℝ 2 G)
    (hG0 : ∀ t ∈ Icc a b, G (0, t) = 1)
    (hcrit : ∀ t ∈ Icc a b, fderiv ℝ G (0, t) (1, 0) = 0) :
    HasDerivAt
      (fun s : ℝ => deriv (fun s' : ℝ => ∫ t in a..b, Real.sqrt (G (s', t))) s)
      ((1 / 2 : ℝ) * ∫ t in a..b,
        fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ G p (1, 0)) (0, t) (1, 0)) 0 := by
  classical
  let A : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p (1, 0)
  let B : ℝ × ℝ → ℝ := fun p => fderiv ℝ A p (1, 0)
  let G1 : ℝ × ℝ → ℝ := fun p => A p / (2 * Real.sqrt (G p))
  let H : ℝ × ℝ → ℝ := fun p => fderiv ℝ G1 p (1, 0)
  let F : ℝ → ℝ := fun s => ∫ t in a..b, Real.sqrt (G (s, t))
  have hAcd : ContDiff ℝ 1 A := by
    have hfd : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ G p) :=
      hG.fderiv_right (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp hfd
  have hpos0 : ∀ t ∈ Icc a b, 0 < G (0, t) := by
    intro t ht
    rw [hG0 t ht]
    norm_num
  have hTube : ∃ U T : Set ℝ, IsOpen U ∧ IsOpen T ∧ (0 : ℝ) ∈ U ∧ Icc a b ⊆ T ∧
      ∀ p : ℝ × ℝ, p ∈ U ×ˢ T → 0 < G p := by
    have hOpen : IsOpen {p : ℝ × ℝ | 0 < G p} :=
      isOpen_lt continuous_const hG.continuous
    have hsub : ({0} : Set ℝ) ×ˢ Icc a b ⊆ {p : ℝ × ℝ | 0 < G p} := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      simp only [mem_singleton_iff] at hs
      subst s
      exact hpos0 t ht
    obtain ⟨U, T, hU, hT, h0U, hIT, hUT⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hOpen hsub
    exact ⟨U, T, hU, hT, h0U (mem_singleton 0), hIT, hUT⟩
  obtain ⟨U, T, hU, hT, h0U, hIT, hpos⟩ := hTube
  have hW : IsOpen (U ×ˢ T) := hU.prod hT
  have hsqrt_cd₂ : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => Real.sqrt (G p)) (U ×ˢ T) :=
    (hG.contDiffOn.mono (subset_univ (U ×ˢ T))).sqrt
      (fun p hp => ne_of_gt (hpos p hp))
  have hsqrt_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Real.sqrt (G p)) (U ×ˢ T) :=
    hsqrt_cd₂.of_le (by norm_num)
  have hG1_cd : ContDiffOn ℝ 1 G1 (U ×ˢ T) := by
    have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => 2 * Real.sqrt (G p)) (U ×ˢ T) :=
      contDiffOn_const.mul hsqrt_cd
    exact hAcd.contDiffOn.div hden (fun p hp => by
      have hp' : 0 < G p := hpos p hp
      positivity)
  have hHcd : ContDiffOn ℝ 0 H (U ×ˢ T) := by
    have hfd : ContDiffOn ℝ 0 (fun p : ℝ × ℝ => fderiv ℝ G1 p) (U ×ˢ T) :=
      hG1_cd.fderiv_of_isOpen hW (m := 0) (by norm_num)
    simpa only [H] using hfd.clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let c : ℝ := -(ε / 2)
  let d : ℝ := ε / 2
  have hc0 : c < 0 := by dsimp only [c]; linarith
  have h0d : 0 < d := by dsimp only [d]; linarith
  have hJsubU : Icc c d ⊆ U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp only [c, d] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hIccT : Icc a b ⊆ T := hIT
  have hswap_mem : ∀ p ∈ Icc a b ×ˢ Icc c d, (p.2, p.1) ∈ U ×ˢ T := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    exact ⟨hJsubU hs, hIccT (by simpa only [mem_Icc] using hx)⟩
  have hcontSwap : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hFirst : ∀ s ∈ Icc c d,
      HasDerivWithinAt (fun s' : ℝ => ∫ t in a..b, Real.sqrt (G (s', t)))
        (∫ t in a..b, G1 (s, t)) (Icc c d) s := by
    apply DifferentialGeometry.Analysis.Calculus.hasDerivWithinAt_paramIntervalIntegral_on_interval
      (p := a) (q := b) (s := c) (u := d) hab
    · exact hsqrt_cd.continuousOn.comp hcontSwap.continuousOn hswap_mem
    · exact hG1_cd.continuousOn.comp hcontSwap.continuousOn hswap_mem
    · intro x hx s hs
      have hsU : s ∈ U := hJsubU hs
      have hxT : x ∈ T := hIccT (by simpa only [mem_Icc] using hx)
      have hpos' : 0 < G (s, x) := hpos (s, x) ⟨hsU, hxT⟩
      simpa only [G1, A] using
        (hasDerivAt_sqrt_slice hG hpos').hasDerivWithinAt
  have hSecond : ∀ s ∈ Icc c d,
      HasDerivWithinAt (fun s' : ℝ => ∫ t in a..b, G1 (s', t))
        (∫ t in a..b, H (s, t)) (Icc c d) s := by
    apply DifferentialGeometry.Analysis.Calculus.hasDerivWithinAt_paramIntervalIntegral_on_interval
      (p := a) (q := b) (s := c) (u := d) hab
    · exact hG1_cd.continuousOn.comp hcontSwap.continuousOn hswap_mem
    · exact hHcd.continuousOn.comp hcontSwap.continuousOn hswap_mem
    · intro x hx s hs
      have hsU : s ∈ U := hJsubU hs
      have hxT : x ∈ T := hIccT (by simpa only [mem_Icc] using hx)
      have hmem : (s, x) ∈ U ×ˢ T := ⟨hsU, hxT⟩
      have hdAt : DifferentiableAt ℝ G1 (s, x) :=
        ((hG1_cd (s, x) hmem).differentiableWithinAt (by norm_num)).differentiableAt
          (hW.mem_nhds hmem)
      simpa only [H] using (hasDerivAt_slice_fst hdAt).hasDerivWithinAt
  have hH_zero : ∀ t ∈ Icc a b, H (0, t) = B (0, t) / 2 := by
    intro t ht
    have hpos' : 0 < G (0, t) := hpos0 t ht
    have hmem : (0, t) ∈ U ×ˢ T := ⟨h0U, hIccT ht⟩
    have hdAt : DifferentiableAt ℝ G1 (0, t) :=
      ((hG1_cd (0, t) hmem).differentiableWithinAt (by norm_num)).differentiableAt
        (hW.mem_nhds hmem)
    have hHderiv : HasDerivAt (fun s : ℝ => G1 (s, t)) (H (0, t)) 0 := by
      simpa only [H] using hasDerivAt_slice_fst hdAt
    have hA_slice : HasDerivAt (fun s : ℝ => A (s, t)) (B (0, t)) 0 := by
      have hAdAt : DifferentiableAt ℝ A (0, t) :=
        (hAcd.differentiable (by norm_num)).differentiableAt
      simpa only [B] using hasDerivAt_slice_fst hAdAt
    have hsqrt_slice : HasDerivAt (fun s : ℝ => Real.sqrt (G (s, t)))
        (A (0, t) / (2 * Real.sqrt (G (0, t)))) 0 :=
      hasDerivAt_sqrt_slice hG hpos'
    have hden_slice : HasDerivAt (fun s : ℝ => 2 * Real.sqrt (G (s, t)))
        (2 * (A (0, t) / (2 * Real.sqrt (G (0, t))))) 0 :=
      hsqrt_slice.const_mul 2
    have hden_ne : 2 * Real.sqrt (G (0, t)) ≠ 0 := by
      have hsqrt_ne : Real.sqrt (G (0, t)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hpos')
      positivity
    have hquot : HasDerivAt (fun s : ℝ => A (s, t) / (2 * Real.sqrt (G (s, t))))
        (B (0, t) / 2) 0 := by
      have h := hA_slice.fun_div hden_slice hden_ne
      convert h using 1
      simp only [A, hG0 t ht, Real.sqrt_one, hcrit t ht]
      ring
    exact hHderiv.unique (by simpa only [G1] using hquot)
  have hSecond0 : HasDerivAt (fun s : ℝ => ∫ t in a..b, G1 (s, t))
      (∫ t in a..b, H (0, t)) 0 :=
    (hSecond 0 ⟨hc0.le, h0d.le⟩).hasDerivAt (Icc_mem_nhds hc0 h0d)
  have hderivEq : (fun s : ℝ => deriv F s) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ => ∫ t in a..b, G1 (s, t)) := by
    filter_upwards [Ioo_mem_nhds hc0 h0d] with s hs
    exact (hFirst s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2) |>.deriv
  have hIntH : (∫ t in a..b, H (0, t)) = (1 / 2 : ℝ) * ∫ t in a..b, B (0, t) := by
    have hcongr : (∫ t in a..b, H (0, t)) = ∫ t in a..b, B (0, t) / 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htIcc : t ∈ Icc a b := by
        simpa only [uIcc_of_le hab] using ht
      exact hH_zero t htIcc
    rw [hcongr, intervalIntegral.integral_div]
    ring
  have hSecondTarget : HasDerivAt (fun s : ℝ => ∫ t in a..b, G1 (s, t))
      ((1 / 2 : ℝ) * ∫ t in a..b, B (0, t)) 0 := by
    simpa only [hIntH] using hSecond0
  have hFinal : HasDerivAt (fun s : ℝ => deriv F s)
      ((1 / 2 : ℝ) * ∫ t in a..b, B (0, t)) 0 :=
    hSecondTarget.congr_of_eventuallyEq hderivEq
  simpa only [F, B, A] using hFinal

end DifferentialGeometry.Analysis
