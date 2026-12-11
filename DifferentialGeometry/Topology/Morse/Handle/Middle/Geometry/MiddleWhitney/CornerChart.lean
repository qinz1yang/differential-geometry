module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CoordSubmersion
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Defs
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels

public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology

namespace GradientLikeStrip
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_cornerChart (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w : Fin (D.chart q hq).k → ℝ}
    (hw : w ∈ D.sardZeros p hq ε c hp) (htr : D.isSardTransverse p hq ε c hp) :
    ∃ U φ, D.IsCornerChart c hp hq ε ℓ
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))) U φ := by
  classical
  obtain ⟨hε, -, -, hrmp, hrmq, hpq, hU⟩ := hv
  obtain ⟨⟨hw0, hland⟩, -, hSw⟩ := hw
  have hw0' : w ≠ 0 := hw0
  have hpab : f p ∈ Ioo a b := D.f_mem_Ioo p hp
  have hqab : f q ∈ Ioo a b := D.f_mem_Ioo q hq
  have hrmp0 := D.rm_pos p hp
  have hrmq0 := D.rm_pos q hq
  have hrmpR : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hrmqR : D.rm q hq ≤ (D.chart q hq).R := (D.hrm q hq).2
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by nlinarith
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by nlinarith
  have hUL : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨by linarith [hy.1], hy.2⟩
  have hUR : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨hy.1, by linarith [hy.2]⟩
  have hac : a ≤ c := by linarith [hpab.1]
  have hcb : c ≤ b := by linarith [hqab.2]
  have hfP : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      f (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u))) = c := by
    intro u hu
    have hfx₁ : f ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) = f q - ε :=
      (D.chart q hq).f_chart_of_mem_leftModelSphere hRq
        ((D.chart q hq).sphereParam_mem_leftModelSphere hε.le hu)
    have := f_flow_eq_sub_of_levels hf (D := D)
      (x := (D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) (T := f q - ε - c)
      (by rw [hfx₁]; exact ⟨by linarith [hpab.1], by linarith [hqab.2]⟩)
      (by rw [hfx₁, sub_sub_cancel]; exact ⟨hac, hcb⟩) (by
        intro y hy
        rw [hfx₁, sub_sub_cancel, uIcc_of_ge hc₂.le] at hy
        exact hU y ⟨by linarith [hy.1], hy.2⟩) _ right_mem_uIcc
    rw [this, hfx₁]; ring
  have hPL : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) ∈
        D.leftSphere q hq ε c := fun u hu =>
    ⟨_, ⟨_, (D.chart q hq).sphereParam_mem_leftModelSphere hε.le hu, rfl⟩, rfl⟩
  have hLP : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      D.leftCoord q hq ε (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))
        = 0 := fun u hu =>
    ((mem_leftSphere_iff_coord hf D hq hε (by linarith) hac hc₂.le hUL (hfP u hu)).1
      (hPL u hu)).1
  have hRP : ∀ u : Fin (D.chart q hq).k → ℝ, u ≠ 0 →
      D.rightCoord p hp ε (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))
        = negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u)) := by
    intro u hu
    unfold rightCoord landing
    rw [hfP u hu]
  set x := D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)) with hx
  have hfx : f x = c := hfP w hw0'
  have hxL : x ∈ D.leftSphere q hq ε c := hPL w hw0'
  have hfland : f (D.landing p hq ε c ε w) = f p + ε :=
    f_landing hp hf hε hε hRq hc₁.le hc₂.le hU hw0'
  obtain ⟨Y, hYR, hYland⟩ := hland
  have hYR' : morseNorm n Y ≤ (D.chart p hp).R := le_of_lt hYR
  have hYsymm : (D.chart p hp).χ.symm (D.landing p hq ε c ε w) = Y := by
    rw [← hYland, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc Y hYR')]
  have hYnf : morseNormalForm (D.chart p hp).hk (f p) Y = f p + ε := by
    rw [← (D.chart p hp).hnorm Y hYR', hYland, hfland]
  have hYv : posPart (D.chart p hp).hk Y ≠ 0 :=
    Morse.Strip.Foundations.posPart_ne_zero_of_lt_nf (D.chart p hp).hk (c := f p) (by rw [hYnf]; linarith)
  have hYu : negPart (D.chart p hp).hk Y = 0 := by
    have h0 : Morse.Strip.Foundations.scaledNegativePart (D.chart p hp).hk Y = 0 := by
      have : D.sardMap p hq ε c ε hp w = 0 := hSw
      unfold sardMap at this
      rwa [hYsymm] at this
    exact (Morse.Strip.Foundations.scaledNegativePart_eq_zero_iff (D.chart p hp).hk hYv).1 h0
  have hYsph : Y ∈ (D.chart p hp).rightModelSphere ε := by
    refine ⟨hYu, ?_⟩
    have := hYnf
    rw [DifferentialGeometry.Topology.Morse.Attachment.ModelCell.morseNormalForm_split, hYu,
      norm_zero] at this
    linarith
  have hxR : x ∈ D.rightSphere p hp ε c := by
    rw [D.mem_rightSphere_iff p hp ε c]
    exact ⟨Y, hYsph, hYland⟩
  have hxL' := (mem_leftSphere_iff_coord hf D hq hε (by linarith) hac hc₂.le hUL hfx).1 hxL
  have hxR' := (mem_rightSphere_iff_coord hf D hp hε (by linarith) hc₁.le hcb hUR hfx).1 hxR
  obtain ⟨OL, hOL, hSL, hLsm, hLd⟩ :=
    D.leftCoord_submersion hf hq hε (by linarith) hac hc₂.le hUL
  obtain ⟨OR, hOR, hSR, hRsm, hRd⟩ :=
    D.rightCoord_submersion hf hp hε (by linarith) hc₁.le hcb hUR
  have hxO : x ∈ OL ∩ OR := ⟨hSL hxL, hSR hxR⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : M → (Fin n → ℝ), ∀ z j, Ψ z j =
      if h : (j : ℕ) < (D.chart p hp).k then D.rightCoord p hp ε z ⟨j, h⟩
      else if h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k then
        D.leftCoord q hq ε z ⟨(j : ℕ) - (D.chart p hp).k, h'⟩
      else f z - c :=
    ⟨fun z j => if h : (j : ℕ) < (D.chart p hp).k then D.rightCoord p hp ε z ⟨j, h⟩
      else if h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k then
        D.leftCoord q hq ε z ⟨(j : ℕ) - (D.chart p hp).k, h'⟩
      else f z - c, fun _ _ => rfl⟩
  have hΨsm : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ Ψ (OL ∩ OR) := by
    refine contMDiffOn_pi_module_iff.2 fun j => ?_
    simp_rw [hΨ]
    by_cases h : (j : ℕ) < (D.chart p hp).k
    · simp only [h, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨j, h⟩ : Fin (D.chart p hp).k)).contDiff.contMDiff.comp_contMDiffOn
        (hRsm.mono inter_subset_right)
    · simp only [h, ↓reduceDIte]
      by_cases h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k
      · simp only [h', ↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ)
          (⟨(j : ℕ) - (D.chart p hp).k, h'⟩ : Fin (n - (D.chart q hq).k))).contDiff.contMDiff.comp_contMDiffOn
          (hLsm.mono inter_subset_left)
      · simp only [h', ↓reduceDIte]
        exact hf.contMDiffOn.sub contMDiffOn_const
  have hS0 : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hOL.inter hOR)
  have hx₀S : extChartAt I x x ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR) :=
    ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv]; exact hxO⟩
  have hsymmS : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ (extChartAt I x).symm
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left
  have hmapS : MapsTo (extChartAt I x).symm
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) (OL ∩ OR) :=
    fun z hz => hz.2
  have hΨc : ContDiffOn ℝ ∞ (Ψ ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 (hΨsm.comp hsymmS hmapS)
  have hRc : ContDiffOn ℝ ∞ (D.rightCoord p hp ε ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 ((hRsm.mono inter_subset_right).comp hsymmS hmapS)
  have hLc : ContDiffOn ℝ ∞ (D.leftCoord q hq ε ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 ((hLsm.mono inter_subset_left).comp hsymmS hmapS)
  have hFc : ContDiffOn ℝ ∞ (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) :=
    contMDiffOn_iff_contDiffOn.1 ((hf.contMDiffOn (s := univ)).comp hsymmS (fun _ _ => mem_univ _))
  have hnx₀ := hS0.mem_nhds hx₀S
  have hRcd := (hRc.contDiffAt hnx₀).differentiableAt (by simp)
  have hLcd := (hLc.contDiffAt hnx₀).differentiableAt (by simp)
  have hFcd := (hFc.contDiffAt hnx₀).differentiableAt (by simp)
  have hΨcd := (hΨc.contDiffAt hnx₀).differentiableAt (by simp)
  have hmf : ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (g : M → E'),
      MDifferentiableAt I 𝓘(ℝ, E') g x → ∀ v : Fin n → ℝ,
        mfderiv I 𝓘(ℝ, E') g x v = fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
    intro E' _ _ g hg v
    rw [hg.mfderiv]
    simp [writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ]
    rfl
  have hFm : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := (hf x).mdifferentiableAt (by simp)
  have hLm : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
      (D.leftCoord q hq ε) x :=
    (hLsm.contMDiffAt (hOL.mem_nhds hxO.1)).mdifferentiableAt (by simp)
  have hRm : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D.rightCoord p hp ε) x :=
    (hRsm.contMDiffAt (hOR.mem_nhds hxO.2)).mdifferentiableAt (by simp)
  have hT2 : ∀ r : EuclideanSpace ℝ (Fin (D.chart p hp).k), ∃ v : Fin n → ℝ,
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v = 0 ∧
      fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) v = 0 ∧
      fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x) v = r := by
    intro r
    have hsp : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        ((D.chart q hq).sphereParam ε) w :=
      contMDiffAt_iff_contDiffAt.2 ((D.chart q hq).contDiffAt_sphereParam ε hw0')
    have hχq : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ (D.chart q hq).χ
        ((D.chart q hq).sphereParam ε w) :=
      (D.chart q hq).contMDiffAt_chart
        ((D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq hw0'))
    have hfl1 : ContMDiffAt I I ∞ (D.flow (f q - ε - c))
        ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)) := (D.contMDiff_flow _).contMDiffAt
    have c1 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞
        (fun u => (D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) w := hχq.comp w hsp
    have hP : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞
        (fun u => D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u))) w :=
      hfl1.comp w c1
    have hfl2 : ContMDiffAt I I ∞ (D.flow (c - (f p + ε))) x := (D.contMDiff_flow _).contMDiffAt
    have hland' : D.landing p hq ε c ε w ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      (D.chart p hp).image_lt_subset_image_ball (D.chart p hp).normalFormRadius_lt_chartBallRadius.le ⟨Y, hYR, hYland⟩
    have hsymm : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ (D.chart p hp).χ.symm
        (D.flow (c - (f p + ε)) x) := (D.chart p hp).contMDiffAt_symm hland'
    have c3 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞
        (fun u => D.flow (c - (f p + ε))
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) w :=
      hfl2.comp w hP
    have c4 : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun u => (D.chart p hp).χ.symm (D.landing p hq ε c ε u)) w := hsymm.comp w c3
    have hYd : DifferentiableAt ℝ (fun u => (D.chart p hp).χ.symm (D.landing p hq ε c ε u)) w :=
      (contMDiffAt_iff_contDiffAt.1 c4).differentiableAt (by simp)
    have hNd : DifferentiableAt ℝ
        (fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))) w :=
      (Morse.Strip.Foundations.negPartL (D.chart p hp).hk).differentiableAt.comp w hYd
    have hsd : DifferentiableAt ℝ
        (fun u => ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))‖) w :=
      DifferentiableAt.norm ℝ ((Morse.Strip.Foundations.posPartL (D.chart p hp).hk).differentiableAt.comp w hYd)
        (by change posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w)) ≠ 0
            rw [hYsymm]; exact hYv)
    have hSeq : D.sardMap p hq ε c ε hp =
        (fun u => ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))‖) •
        (fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))) := by
      funext u; rfl
    have hdS := fderiv_smul hsd hNd
    rw [← hSeq] at hdS
    have hN0 : negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w)) = 0 := by
      rw [hYsymm]; exact hYu
    simp only [hN0, ContinuousLinearMap.smulRight_zero, add_zero] at hdS
    have hs0 : ‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w))‖ ≠ 0 := by
      rw [hYsymm]; exact norm_ne_zero_iff.2 hYv
    obtain ⟨u', hu'⟩ := htr w ⟨hw0, ⟨Y, hYR, hYland⟩⟩ hSw
      (‖posPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε w))‖ • r)
    rw [hdS, smul_apply] at hu'
    have hNu : fderiv ℝ
        (fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u))) w u'
          = r := smul_right_injective _ hs0 hu'
    have hPcd : DifferentiableAt ℝ (fun u => extChartAt I x
        (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) w :=
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (x := x)).comp w hP)).differentiableAt
        (by simp)
    have hev : ∀ᶠ u in 𝓝 w, u ≠ 0 ∧
        D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)) ∈
          (extChartAt I x).source :=
      Filter.Eventually.and (isOpen_ne.mem_nhds hw0')
        (hP.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
          (mem_extChartAt_source x)))
    refine ⟨fderiv ℝ (fun u => extChartAt I x
        (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) w u', ?_, ?_, ?_⟩
    · have h1 : (f ∘ (extChartAt I x).symm) ∘ (fun u => extChartAt I x
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) =ᶠ[𝓝 w]
          fun _ => c := by
        filter_upwards [hev] with u hu
        simp only [Function.comp_apply, (extChartAt I x).left_inv hu.2]
        exact hfP u hu.1
      have h2 := fderiv_comp w hFcd hPcd
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply] at h2
      have h3 := DFunLike.congr_fun h2 u'
      exact h3.symm
    · have h1 : (D.leftCoord q hq ε ∘ (extChartAt I x).symm) ∘ (fun u => extChartAt I x
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) =ᶠ[𝓝 w]
          fun _ => 0 := by
        filter_upwards [hev] with u hu
        simp only [Function.comp_apply, (extChartAt I x).left_inv hu.2]
        exact hLP u hu.1
      have h2 := fderiv_comp w hLcd hPcd
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply] at h2
      have h3 := DFunLike.congr_fun h2 u'
      exact h3.symm
    · have h1 : (D.rightCoord p hp ε ∘ (extChartAt I x).symm) ∘ (fun u => extChartAt I x
          (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε u)))) =ᶠ[𝓝 w]
          fun u => negPart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c ε u)) := by
        filter_upwards [hev] with u hu
        simp only [Function.comp_apply, (extChartAt I x).left_inv hu.2]
        exact hRP u hu.1
      have h2 := fderiv_comp w hRcd hPcd
      rw [h1.fderiv_eq] at h2
      have h3 := DFunLike.congr_fun h2 u'
      rw [← hNu, h3]
      rfl
  have hAj : ∀ (v : Fin n → ℝ) (j : Fin n),
      fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) v j =
        if h : (j : ℕ) < (D.chart p hp).k then
          fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x) v ⟨j, h⟩
        else if h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k then
          fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) v
            ⟨(j : ℕ) - (D.chart p hp).k, h'⟩
        else fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
    intro v j
    have hj := (hasFDerivAt_pi'.1 hΨcd.hasFDerivAt) j
    by_cases h : (j : ℕ) < (D.chart p hp).k
    · simp only [h, ↓reduceDIte]
      have hj' : HasFDerivAt (fun z => (Ψ ∘ (extChartAt I x).symm) z j)
          ((EuclideanSpace.proj (𝕜 := ℝ) (⟨j, h⟩ : Fin (D.chart p hp).k)).comp
            (fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x)))
          (extChartAt I x x) := by
        refine ((EuclideanSpace.proj (𝕜 := ℝ) (⟨j, h⟩ : Fin (D.chart p hp).k)).hasFDerivAt.comp
          (extChartAt I x x) hRcd.hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => ?_)
        simp only [Function.comp_apply, hΨ, h, ↓reduceDIte]
        rfl
      have := DFunLike.congr_fun (hj.unique hj') v
      simpa using this
    · simp only [h, ↓reduceDIte]
      by_cases h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k
      · simp only [h', ↓reduceDIte]
        have hj' : HasFDerivAt (fun z => (Ψ ∘ (extChartAt I x).symm) z j)
            ((EuclideanSpace.proj (𝕜 := ℝ)
              (⟨(j : ℕ) - (D.chart p hp).k, h'⟩ : Fin (n - (D.chart q hq).k))).comp
              (fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x)))
            (extChartAt I x x) := by
          refine ((EuclideanSpace.proj (𝕜 := ℝ)
            (⟨(j : ℕ) - (D.chart p hp).k, h'⟩ : Fin (n - (D.chart q hq).k))).hasFDerivAt.comp
            (extChartAt I x x) hLcd.hasFDerivAt).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => ?_)
          simp only [Function.comp_apply, hΨ, h, h', ↓reduceDIte]
          rfl
        have := DFunLike.congr_fun (hj.unique hj') v
        simpa using this
      · simp only [h', ↓reduceDIte]
        have hj' : HasFDerivAt (fun z => (Ψ ∘ (extChartAt I x).symm) z j)
            (fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) (extChartAt I x x) := by
          refine (hFcd.hasFDerivAt.sub_const c).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z => ?_)
          simp only [Function.comp_apply, hΨ, h, h', ↓reduceDIte]
        have := DFunLike.congr_fun (hj.unique hj') v
        simpa using this
  have hsurj : Function.Surjective (fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
    intro t
    obtain ⟨hdF0, hLsurj⟩ := hLd x hxL
    have hv0 : ∃ v0 : Fin n → ℝ, fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v0 ≠ 0 := by
      by_contra hcon
      apply hdF0
      ext1 v
      rw [hmf ℝ f hFm v]
      by_contra h'
      exact hcon ⟨v, h'⟩
    obtain ⟨v0, hv0⟩ := hv0
    have hLsurj' : ∀ l : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)), ∃ v : Fin n → ℝ,
        fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v = 0 ∧
        fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) v = l := by
      intro l
      obtain ⟨v, h1, h2⟩ := hLsurj l
      rw [hmf ℝ f hFm v] at h1
      rw [hmf _ _ hLm v] at h2
      exact ⟨v, h1, h2⟩
    set Fd := fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) with hFd
    set Ld := fderiv ℝ (D.leftCoord q hq ε ∘ (extChartAt I x).symm) (extChartAt I x x) with hLd'
    set Rd := fderiv ℝ (D.rightCoord p hp ε ∘ (extChartAt I x).symm) (extChartAt I x x) with hRd'
    have hv0' : Fd ((Fd v0)⁻¹ • v0) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv0]
    obtain ⟨v2, hv2F, hv2L⟩ := hLsurj' (WithLp.toLp 2 (fun i : Fin (n - (D.chart q hq).k) =>
        t ⟨(D.chart p hp).k + i, by have := i.isLt; omega⟩) -
      t ⟨n - 1, by omega⟩ • Ld ((Fd v0)⁻¹ • v0))
    obtain ⟨v3, hv3F, hv3L, hv3R⟩ := hT2 (WithLp.toLp 2 (fun i : Fin (D.chart p hp).k =>
        t ⟨i, by have := i.isLt; omega⟩) - Rd (t ⟨n - 1, by omega⟩ • ((Fd v0)⁻¹ • v0) + v2))
    refine ⟨t ⟨n - 1, by omega⟩ • ((Fd v0)⁻¹ • v0) + v2 + v3, ?_⟩
    funext j
    rw [hAj]
    by_cases h : (j : ℕ) < (D.chart p hp).k
    · simp only [h, ↓reduceDIte]
      rw [map_add, hv3R]
      simp
    · simp only [h, ↓reduceDIte]
      by_cases h' : (j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k
      · simp only [h', ↓reduceDIte]
        rw [map_add, hv3L, map_add, hv2L, map_smul]
        simp only [add_zero, add_sub_cancel]
        show t _ = t j
        congr 1
        ext
        simp only
        omega
      · simp only [h', ↓reduceDIte]
        rw [map_add, hv3F, map_add, hv2F, map_smul, hv0']
        simp only [add_zero, smul_eq_mul, mul_one]
        congr 1
        ext
        simp only
        omega
  have hinj : Function.Injective (fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x)) :=
    LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).2 hsurj
  obtain ⟨Aeq, hAeq⟩ : ∃ Aeq : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      (Aeq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    ⟨(LinearEquiv.ofBijective ((fderiv ℝ (Ψ ∘ (extChartAt I x).symm) (extChartAt I x x) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
        ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext1 v; rfl⟩
  have hstrict : HasStrictFDerivAt (Ψ ∘ (extChartAt I x).symm)
      (Aeq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (extChartAt I x x) := by
    rw [hAeq]; exact (hΨc.contDiffAt hnx₀).hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨h, hcoe, hx₀h⟩ : ∃ h : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      (h : (Fin n → ℝ) → (Fin n → ℝ)) = Ψ ∘ (extChartAt I x).symm ∧
        extChartAt I x x ∈ h.source :=
    ⟨_, hstrict.toOpenPartialHomeomorph_coe, hstrict.mem_toOpenPartialHomeomorph_source⟩
  have hΨx : Ψ x = 0 := by
    funext j
    rw [hΨ]
    split_ifs
    · rw [hxR'.1]; rfl
    · rw [hxL'.1]; rfl
    · rw [hfx, sub_self]; rfl
  have hh0 : h (extChartAt I x x) = 0 := by
    rw [hcoe]
    change Ψ ((extChartAt I x).symm (extChartAt I x x)) = 0
    rw [extChartAt_to_inv]; exact hΨx
  have hW : IsOpen (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
      fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}) :=
    (hΨc.continuousOn_fderiv_of_isOpen hS0 (by simp)).isOpen_inter_preimage hS0 Units.isOpen
  have hx₀W : extChartAt I x x ∈ ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
      fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u} :=
    ⟨hx₀S, by rw [mem_preimage, ← hAeq]; exact ⟨Aeq.toUnit, rfl⟩⟩
  obtain ⟨ιL, hιL⟩ : ∃ ιL : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ),
      ∀ y (j : Fin n), ιL y j = coordN y j :=
    ⟨ContinuousLinearMap.pi fun j : Fin n => if h : (j : ℕ) < n - 1 then
      ContinuousLinearMap.proj (⟨j, h⟩ : Fin (n - 1)) else 0, fun y j => by
        unfold coordN
        by_cases h : (j : ℕ) < n - 1
        · simp [h]
        · simp [h]⟩
  obtain ⟨π, hπc, hπ⟩ : ∃ π : (Fin n → ℝ) → (Fin (n - 1) → ℝ), Continuous π ∧
      ∀ z (i : Fin (n - 1)), π z i = z ⟨i, by omega⟩ :=
    ⟨fun z i => z ⟨i, by omega⟩, by fun_prop, fun _ _ => rfl⟩
  have hπι : ∀ y, π (ιL y) = y := by
    intro y; funext i
    rw [hπ, hιL]
    unfold coordN
    simp [i.isLt]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin (n - 1) → ℝ) → M,
      φ = fun y => (extChartAt I x).symm (h.symm (ιL y)) := ⟨_, rfl⟩
  have hU1 : IsOpen (ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}))) :=
    (h.continuousOn_symm.isOpen_inter_preimage h.open_target hW).preimage ιL.continuous
  have hΨφ : ∀ y ∈ ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u})), Ψ (φ y) = ιL y := by
    intro y hy
    have := h.right_inv hy.1
    rw [hcoe] at this
    rw [hφ]
    exact this
  have hsymmcd : ∀ a ∈ h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}), ContDiffAt ℝ ∞ h.symm a := by
    rintro a ⟨ha, haW⟩
    obtain ⟨u, hu⟩ := haW.2
    have hcd : ContDiffAt ℝ ∞ (Ψ ∘ (extChartAt I x).symm) (h.symm a) :=
      hΨc.contDiffAt (hS0.mem_nhds haW.1)
    refine h.contDiffAt_symm ha (f₀' := ContinuousLinearEquiv.unitsEquiv ℝ _ u) ?_ ?_
    · rw [hcoe]
      change HasFDerivAt (Ψ ∘ (extChartAt I x).symm) (u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) _
      rw [hu]
      exact (hcd.differentiableAt (by simp)).hasFDerivAt
    · rw [hcoe]; exact hcd
  have hφsm1 : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ φ (ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}))) := by
    rw [hφ]
    have h1 : ContDiffOn ℝ ∞ (fun y => h.symm (ιL y)) (ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
        (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
          fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u}))) := fun y hy =>
      ((hsymmcd _ hy).comp y ιL.contDiff.contDiffAt).contDiffWithinAt
    exact (contMDiffOn_extChartAt_symm x).comp (contMDiffOn_iff_contDiffOn.2 h1)
      (fun y hy => hy.2.1.1)
  have hBq : IsOpen ((D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq}) :=
    (D.chart q hq).isOpen_image_of_lt (D.rm_lt_R' q hq).le
  have hBp : IsOpen ((D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp}) :=
    (D.chart p hp).isOpen_image_of_lt (D.rm_lt_R' p hp).le
  set U1 := ιL ⁻¹' (h.target ∩ h.symm ⁻¹'
      (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (OL ∩ OR)) ∩
        fderiv ℝ (Ψ ∘ (extChartAt I x).symm) ⁻¹' {u | IsUnit u})) with hU1def
  have hUo : IsOpen ((U1 ∩ φ ⁻¹' (D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq}))) ∩
      φ ⁻¹' (D.flow (c - (f p + ε)) ⁻¹' ((D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp}))) :=
    (hφsm1.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hφsm1.continuousOn.isOpen_inter_preimage hU1 (hBq.preimage (D.continuous_flow _)))
      (hBp.preimage (D.continuous_flow _))
  have hφ0 : φ 0 = x := by
    rw [hφ]
    simp only [map_zero]
    rw [← hh0, h.left_inv hx₀h, extChartAt_to_inv]
  have h0U1 : (0 : Fin (n - 1) → ℝ) ∈ U1 := by
    refine ⟨?_, ?_⟩
    · rw [map_zero, ← hh0]; exact h.map_source hx₀h
    · rw [mem_preimage, map_zero, ← hh0, h.left_inv hx₀h]; exact hx₀W
  have hlevel : ∀ y ∈ U1, f (φ y) = c := by
    intro y hy
    have e1 := congrFun (hΨφ y hy) ⟨n - 1, by omega⟩
    rw [hΨ, hιL] at e1
    have h1 : ¬ (n - 1 < (D.chart p hp).k) := by omega
    have h2 : ¬ (n - 1 - (D.chart p hp).k < n - (D.chart q hq).k) := by omega
    simp only [h1, h2, ↓reduceDIte] at e1
    have h3 : coordN y (n - 1) = 0 := by unfold coordN; simp
    rw [h3] at e1
    linarith only [e1]
  have hcoordR : ∀ y ∈ U1, ∀ i : Fin (D.chart p hp).k,
      D.rightCoord p hp ε (φ y) i = coordN y i := by
    intro y hy i
    have e1 := congrFun (hΨφ y hy) ⟨i, by have := i.isLt; omega⟩
    rw [hΨ, hιL] at e1
    have h1 : (i : ℕ) < (D.chart p hp).k := i.isLt
    simp only [h1, ↓reduceDIte] at e1
    exact e1
  have hcoordL : ∀ y ∈ U1, ∀ i : Fin (n - (D.chart q hq).k),
      D.leftCoord q hq ε (φ y) i = coordN y (ℓ + i) := by
    intro y hy i
    have e1 := congrFun (hΨφ y hy) ⟨ℓ + i, by have := i.isLt; omega⟩
    rw [hΨ, hιL] at e1
    have h1 : ¬ (ℓ + (i : ℕ) < (D.chart p hp).k) := by omega
    have h2 : ℓ + (i : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k := by
      have := i.isLt; omega
    simp only [h1, h2, ↓reduceDIte] at e1
    rw [← e1]
    have h3 : (⟨ℓ + (i : ℕ) - (D.chart p hp).k, h2⟩ : Fin (n - (D.chart q hq).k)) = i :=
      Fin.ext (by simp only; omega)
    rw [h3]
  have hUU1 : (U1 ∩ φ ⁻¹' (D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq}))) ∩
      φ ⁻¹' (D.flow (c - (f p + ε)) ⁻¹' ((D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp})) ⊆
      U1 := inter_subset_left.trans inter_subset_left
  have himm : ∀ y ∈ U1, Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y) := by
    intro y hy
    have hφm : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y :=
      (hφsm1.contMDiffAt (hU1.mem_nhds hy)).mdifferentiableAt (by simp)
    have hφO : φ y ∈ OL ∩ OR := by rw [hφ]; exact hy.2.1.2
    have hΨm : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) Ψ (φ y) :=
      (hΨsm.contMDiffAt ((hOL.inter hOR).mem_nhds hφO)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp y hΨm hφm
    have hev : (Ψ ∘ φ) =ᶠ[𝓝 y] ιL :=
      Filter.eventually_of_mem (hU1.mem_nhds hy) fun y' hy' => hΨφ y' hy'
    have h2 := hev.mfderiv_eq (I := 𝓘(ℝ, Fin (n - 1) → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ))
    have h3 : mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, Fin n → ℝ) ιL y = ιL := by
      rw [mfderiv_eq_fderiv]; exact ιL.fderiv
    have hkey : ∀ v, mfderiv I 𝓘(ℝ, Fin n → ℝ) Ψ (φ y)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y v) = ιL v := by
      intro v
      rw [← ContinuousLinearMap.comp_apply, ← hcomp, h2, h3]
      rfl
    intro v₁ v₂ hv
    have := hkey v₁
    rw [hv, hkey v₂] at this
    rw [← hπι v₁, ← hπι v₂, this]
  refine ⟨_, φ,
    { isOpen_U := hUo
      zero_mem := ⟨⟨h0U1, by rw [mem_preimage, hφ0]; exact hxL'.2⟩,
        by rw [mem_preimage, hφ0]; exact hxR'.2⟩
      smooth := hφsm1.mono hUU1
      immersion := fun y hy => himm y (hUU1 hy)
      inj := ?_
      level := fun y hy => hlevel y (hUU1 hy)
      center := hφ0
      coordR := fun y hy => hcoordR y (hUU1 hy)
      coordL := fun y hy => hcoordL y (hUU1 hy)
      memL := ?_
      memR := ?_
      open_image := ?_ }⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [← hπι y₁, ← hπι y₂, ← hΨφ y₁ (hUU1 hy₁), ← hΨφ y₂ (hUU1 hy₂), heq]
  · intro y hy
    rw [mem_leftSphere_iff_coord hf D hq hε (by linarith) hac hc₂.le hUL (hlevel y (hUU1 hy))]
    constructor
    · rintro ⟨h0, -⟩ j hj
      by_cases hjn : j < n - 1
      · have e1 := hcoordL y (hUU1 hy) ⟨j - ℓ, by omega⟩
        rw [h0] at e1
        simp only at e1
        rw [show j = ℓ + (j - ℓ) by omega, ← e1]
        rfl
      · unfold coordN; simp [hjn]
    · intro hj
      refine ⟨?_, hy.1.2⟩
      refine PiLp.ext fun i => ?_
      rw [show (D.leftCoord q hq ε (φ y)).ofLp i = D.leftCoord q hq ε (φ y) i from rfl,
        hcoordL y (hUU1 hy) i, hj _ (by omega)]
      rfl
  · intro y hy
    rw [mem_rightSphere_iff_coord hf D hp hε (by linarith) hc₁.le hcb hUR (hlevel y (hUU1 hy))]
    constructor
    · rintro ⟨h0, -⟩ j hj
      have e1 := hcoordR y (hUU1 hy) ⟨j, by omega⟩
      rw [h0] at e1
      simp only at e1
      rw [← e1]
      rfl
    · intro hj
      refine ⟨?_, hy.2⟩
      refine PiLp.ext fun i => ?_
      rw [show (D.rightCoord p hp ε (φ y)).ofLp i = D.rightCoord p hp ε (φ y) i from rfl,
        hcoordR y (hUU1 hy) i, hj _ (by omega)]
      rfl
  · intro V hVU hV
    refine ⟨(extChartAt I x).source ∩ (extChartAt I x) ⁻¹' (h.source ∩ h ⁻¹' (π ⁻¹' V)),
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        (h.continuousOn.isOpen_inter_preimage h.open_source (hV.preimage hπc)), ?_⟩
    ext z
    constructor
    · rintro ⟨y, hyV, rfl⟩
      have hy1 := hUU1 (hVU hyV)
      have ht : h.symm (ιL y) ∈ (extChartAt I x).target := hy1.2.1.1
      have hez : extChartAt I x (φ y) = h.symm (ιL y) := by
        rw [hφ]; exact (extChartAt I x).right_inv ht
      refine ⟨⟨by rw [hφ]; exact (extChartAt I x).map_target ht, ?_, ?_⟩, hlevel y hy1⟩
      · rw [hez]; exact h.map_target hy1.1
      · rw [hez]
        change π (h (h.symm (ιL y))) ∈ V
        rw [h.right_inv hy1.1, hπι]
        exact hyV
    · rintro ⟨⟨hzs, hzh, hzV⟩, hzc⟩
      refine ⟨π (h (extChartAt I x z)), hzV, ?_⟩
      have hhz : h (extChartAt I x z) = Ψ z := by
        rw [hcoe]
        change Ψ ((extChartAt I x).symm (extChartAt I x z)) = Ψ z
        rw [(extChartAt I x).left_inv hzs]
      have hιeq : ιL (π (h (extChartAt I x z))) = h (extChartAt I x z) := by
        funext j
        rw [hιL]
        by_cases hj : (j : ℕ) < n - 1
        · unfold coordN
          simp only [hj, ↓reduceDIte, hπ]
        · unfold coordN
          simp only [hj, ↓reduceDIte]
          rw [hhz, hΨ]
          have h1 : ¬ ((j : ℕ) < (D.chart p hp).k) := by omega
          have h2 : ¬ ((j : ℕ) - (D.chart p hp).k < n - (D.chart q hq).k) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have : f z = c := hzc
          rw [this, sub_self]
      rw [hφ]
      change (extChartAt I x).symm (h.symm (ιL (π (h (extChartAt I x z))))) = z
      rw [hιeq, h.left_inv hzh, (extChartAt I x).left_inv hzs]

end GradientLikeStrip

end DifferentialGeometry.Topology
end
