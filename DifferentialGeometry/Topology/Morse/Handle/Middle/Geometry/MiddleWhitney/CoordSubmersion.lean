module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Configuration.MiddleSard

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

theorem leftCoord_submersion (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {q : M} (hq : q ∈ crit) {ε c : ℝ} (hε : 0 < ε) (hrm : 2 * ε < D.rm q hq ^ 2) (hac : a ≤ c)
    (hc : c ≤ f q - ε) (hU : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx) :
    ∃ O : Set M, IsOpen O ∧ D.leftSphere q hq ε c ⊆ O ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) ∞
        (D.leftCoord q hq ε) O ∧
      ∀ z ∈ D.leftSphere q hq ε c, mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0 ∧
        ∀ w : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)), ∃ v : TangentSpace I z,
          mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z v =
            w := by
  classical
  set d := D.chart q hq with hd
  set c₀ : ℝ := f q - ε with hc₀
  have hRpos : 0 < d.R := d.R_pos
  have hrmR : D.rm q hq ≤ d.R := (D.hrm q hq).2
  have hrmpos : 0 < D.rm q hq := D.rm_pos q hq
  have hεR : 2 * ε ≤ d.R ^ 2 := by nlinarith
  have hq0 : q ∈ d.χ '' Metric.ball 0 d.R' := ⟨0, d.zero_mem_ball, d.hχ0⟩
  have hfq : f q ∈ Ioo a b := D.inStrip q hq hq0
  have hc₀b : c₀ ≤ b := by rw [hc₀]; linarith [hfq.2]
  have hcab : c ∈ Icc a b := ⟨hac, by linarith⟩
  have htrans := (flow_level_transport (D := D) hf (c' := c) (c := c₀) hac hc hc₀b hU).1
  have hlevel : ∀ z ∈ D.leftSphere q hq ε c, f z = c := by
    intro z hz
    have h := D.leftSphere_subset_level hf q hq hεR hcab (by
      rw [uIcc_of_ge hc]
      exact hU) hz
    simpa using h
  set O : Set M := D.π c₀ ⁻¹' (d.χ '' Metric.ball 0 d.R') with hO
  have hOopen : IsOpen O := d.isOpen_image_ball.preimage (D.continuous_π hf c₀)
  have hSO : D.leftSphere q hq ε c ⊆ O := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := (D.mem_leftSphere_iff q hq ε c).1 hz
    change D.flow (f z - c₀) z ∈ d.χ '' Metric.ball 0 d.R'
    rw [hlevel z hz]
    exact ⟨y, d.mem_ball_of_le (d.morseNorm_le_R_of_mem_leftModelSphere hεR hy), hyz⟩
  have hsmooth : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k))) ∞
      (D.leftCoord q hq ε) O := by
    have h1 : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ (fun z => d.χ.symm (D.π c₀ z)) O :=
      d.hχsymm.comp (D.contMDiff_π hf c₀).contMDiffOn (fun z hz => hz)
    exact ((Morse.Strip.Foundations.posPartL d.hk).contMDiff.comp_contMDiffOn h1 :)
  refine ⟨O, hOopen, hSO, hsmooth, fun z hz => ⟨?_, fun w => ?_⟩⟩
  · have hfz := hlevel z hz
    have hunit := D.unit z (by rw [mem_preimage, hfz]; exact hcab)
      (fun p hp => hU z (by rw [hfz]; exact ⟨le_rfl, hc⟩) p hp)
    intro h0
    rw [h0] at hunit
    simp at hunit
  · obtain ⟨ŷ, hŷ, hŷz⟩ := (D.mem_leftSphere_iff q hq ε c).1 hz
    set u : EuclideanSpace ℝ (Fin d.k) := negPart d.hk ŷ with hu
    have hu2 : ‖u‖ ^ 2 = 2 * ε := hŷ.2
    have hŷpos : posPart d.hk ŷ = 0 := hŷ.1
    set lam : ℝ → ℝ := fun s => Real.sqrt (1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε)) with hlam
    have hlam_arg : ∀ s : ℝ, 0 < 1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε) := fun s => by positivity
    set σ : ℝ → (Fin n → ℝ) := fun s => Morse.Strip.Foundations.recombineL d.hk (lam s • u, s • w) with hσ
    have hσrec : ∀ s, σ s = recombine d.hk (lam s • u) (s • w) := fun s =>
      Morse.Strip.Foundations.recombineL_apply d.hk _ _
    have hσ0 : σ 0 = ŷ := by
      rw [hσrec]
      have hl0 : lam 0 = 1 := by simp [hlam]
      rw [hl0, one_smul, zero_smul, ← hŷpos, hu]
      exact DifferentialGeometry.Topology.Morse.Attachment.ModelCell.recombine_decompose d.hk ŷ
    have hσc : Continuous σ := by
      have hl : Continuous lam := by
        rw [hlam]; fun_prop
      exact (Morse.Strip.Foundations.recombineL d.hk).continuous.comp ((hl.smul continuous_const).prodMk
        (continuous_id.smul continuous_const))
    have hσd : DifferentiableAt ℝ σ 0 := by
      have hl : DifferentiableAt ℝ lam 0 :=
        (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => 1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε)) 0).sqrt
          (hlam_arg 0).ne'
      exact (Morse.Strip.Foundations.recombineL d.hk).differentiableAt.comp 0 ((hl.smul_const u).prodMk
        (differentiableAt_id.smul_const w))
    have hŷR : morseNorm n ŷ < d.R := by
      refine lt_of_pow_lt_pow_left₀ 2 hRpos.le ?_
      rw [d.morseNorm_sq_of_mem_leftModelSphere hŷ]
      nlinarith
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), morseNorm n (σ s) < d.R :=
      hσc.continuousAt.preimage_mem_nhds ((isOpen_morseNorm_lt _).mem_nhds (by
        change morseNorm n (σ 0) < d.R
        rw [hσ0]; exact hŷR))
    have hlevσ : ∀ s, morseNorm n (σ s) < d.R → f (d.χ (σ s)) = c₀ := by
      intro s hs
      rw [d.hnorm _ hs.le,
        DifferentialGeometry.Topology.Morse.Attachment.ModelCell.morseNormalForm_split, hσrec, Morse.Attachment.ModelCell.posPart_recombine,
        Morse.Attachment.ModelCell.negPart_recombine, norm_smul, norm_smul, mul_pow, mul_pow, hu2]
      have hl2 : ‖lam s‖ ^ 2 = 1 + s ^ 2 * ‖w‖ ^ 2 / (2 * ε) := by
        rw [Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (hlam_arg s).le
      have hs2 : ‖s‖ ^ 2 = s ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hl2, hs2, hc₀]
      field_simp
      ring
    set β : ℝ → M := fun s => D.flow (c₀ - c) (d.χ (σ s)) with hβ
    have hβ0 : β 0 = z := by
      change D.flow (c₀ - c) (d.χ (σ 0)) = z
      rw [hσ0, hŷz, flow_flow, show c - (f q - ε) + (c₀ - c) = 0 by rw [hc₀]; ring, flow_zero]
    have hfβ : ∀ᶠ s in 𝓝 (0 : ℝ), f (β s) = c := by
      filter_upwards [hev] with s hs
      exact (htrans _ (hlevσ s hs)).1
    have hLβ : ∀ᶠ s in 𝓝 (0 : ℝ), D.leftCoord q hq ε (β s) = s • w := by
      filter_upwards [hev] with s hs
      have h1 : f (β s) = c := (htrans _ (hlevσ s hs)).1
      change posPart d.hk (d.χ.symm (D.flow (f (β s) - (f q - ε)) (β s))) = s • w
      rw [h1]
      change posPart d.hk (d.χ.symm (D.flow (c - (f q - ε)) (D.flow (c₀ - c) (d.χ (σ s))))) = s • w
      rw [flow_flow, show c₀ - c + (c - (f q - ε)) = 0 by rw [hc₀]; ring, flow_zero,
        d.χ.left_inv (d.hsrc _ hs.le), hσrec, Morse.Attachment.ModelCell.posPart_recombine]
    have hŷball : ŷ ∈ Metric.ball (0 : Fin n → ℝ) d.R' := d.mem_ball_of_le hŷR.le
    have hβd : MDifferentiableAt 𝓘(ℝ, ℝ) I β 0 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) σ 0 :=
        mdifferentiableAt_iff_differentiableAt.2 hσd
      have h2 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I d.χ (σ 0) := by
        rw [hσ0]
        exact (d.hχ.contMDiffAt (Metric.isOpen_ball.mem_nhds hŷball)).mdifferentiableAt
          (by simp)
      have h3 : MDifferentiableAt I I (D.flow (c₀ - c)) (d.χ (σ 0)) :=
        (D.contMDiff_flow _ _).mdifferentiableAt (by simp)
      exact h3.comp 0 (h2.comp 0 h1)
    have hLd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
        (D.leftCoord q hq ε) (β 0) := by
      rw [hβ0]
      exact (hsmooth.contMDiffAt (hOopen.mem_nhds (hSO hz))).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (β 0) := (hf _).mdifferentiableAt (by simp)
    have hA : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ β) 0
        ((mfderiv I 𝓘(ℝ, ℝ) f (β 0)).comp (mfderiv 𝓘(ℝ, ℝ) I β 0)) :=
      hfd.hasMFDerivAt.comp 0 hβd.hasMFDerivAt
    have hA' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ β) 0 0 := by
      have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => c) 0 0 :=
        hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_const c 0)
      exact h0.congr_of_eventuallyEq hfβ
    have hB : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
        (D.leftCoord q hq ε ∘ β) 0
        ((mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k))) (D.leftCoord q hq ε) (β 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) I β 0)) :=
      hLd.hasMFDerivAt.comp 0 hβd.hasMFDerivAt
    have hB' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
        (D.leftCoord q hq ε ∘ β) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
      have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k)))
          (fun s : ℝ => s • w) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).smul_const w)
      exact h0.congr_of_eventuallyEq hLβ
    have eA := hA.mfderiv.symm.trans hA'.mfderiv
    have eB := hB.mfderiv.symm.trans hB'.mfderiv
    have key : mfderiv I 𝓘(ℝ, ℝ) f (β 0) (mfderiv 𝓘(ℝ, ℝ) I β 0 1) = 0 ∧
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - d.k))) (D.leftCoord q hq ε) (β 0)
          (mfderiv 𝓘(ℝ, ℝ) I β 0 1) = w := by
      constructor
      · have := congrArg (fun L => L 1) eA
        simpa using this
      · have := congrArg (fun L => L 1) eB
        simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at this
        rw [this]
        exact one_smul ℝ w
    rw [hβ0] at key
    exact ⟨_, key⟩

theorem rightCoord_submersion (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p : M} (hp : p ∈ crit) {ε c : ℝ} (hε : 0 < ε) (hrm : 2 * ε < D.rm p hp ^ 2)
    (hc : f p + ε ≤ c) (hcb : c ≤ b)
    (hU : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx) :
    ∃ O : Set M, IsOpen O ∧ D.rightSphere p hp ε c ⊆ O ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) ∞ (D.rightCoord p hp ε) O ∧
      ∀ z ∈ D.rightSphere p hp ε c, mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0 ∧
        ∀ w : EuclideanSpace ℝ (Fin (D.chart p hp).k), ∃ v : TangentSpace I z,
          mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z v = w := by
  have hpstrip : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hrmR : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hrm0 : 0 < D.rm p hp := D.rm_pos p hp
  have htr := D.flow_level_transport hf (c' := f p + ε) (c := c) (by linarith [hpstrip.1]) hc hcb hU
  set Φ : M → M := fun z => D.flow (f z - (f p + ε)) z with hΦ
  have hΦs : ContMDiff I I ∞ Φ :=
    D.contMDiff_flow_joint.comp ((hf.sub contMDiff_const).prodMk contMDiff_id)
  set B : Set M := (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' with hB
  have hBo : IsOpen B := (D.chart p hp).isOpen_image_ball
  have hsph : ∀ z ∈ D.rightSphere p hp ε c, ∃ w₀ ∈ (D.chart p hp).rightModelSphere ε,
      morseNorm n w₀ < D.rm p hp ∧ f z = c ∧ Φ z = (D.chart p hp).χ w₀ ∧
      D.flow (f p + ε - c) ((D.chart p hp).χ w₀) = z := by
    rintro z ⟨x, ⟨w₀, hw₀, rfl⟩, rfl⟩
    have hlt : morseNorm n w₀ < D.rm p hp := by
      apply lt_of_pow_lt_pow_left₀ 2 hrm0.le
      rw [(D.chart p hp).morseNorm_sq_of_mem_rightModelSphere hw₀]
      exact hrm
    have hfw : f ((D.chart p hp).χ w₀) = f p + ε := by
      rw [(D.chart p hp).hnorm w₀ (hlt.le.trans hrmR)]
      exact (D.chart p hp).nf_of_mem_rightModelSphere hw₀
    have hfz := (htr.2 _ hfw).1
    refine ⟨w₀, hw₀, hlt, hfz, ?_, rfl⟩
    simp only [hΦ]
    rw [hfz, flow_flow, show f p + ε - c + (c - (f p + ε)) = 0 by ring, flow_zero]
  have hGsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) ∞
      (D.rightCoord p hp ε) (Φ ⁻¹' B) := by
    have h1 : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ((D.chart p hp).χ.symm ∘ Φ) (Φ ⁻¹' B) :=
      (D.chart p hp).hχsymm.comp hΦs.contMDiffOn (fun z hz => hz)
    exact (Morse.Strip.Foundations.negPartL (D.chart p hp).hk).contMDiff.comp_contMDiffOn h1
  have hSO : D.rightSphere p hp ε c ⊆ Φ ⁻¹' B := by
    intro z hz
    obtain ⟨w₀, -, hlt, -, hΦz, -⟩ := hsph z hz
    change Φ z ∈ B
    rw [hΦz]
    exact ⟨w₀, mem_ball_of_morseNorm_lt (hlt.trans (D.rm_lt_R' p hp)), rfl⟩
  refine ⟨Φ ⁻¹' B, hBo.preimage hΦs.continuous, hSO, hGsm, ?_⟩
  intro z hz
  obtain ⟨w₀, hw₀, hlt, hfz, hΦz, hxz⟩ := hsph z hz
  constructor
  · have hunit : dfV I f D.V z = -1 := D.dfV_eq_neg_one_of_mem_unitRegion
      ⟨by rw [hfz]; exact ⟨by linarith [hpstrip.1], hcb⟩,
        fun x hx => hU z (by rw [hfz]; exact ⟨hc, le_rfl⟩) x hx⟩
    intro h0
    rw [dfV, h0] at hunit
    simp at hunit
  intro w
  set v₀ := posPart (D.chart p hp).hk w₀ with hv₀
  have hv₀n : ‖v₀‖ ^ 2 = 2 * ε := hw₀.2
  set α : ℝ := ‖w‖ ^ 2 / (2 * ε) with hα
  have hα0 : 0 ≤ α := by positivity
  have hα2 : α * (2 * ε) = ‖w‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hpos : ∀ s : ℝ, 0 < 1 + α * s ^ 2 := fun s => by
    have := mul_nonneg hα0 (sq_nonneg s)
    linarith
  set σ : ℝ → (Fin n → ℝ) := fun s =>
    Morse.Strip.Foundations.recombineL (D.chart p hp).hk (s • w, Real.sqrt (1 + α * s ^ 2) • v₀) with hσ
  have hσ0 : σ 0 = w₀ := by
    simp only [hσ, Morse.Strip.Foundations.recombineL_apply, zero_smul]
    norm_num
    rw [← hw₀.1]
    exact DifferentialGeometry.Topology.Morse.Attachment.ModelCell.recombine_decompose _ w₀
  have hσd : ∀ s, DifferentiableAt ℝ σ s := by
    intro s
    have hq : DifferentiableAt ℝ (fun s : ℝ => 1 + α * s ^ 2) s := by fun_prop
    have hsq : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (1 + α * s ^ 2) • v₀) s :=
      (hq.sqrt (hpos s).ne').smul_const v₀
    have hl : DifferentiableAt ℝ (fun s : ℝ => s • w) s := by fun_prop
    exact (Morse.Strip.Foundations.recombineL (D.chart p hp).hk).differentiableAt.comp s (hl.prodMk hsq)
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), morseNorm n (σ s) < D.rm p hp := by
    have hcont : Continuous (fun s => morseNorm n (σ s)) :=
      continuous_morseNorm.comp (continuous_iff_continuousAt.2 fun s => (hσd s).continuousAt)
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa [hσ0] using hlt)
  have hlevel : ∀ s, morseNorm n (σ s) < D.rm p hp →
      f ((D.chart p hp).χ (σ s)) = f p + ε := by
    intro s hs
    rw [(D.chart p hp).hnorm _ (hs.le.trans hrmR), DifferentialGeometry.Topology.Morse.Attachment.ModelCell.morseNormalForm_split]
    simp only [hσ, Morse.Strip.Foundations.recombineL_apply, Morse.Attachment.ModelCell.negPart_recombine,
      Morse.Attachment.ModelCell.posPart_recombine, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (hpos s).le, hv₀n]
    linear_combination (1 / 2 * s ^ 2) * hα2
  set γ : ℝ → M := fun s => D.flow (f p + ε - c) ((D.chart p hp).χ (σ s)) with hγ
  have hγ0 : γ 0 = z := by simp only [hγ, hσ0]; exact hxz
  have hfγ : ∀ s, morseNorm n (σ s) < D.rm p hp → f (γ s) = c := fun s hs =>
    (htr.2 _ (hlevel s hs)).1
  have hGγ : ∀ s, morseNorm n (σ s) < D.rm p hp → D.rightCoord p hp ε (γ s) = s • w := by
    intro s hs
    have h1 := hfγ s hs
    unfold rightCoord
    rw [h1]
    simp only [hγ]
    rw [flow_flow, show f p + ε - c + (c - (f p + ε)) = 0 by ring, flow_zero,
      (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc _ (hs.le.trans hrmR))]
    simp only [hσ, Morse.Strip.Foundations.recombineL_apply, Morse.Attachment.ModelCell.negPart_recombine]
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := by
    have hχd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I (D.chart p hp).χ (σ 0) := by
      rw [hσ0]
      exact (D.chart p hp).mdifferentiableAt_chart
        (mem_ball_of_morseNorm_lt (hlt.trans (D.rm_lt_R' p hp)))
    exact ((D.contMDiff_flow _).mdifferentiableAt (by simp)).comp 0
      (hχd.comp 0 (hσd 0).mdifferentiableAt)
  have hzO : γ 0 ∈ Φ ⁻¹' B := by rw [hγ0]; exact hSO hz
  rw [← hγ0]
  refine ⟨mfderiv 𝓘(ℝ, ℝ) I γ 0 1, ?_, ?_⟩
  · have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ 0) := (hf (γ 0)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp 0 hfd hγd
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) 0 = 0 := by
      have heq : (f ∘ γ) =ᶠ[𝓝 0] fun _ => c := hev.mono fun s hs => hfγ s hs
      rw [heq.mfderiv_eq, mfderiv_const]
      simp
    have h3 := congrArg (fun L => L 1) (h1.symm.trans h2)
    simpa using h3
  · have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (γ 0) :=
      (hGsm.contMDiffAt ((hBo.preimage hΦs.continuous).mem_nhds hzO)).mdifferentiableAt
        (by simp)
    have h1 := mfderiv_comp 0 hGd hγd
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε ∘ γ) 0 1 = w := by
      have heq : (D.rightCoord p hp ε ∘ γ) =ᶠ[𝓝 0] fun s => s • w :=
        hev.mono fun s hs => hGγ s hs
      have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
          (fun s : ℝ => s • w) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight w) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0:ℝ)).smul_const w)
      rw [(hd.congr_of_eventuallyEq heq).mfderiv]
      exact one_smul ℝ w
    have h3 := DFunLike.congr_fun h1 1
    rw [ContinuousLinearMap.comp_apply] at h3
    exact h3.symm.trans h2

end GradientLikeStrip

end DifferentialGeometry.Topology
end
