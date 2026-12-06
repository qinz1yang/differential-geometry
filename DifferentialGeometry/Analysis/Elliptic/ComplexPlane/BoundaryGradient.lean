module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.InteriorGradient
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Analysis.Normed.Module.Normalize
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple

@[expose] public section
section

open Complex Filter Set InnerProductSpace Metric
open scoped Topology

namespace DifferentialGeometry.Analysis

noncomputable def halfDiskBarrier (R : ℝ) (z : ℂ) : ℝ :=
  R * z.im / ‖(R : ℂ) - z‖ ^ 2 + R * z.im / ‖(R : ℂ) + z‖ ^ 2

theorem halfDiskBarrier_eq_im (R : ℝ) (z : ℂ) :
    halfDiskBarrier R z = ((R : ℂ) / (R - z) - (R : ℂ) / (R + z)).im := by
  simp [halfDiskBarrier, Complex.div_im, Complex.normSq_eq_norm_sq]
  ring

theorem halfDiskBarrier_nonneg {R : ℝ} {z : ℂ} (hR : 0 ≤ R) (hz : 0 ≤ z.im) :
    0 ≤ halfDiskBarrier R z := by
  exact add_nonneg (div_nonneg (mul_nonneg hR hz) (sq_nonneg _))
    (div_nonneg (mul_nonneg hR hz) (sq_nonneg _))

theorem halfDiskBarrier_eq_zero_of_im_eq_zero {R : ℝ} {z : ℂ} (hz : z.im = 0) :
    halfDiskBarrier R z = 0 := by simp [halfDiskBarrier, hz]

theorem harmonicAt_halfDiskBarrier {R : ℝ} {z : ℂ}
    (hm : (R : ℂ) - z ≠ 0) (hp : (R : ℂ) + z ≠ 0) :
    HarmonicAt (halfDiskBarrier R) z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => (R : ℂ) / (R - w) - (R : ℂ) / (R + w)) z :=
    (analyticAt_const.div (analyticAt_const.sub analyticAt_id) hm).sub
      (analyticAt_const.div (analyticAt_const.add analyticAt_id) hp)
  simpa only [← halfDiskBarrier_eq_im] using ha.harmonicAt_im

theorem lowerSemicontinuousOn_halfDiskBarrier {R : ℝ} (hR : 0 ≤ R) :
    LowerSemicontinuousOn (halfDiskBarrier R) {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  by_cases hm : (R : ℂ) - z = 0
  · have hz0 : z.im = 0 := by have hh := congrArg Complex.im hm; simpa using hh
    intro a ha
    rw [halfDiskBarrier_eq_zero_of_im_eq_zero hz0] at ha
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ha.trans_le (halfDiskBarrier_nonneg hR hw)
  by_cases hp : (R : ℂ) + z = 0
  · have hz0 : z.im = 0 := by have hh := congrArg Complex.im hp; simpa using hh
    intro a ha
    rw [halfDiskBarrier_eq_zero_of_im_eq_zero hz0] at ha
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ha.trans_le (halfDiskBarrier_nonneg hR hw)
  exact (harmonicAt_halfDiskBarrier hm hp).1.continuousAt.continuousWithinAt.lowerSemicontinuousWithinAt

theorem halfDiskBarrier_le {R r : ℝ} {z : ℂ}
    (hRr : r < R) (hz : ‖z‖ ≤ r) (hi : 0 ≤ z.im) :
    halfDiskBarrier R z ≤ (2 * R / (R - r) ^ 2) * z.im := by
  have hR : 0 ≤ R := (norm_nonneg z).trans (hz.trans hRr.le)
  have hn : 0 ≤ R * z.im := mul_nonneg hR hi
  have hpos : 0 < R - r := sub_pos.mpr hRr
  have hm : R - r ≤ ‖(R : ℂ) - z‖ := by
    have h := norm_sub_norm_le (R : ℂ) z
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR] at h
    linarith
  have hp : R - r ≤ ‖(R : ℂ) + z‖ := by
    have h := norm_sub_norm_le (R : ℂ) (-z)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, norm_neg,
      sub_neg_eq_add] at h
    linarith
  have hms : (R - r) ^ 2 ≤ ‖(R : ℂ) - z‖ ^ 2 :=
    (sq_le_sq₀ hpos.le (norm_nonneg _)).2 hm
  have hps : (R - r) ^ 2 ≤ ‖(R : ℂ) + z‖ ^ 2 :=
    (sq_le_sq₀ hpos.le (norm_nonneg _)).2 hp
  calc
    halfDiskBarrier R z ≤ R * z.im / (R - r) ^ 2 + R * z.im / (R - r) ^ 2 :=
      add_le_add (div_le_div_of_nonneg_left hn (sq_pos_of_pos hpos) hms)
        (div_le_div_of_nonneg_left hn (sq_pos_of_pos hpos) hps)
    _ = (2 * R / (R - r) ^ 2) * z.im := by ring

theorem halfDiskBarrier_eq_div_im_of_norm_eq {R : ℝ} {z : ℂ}
    (hz : ‖z‖ = R) (hi : 0 < z.im) :
    halfDiskBarrier R z = R / z.im := by
  have hR : 0 < R := hi.trans_le ((Complex.im_le_norm z).trans hz.le)
  have hsq : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
    calc
      _ = Complex.normSq z := by simp [Complex.normSq_apply, sq]
      _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      _ = R ^ 2 := by rw [hz]
  have hm0 : (R : ℂ) - z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hh
    exact hi.ne' hh
  have hp0 : (R : ℂ) + z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.zero_im, zero_add] at hh
    exact hi.ne' hh
  have hm : ‖(R : ℂ) - z‖ ^ 2 = 2 * R * (R - z.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    nlinarith [hsq]
  have hp : ‖(R : ℂ) + z‖ ^ 2 = 2 * R * (R + z.re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
    nlinarith [hsq]
  have hmne : R - z.re ≠ 0 := by
    intro h
    have hh : ‖(R : ℂ) - z‖ ^ 2 = 0 := by rw [hm, h, mul_zero]
    exact hm0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  have hpne : R + z.re ≠ 0 := by
    intro h
    have hh : ‖(R : ℂ) + z‖ ^ 2 = 0 := by rw [hp, h, mul_zero]
    exact hp0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  rw [halfDiskBarrier, hm, hp]
  field_simp
  nlinarith [hsq]

end DifferentialGeometry.Analysis
end

section

open scoped InnerProductSpace

theorem ContDiffAt.le_laplacian_norm_sq_of_norm_laplacian_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) {β : ℝ}
    (hΔ : ‖Laplacian.laplacian f x‖ ≤
      β * (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) :
    2 * (1 - β * ‖f x‖) * (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x) ≤
      Laplacian.laplacian (fun y => ‖f y‖ ^ 2) x := by
  have hi := (abs_le.mp (abs_real_inner_le_norm (f x) (Laplacian.laplacian f x))).1
  have hm := mul_le_mul_of_nonneg_left hΔ (norm_nonneg (f x))
  rw [hf.laplacian_norm_sq]
  nlinarith only [hi, hm]

theorem ContDiffAt.laplacian_norm_sq_nonneg_of_norm_laplacian_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) {β : ℝ}
    (hΔ : ‖Laplacian.laplacian f x‖ ≤
      β * (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x))
    (hsmall : β * ‖f x‖ ≤ 1) :
    0 ≤ Laplacian.laplacian (fun y => ‖f y‖ ^ 2) x := by
  have henergy : 0 ≤ (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x) := by
    unfold ContinuousLinearMap.hilbertSchmidtInner
    exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  exact (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hsmall)) henergy).trans
    (hf.le_laplacian_norm_sq_of_norm_laplacian_le hΔ)
end

section

open Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem norm_sub_le_superharmonic_of_norm_laplacian_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set E} {f h : E → F} {B : E → ℝ} {β δ : ℝ}
    (hs : IsOpen s) (hcompact : IsCompact (closure s))
    (hf : ContinuousOn f (closure s)) (hd : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hh : HarmonicContOnCl h s)
    (hB : LowerSemicontinuousOn B (closure s))
    (hBd : ∀ x ∈ s, ContDiffAt ℝ 2 B x)
    (hBΔ : ∀ x ∈ s, Laplacian.laplacian B x ≤ 0)
    (hβ : 0 ≤ β) (hsmall : β * δ < 1)
    (hbound : ∀ x ∈ s, ‖f x‖ ≤ δ)
    (hΔ : ∀ x ∈ s, ‖Laplacian.laplacian f x‖ ≤
      β * (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x))
    (hboundary : ∀ x ∈ frontier s,
      ‖f x - h x‖ + β / (2 * (1 - β * δ)) * ‖f x‖ ^ 2 ≤ B x) :
    ∀ x ∈ closure s, ‖f x - h x‖ + β / (2 * (1 - β * δ)) * ‖f x‖ ^ 2 ≤ B x := by
  let c := β / (2 * (1 - β * δ))
  have hden : 0 < 2 * (1 - β * δ) := by linarith
  have hc : 0 ≤ c := div_nonneg hβ hden.le
  have hcoeff : c * (2 * (1 - β * δ)) = β := div_mul_cancel₀ β hden.ne'
  have hcmp (l : F) (hl : ‖l‖ ≤ 1) : ∀ x ∈ closure s,
      c * ‖f x‖ ^ 2 + ⟪l, f x - h x⟫_ℝ - B x ≤ 0 := by
    refine le_of_laplacian_nonneg_of_le_frontier hcompact ?_ ?_ ?_ ?_
    · have hneg : UpperSemicontinuousOn (fun x => -B x) (closure s) :=
        continuous_neg.comp_lowerSemicontinuousOn_antitone hB (fun _ _ h => neg_le_neg h)
      exact (((continuousOn_const.mul (hf.norm.pow 2)).add
        (continuousOn_const.inner (hf.sub hh.continuousOn))).upperSemicontinuousOn).add hneg
    · intro x hx
      have hxs : x ∈ s := hs.interior_eq ▸ hx
      exact ((contDiffAt_const.mul ((hd x hxs).norm_sq ℝ)).add
        (contDiffAt_const.inner ℝ ((hd x hxs).sub (hh.contDiffAt hxs)))).sub
        (hBd x hxs)
    · intro x hx
      have hxs : x ∈ s := hs.interior_eq ▸ hx
      have hfd := hd x hxs
      have hhd := hh.contDiffAt hxs
      have hbd := hBd x hxs
      have hhl : Laplacian.laplacian h x = 0 := (hh.harmonicOnNhd x hxs).2.self_of_nhds
      have he : Laplacian.laplacian
          (fun y => c * ‖f y‖ ^ 2 + ⟪l, f y - h y⟫_ℝ - B y) x =
          c * Laplacian.laplacian (fun y => ‖f y‖ ^ 2) x +
            ⟪l, Laplacian.laplacian f x⟫_ℝ - Laplacian.laplacian B x := by
        change Laplacian.laplacian
          (((fun y => c * ‖f y‖ ^ 2) + ((innerSL ℝ l) ∘ (f - h))) - B) x = _
        have hn : ContDiffAt ℝ 2 (fun y => c * ‖f y‖ ^ 2) x :=
          contDiffAt_const.mul (hfd.norm_sq ℝ)
        have hi : ContDiffAt ℝ 2 ((innerSL ℝ l) ∘ (f - h)) x :=
          (innerSL ℝ l).contDiff.contDiffAt.comp x (hfd.sub hhd)
        erw [(hn.add hi).laplacian_sub hbd, hn.laplacian_add hi]
        erw [(hfd.sub hhd).laplacian_CLM_comp_left (l := innerSL ℝ l)]
        change Laplacian.laplacian (c • fun y => ‖f y‖ ^ 2) x +
          ⟪l, Laplacian.laplacian (f - h) x⟫_ℝ - Laplacian.laplacian B x = _
        erw [laplacian_smul c (hfd.norm_sq ℝ), hfd.laplacian_sub hhd, hhl]
        simp
      rw [he]
      let G := (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)
      have hG : 0 ≤ G := by
        exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
      have hn := hfd.le_laplacian_norm_sq_of_norm_laplacian_le (hΔ x hxs)
      have hbn := mul_le_mul_of_nonneg_left (hbound x hxs) hβ
      have hlow : 2 * (1 - β * δ) * G ≤
          Laplacian.laplacian (fun y => ‖f y‖ ^ 2) x := by
        nlinarith [mul_nonneg hG (sub_nonneg.mpr hbn)]
      have hmul := mul_le_mul_of_nonneg_left hlow hc
      have hi := (abs_le.mp (abs_real_inner_le_norm l (Laplacian.laplacian f x))).1
      have hil := mul_le_mul_of_nonneg_right hl (norm_nonneg (Laplacian.laplacian f x))
      have hD := hΔ x hxs
      have heq : c * (2 * (1 - β * δ) * G) = β * G := by rw [← mul_assoc, hcoeff]
      rw [heq] at hmul
      nlinarith only [hmul, hi, hil, hD, hBΔ x hxs]
    · intro x hx
      have hi := (abs_le.mp (abs_real_inner_le_norm l (f x - h x))).2
      have hlm := mul_le_mul_of_nonneg_right hl (norm_nonneg (f x - h x))
      have hb := hboundary x hx
      change ‖f x - h x‖ + c * ‖f x‖ ^ 2 ≤ B x at hb
      nlinarith only [hi, hlm, hb]
  intro x hx
  let w := f x - h x
  let l := NormedSpace.normalize w
  have hl : ‖l‖ ≤ 1 := by
    by_cases hw : w = 0
    · simp [l, hw]
    · exact (NormedSpace.norm_normalize hw).le
  have hi : ⟪l, w⟫_ℝ = ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    · simp [l, NormedSpace.normalize, real_inner_smul_left,
        sq, norm_ne_zero_iff.mpr hw]
  have hhx := hcmp l hl x hx
  change c * ‖f x‖ ^ 2 + ⟪l, w⟫_ℝ - B x ≤ 0 at hhx
  rw [hi] at hhx
  change ‖w‖ + c * ‖f x‖ ^ 2 ≤ B x
  linarith

theorem norm_sub_harmonic_le_of_norm_laplacian_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set E} {f h : E → F} {H : E → ℝ} {β δ : ℝ}
    (hs : IsOpen s) (hcompact : IsCompact (closure s))
    (hf : ContinuousOn f (closure s)) (hd : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hh : HarmonicContOnCl h s) (hH : HarmonicContOnCl H s)
    (hβ : 0 ≤ β) (hsmall : β * δ < 1)
    (hbound : ∀ x ∈ s, ‖f x‖ ≤ δ)
    (hΔ : ∀ x ∈ s, ‖Laplacian.laplacian f x‖ ≤
      β * (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x))
    (htrace : ∀ x ∈ frontier s, h x = f x)
    (htrace_sq : ∀ x ∈ frontier s, H x = ‖f x‖ ^ 2) :
    ∀ x ∈ closure s, ‖f x - h x‖ + β / (2 * (1 - β * δ)) * ‖f x‖ ^ 2 ≤
      β / (2 * (1 - β * δ)) * H x := by
  let c := β / (2 * (1 - β * δ))
  refine norm_sub_le_superharmonic_of_norm_laplacian_le (B := fun x => c * H x)
    hs hcompact hf hd hh ?_ ?_ ?_ hβ hsmall hbound hΔ ?_
  · exact (continuousOn_const.mul hH.continuousOn).lowerSemicontinuousOn
  · intro x hx
    exact contDiffAt_const.mul (hH.contDiffAt hx)
  · intro x hx
    change Laplacian.laplacian (c • H) x ≤ 0
    rw [laplacian_smul c (hH.contDiffAt hx), (hH.harmonicOnNhd x hx).2.self_of_nhds]
    simp
  · intro x hx
    rw [htrace x hx, sub_self, norm_zero, zero_add, htrace_sq x hx]

end DifferentialGeometry.Analysis
end

section

open Set Filter InnerProductSpace Metric
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem norm_le_halfDiskBarrier_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℂ → F} {R β δ : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hβ : 0 ≤ β) (hsmall : β * δ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im → ‖f z‖ ≤ δ)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0) :
    ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im →
      ‖f z‖ ≤ (δ + β / (2 * (1 - β * δ)) * δ ^ 2) * halfDiskBarrier R z := by
  let s : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let c := β / (2 * (1 - β * δ))
  let A := δ + c * δ ^ 2
  have hδ : 0 ≤ δ := (norm_nonneg (f 0)).trans (hbound 0 (by simpa using hR.le) (by simp))
  have hc : 0 ≤ c := div_nonneg hβ (by linarith)
  have hA : 0 ≤ A := add_nonneg hδ (mul_nonneg hc (sq_nonneg δ))
  have hs : IsOpen s :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have hcl : closure s ⊆ K := closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩) hK
  have hcompact : IsCompact (closure s) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure (by
      intro z hz
      simpa only [mem_closedBall, dist_zero_right] using (hcl hz).1)
  have hbar (z : ℂ) (hz : z ∈ s) : HarmonicAt (halfDiskBarrier R) z := by
    have hm : (R : ℂ) - z ≠ 0 := by
      intro h
      have hh := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hh
      exact hz.2.ne' hh
    have hp : (R : ℂ) + z ≠ 0 := by
      intro h
      have hh := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.zero_im, zero_add] at hh
      exact hz.2.ne' hh
    exact harmonicAt_halfDiskBarrier hm hp
  have hb (z : ℂ) (hz : z ∈ K) (he : ‖z‖ = R ∨ z.im = 0) :
      ‖f z‖ + c * ‖f z‖ ^ 2 ≤ A * halfDiskBarrier R z := by
    by_cases hi : z.im = 0
    · rw [hzero z hz.1 hi, norm_zero, halfDiskBarrier_eq_zero_of_im_eq_zero hi]
      simp
    have hip : 0 < z.im := lt_of_le_of_ne hz.2 (Ne.symm hi)
    have hzR : ‖z‖ = R := he.resolve_right hi
    have hpsi : 1 ≤ halfDiskBarrier R z := by
      rw [halfDiskBarrier_eq_div_im_of_norm_eq hzR hip]
      exact (one_le_div hip).2 ((Complex.im_le_norm z).trans hz.1)
    have hn := hbound z hz.1 hz.2
    have hns : ‖f z‖ ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hδ).2 hn
    have hsq := mul_le_mul_of_nonneg_left hns hc
    have hmul := mul_le_mul_of_nonneg_left hpsi hA
    dsimp [A] at hmul ⊢
    nlinarith
  have hcmp : ∀ z ∈ closure s, ‖f z‖ + c * ‖f z‖ ^ 2 ≤ A * halfDiskBarrier R z := by
    have hh : HarmonicContOnCl (fun _ : ℂ => (0 : F)) s := harmonicContOnCl_const
    have hB : LowerSemicontinuousOn (fun z => A * halfDiskBarrier R z) (closure s) :=
      (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn
        ((lowerSemicontinuousOn_halfDiskBarrier hR.le).mono (fun _ hz => (hcl hz).2))
        (fun _ _ h => mul_le_mul_of_nonneg_left h hA)
    have hhcmp := norm_sub_le_superharmonic_of_norm_laplacian_le
      (h := fun _ : ℂ => (0 : F)) (B := fun z => A * halfDiskBarrier R z)
      hs hcompact (hf.mono hcl) (fun z hz => hd z hz.1 hz.2) hh hB
      (fun z hz => contDiffAt_const.mul (hbar z hz).1) ?_ hβ hsmall
      (fun z hz => hbound z hz.1.le hz.2.le) (fun z hz => hΔ z hz.1 hz.2) ?_
    · simpa only [sub_zero] using hhcmp
    · intro z hz
      change Laplacian.laplacian (A • halfDiskBarrier R) z ≤ 0
      rw [laplacian_smul A (hbar z hz).1, (hbar z hz).2.self_of_nhds]
      simp
    · intro z hz
      simp only [sub_zero]
      apply hb z (hcl hz.1)
      have hn : z ∉ s := by simpa only [hs.interior_eq] using hz.2
      by_cases he : z.im = 0
      · exact Or.inr he
      · left
        apply le_antisymm (hcl hz.1).1
        by_contra h
        have hm : ‖z‖ < R := lt_of_not_ge h
        exact hn ⟨hm, lt_of_le_of_ne (hcl hz.1).2 (Ne.symm he)⟩
  intro z hz hi
  have hmain : ‖f z‖ + c * ‖f z‖ ^ 2 ≤ A * halfDiskBarrier R z := by
    by_cases hzs : z ∈ s
    · exact hcmp z (subset_closure hzs)
    · apply hb z ⟨hz, hi⟩
      by_cases he : z.im = 0
      · exact Or.inr he
      · left
        apply le_antisymm hz
        by_contra h
        exact hzs ⟨lt_of_not_ge h, lt_of_le_of_ne hi (Ne.symm he)⟩
  have hnon := mul_nonneg hc (sq_nonneg ‖f z‖)
  change ‖f z‖ ≤ A * halfDiskBarrier R z
  linarith

theorem norm_le_mul_im_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℂ → F} {R r β δ : ℝ} (hR : 0 < R) (hr : r < R)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hβ : 0 ≤ β) (hsmall : β * δ < 1)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im → ‖f z‖ ≤ δ)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0) :
    ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ z.im →
      ‖f z‖ ≤ (2 * R * (δ + β / (2 * (1 - β * δ)) * δ ^ 2) / (R - r) ^ 2) * z.im := by
  have hδ : 0 ≤ δ := (norm_nonneg (f 0)).trans (hbound 0 (by simpa using hR.le) (by simp))
  have hc : 0 ≤ β / (2 * (1 - β * δ)) := div_nonneg hβ (by linarith)
  have hA : 0 ≤ δ + β / (2 * (1 - β * δ)) * δ ^ 2 :=
    add_nonneg hδ (mul_nonneg hc (sq_nonneg δ))
  intro z hz hi
  calc
    ‖f z‖ ≤ (δ + β / (2 * (1 - β * δ)) * δ ^ 2) * halfDiskBarrier R z :=
      norm_le_halfDiskBarrier_of_norm_laplacian_le hR hf hd hβ hsmall hbound hΔ hzero
        z (hz.trans hr.le) hi
    _ ≤ (δ + β / (2 * (1 - β * δ)) * δ ^ 2) * ((2 * R / (R - r) ^ 2) * z.im) :=
      mul_le_mul_of_nonneg_left (halfDiskBarrier_le hr hz hi) hA
    _ = (2 * R * (δ + β / (2 * (1 - β * δ)) * δ ^ 2) / (R - r) ^ 2) * z.im := by ring

end DifferentialGeometry.Analysis
end


open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

private theorem exists_bound_fderiv_of_linear_boundary_growth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β K : ℝ} (hR : 0 < R) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hg : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖f z‖ ≤ K * z.im)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      ‖Laplacian.laplacian f z‖ ≤ β * ‖fderiv ℝ f z‖ ^ 2) :
    ∃ r > (0 : ℝ), r < R ∧ ∃ C > (0 : ℝ),
      ∀ z : ℂ, ‖z‖ < r → 0 < z.im → ‖fderiv ℝ f z‖ ≤ C := by
  obtain ⟨ε, hε, C, hC, hint⟩ :=
    exists_pos_norm_fderiv_le_of_quadratic_laplacian_bound (V := ℂ) (F := F)
  let r := min (R / 4) (ε / (2 * β * K + 1))
  have hden : 0 < 2 * β * K + 1 := by positivity
  have hr : 0 < r := lt_min (by positivity) (div_pos hε hden)
  have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r, hr, hrR, 4 * C * (K + 1), by positivity, ?_⟩
  intro z hz hzi
  have hzir : z.im < r := (Complex.im_le_norm z).trans_lt hz
  have hr4 : r ≤ R / 4 := min_le_left _ _
  have hsmall : β * (2 * K * z.im) ≤ ε := by
    have hh := (le_div_iff₀ hden).mp (min_le_right (R / 4) (ε / (2 * β * K + 1)))
    change r * (2 * β * K + 1) ≤ ε at hh
    have hm := mul_le_mul_of_nonneg_left hzir.le (mul_nonneg hβ hK)
    nlinarith only [hh, hm, hr]
  have hball (w : ℂ) (hw : w ∈ Metric.ball z (z.im / 2)) :
      ‖w‖ < R ∧ 0 < w.im ∧ w.im ≤ 2 * z.im := by
    have hdist : ‖w - z‖ < z.im / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have him := Complex.abs_im_le_norm (w - z)
    rw [Complex.sub_im, abs_le] at him
    have hn := norm_le_norm_sub_add w z
    constructor
    · linarith
    constructor <;> linarith
  have h := hint f z (z.im / 2) β (2 * K * z.im) (by positivity) hβ hsmall
    (fun w hw => (hd w (hball w hw).1 (hball w hw).2.1).contDiffWithinAt)
    (fun w hw => (hg w (hball w hw).1 (hball w hw).2.1).trans (by
      have hm := mul_le_mul_of_nonneg_left (hball w hw).2.2 hK
      nlinarith only [hm]))
    (fun w hw => hΔ w (hball w hw).1 (hball w hw).2.1)
  have hm : z.im * ‖fderiv ℝ f z‖ ≤ z.im * (4 * C * K) := by nlinarith only [h]
  have hD := le_of_mul_le_mul_left hm hzi
  have hCK : 4 * C * K ≤ 4 * C * (K + 1) := by nlinarith
  exact hD.trans hCK

theorem exists_bound_fderiv_near_zero_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0) :
    ∃ r > (0 : ℝ), r < R ∧ ∃ C > (0 : ℝ),
      ∀ z : ℂ, ‖z‖ < r → 0 < z.im → ‖fderiv ℝ f z‖ ≤ C := by
  let δ : ℝ := 1 / (2 * (β + 1))
  have hden : 0 < 2 * (β + 1) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : β * δ < 1 := by
    have he : β * δ = β / (2 * (β + 1)) := by dsimp [δ]; ring
    rw [he]
    exact (div_lt_one hden).2 (by linarith)
  have h00 : (0 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := by simp [hR.le]
  have hf0 : f 0 = 0 := hzero 0 (by simpa using hR.le) (by simp)
  obtain ⟨d, hd0, hcont⟩ := Metric.continuousWithinAt_iff.mp (hf 0 h00) δ hδ
  let ρ : ℝ := min (R / 2) (d / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  have hρd : ρ < d := (min_le_right _ _).trans_lt (by linarith)
  have hbound : ∀ z : ℂ, ‖z‖ ≤ ρ → 0 ≤ z.im → ‖f z‖ ≤ δ := by
    intro z hz hi
    have hzS : z ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} := ⟨hz.trans hρR.le, hi⟩
    have hdist : dist z 0 < d := by simpa only [dist_zero_right] using hz.trans_lt hρd
    have hh := hcont hzS hdist
    exact (by simpa only [hf0, dist_zero_right] using hh : ‖f z‖ < δ).le
  let K : ℝ := 2 * ρ * (δ + β / (2 * (1 - β * δ)) * δ ^ 2) / (ρ - ρ / 2) ^ 2
  have hK : 0 ≤ K := by
    have hb : 0 < 1 - β * δ := sub_pos.mpr hsmall
    dsimp [K]
    positivity
  have hg := norm_le_mul_im_of_norm_laplacian_le (R := ρ) (r := ρ / 2)
    hρ (by linarith) (hf.mono (fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩))
    (fun z hz hi => hd z (hz.trans hρR) hi) hβ hsmall hbound
    (fun z hz hi => hΔ z (hz.trans hρR) hi)
    (fun z hz hi => hzero z (hz.trans hρR.le) hi)
  have hquad : ∀ z : ℂ, ‖z‖ < ρ / 2 → 0 < z.im →
      ‖Laplacian.laplacian f z‖ ≤ (2 * β) * ‖fderiv ℝ f z‖ ^ 2 := by
    intro z hz hi
    have hzR : ‖z‖ < R := hz.trans (by linarith)
    have hh := (fderiv ℝ f z).hilbertSchmidtInner_self_le_finrank_mul_norm_sq
    norm_num only [Complex.finrank_real_complex, Nat.cast_ofNat] at hh
    have hm := mul_le_mul_of_nonneg_left hh hβ
    exact (hΔ z hzR hi).trans (by nlinarith only [hm])
  obtain ⟨r, hr, hrρ, C, hC, hboundD⟩ := exists_bound_fderiv_of_linear_boundary_growth
    (R := ρ / 2) (β := 2 * β) (K := K) (by positivity) (by positivity) hK
    (fun z hz hi => hd z (hz.trans (by linarith)) hi)
    (fun z hz hi => hg z hz.le hi.le) hquad
  exact ⟨r, hr, hrρ.trans (by linarith), C, hC, hboundD⟩

private theorem halfDisk_subset_closure_open_halfDisk {r : ℝ} (hr : 0 < r) :
    {z : ℂ | ‖z‖ ≤ r / 2 ∧ 0 ≤ z.im} ⊆ closure {z : ℂ | ‖z‖ < r ∧ 0 < z.im} := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (r / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hδε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  let w := z + (δ : ℂ) * Complex.I
  have hi : ‖(δ : ℂ) * Complex.I‖ = δ := by simp [abs_of_pos hδ]
  have hwn : ‖w‖ < r := by
    have hh := norm_add_le z ((δ : ℂ) * Complex.I)
    rw [hi] at hh
    dsimp [w]
    linarith [hz.1]
  have hwi : 0 < w.im := by
    dsimp [w]
    simp only [Complex.mul_I_im, Complex.ofReal_re]
    linarith [hz.2]
  refine ⟨w, ⟨hwn, hwi⟩, ?_⟩
  have he : dist z w = δ := by
    dsimp [w]
    rw [dist_self_add_right]
    exact hi
  exact he.trans_lt hδε

theorem exists_lipschitzOnWith_near_zero_of_norm_laplacian_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : ℂ → F} {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hd : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 f z)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ‖Laplacian.laplacian f z‖ ≤
      β * (fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z))
    (hzero : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → f z = 0) :
    ∃ r > (0 : ℝ), r < R ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K f {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  obtain ⟨r, hr, hrR, C, hC, hbound⟩ :=
    exists_bound_fderiv_near_zero_of_norm_laplacian_le hR hβ hf hd hΔ hzero
  let S := {z : ℂ | ‖z‖ < r ∧ 0 < z.im}
  have hconv : Convex ℝ S := by
    simpa only [Metric.ball, dist_zero_right] using!
      (convex_ball (0 : ℂ) r).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hLip : LipschitzOnWith K f S := by
    apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz => by exact (hd z (hz.1.trans hrR) hz.2).differentiableAt (by norm_num)) _ hconv
    intro z hz
    exact_mod_cast hbound z hz.1 hz.2
  have hcl : closure S ⊆ {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
    have hs : S ⊆ {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := fun z hz => ⟨hz.1.le, hz.2.le⟩
    apply closure_minimal hs
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  have hc : ContinuousOn f (closure S) := hf.mono (fun z hz =>
    ⟨(hcl hz).1.trans hrR.le, (hcl hz).2⟩)
  refine ⟨r / 2, by positivity, by linarith, K, ?_⟩
  exact (LipschitzOnWith.closure hc hLip).mono (halfDisk_subset_closure_open_halfDisk hr)

end DifferentialGeometry.Analysis
