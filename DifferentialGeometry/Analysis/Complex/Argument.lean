module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle
public import DifferentialGeometry.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology Real ComplexConjugate

theorem HasDerivAt.arg_of_mem_slitPlane {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hx : f x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => Complex.arg (f t)) (f' / f x).im x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.clog_real hx)
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using h

namespace Complex

theorem eq_of_exp_eq_of_mem {a b : ℝ} (h : exp ((a : ℂ) * I) = exp ((b : ℂ) * I))
    (ha : 0 ≤ a ∧ a ≤ Real.pi) (hb : 0 ≤ b ∧ b ≤ Real.pi) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hre : a = b + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  rw [hn0] at hre
  simpa using hre

theorem arg_exp_mul_of_mem {θ : ℝ} {w : ℂ} (hw : w ≠ 0) (h1 : -Real.pi < θ + arg w)
    (h2 : θ + arg w ≤ Real.pi) : arg (exp (θ * I) * w) = θ + arg w := by
  have hw' := norm_mul_exp_arg_mul_I w
  have e : exp (θ * I) * w = (‖w‖ : ℂ) * exp (((θ + arg w : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← hw']
    push_cast
    rw [add_mul, exp_add]
    ring
  rw [e, arg_real_mul _ (norm_pos_iff.mpr hw), exp_mul_I, arg_cos_add_sin_mul_I ⟨h1, h2⟩]

def unitCircleOf (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), by
      change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr h)]⟩

def circleArg (z : ℂ) : AddCircle (1 : ℝ) := AddCircle.diffeomorphCircle.symm (unitCircleOf z)

private theorem im_circle_deriv_div_offset (d θ : ℝ) :
    ((circleMap 0 1 θ * I) / (circleMap 0 1 θ - (d : ℂ))).im =
      (1 - d * Real.cos θ) / normSq (circleMap 0 1 θ - (d : ℂ)) := by
  rw [div_im]
  simp only [mul_I_im, mul_I_re, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
    circleMap_zero_re, circleMap_zero_im, one_mul]
  rw [← sub_div]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem norm_sq_circle_offset (d θ : ℝ) :
    ‖circleMap 0 1 θ - (d : ℂ)‖ ^ 2 = 1 + d ^ 2 - 2 * d * Real.cos θ := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,
    circleMap_zero_re, circleMap_zero_im, one_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem slit_circle_offset_of_angle {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    circleMap 0 1 θ - (1 / 2 : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hs : Real.sin θ = 0
  · have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp hs
    subst θ
    left
    norm_num [circleMap]
  · right
    simpa [sub_im, circleMap_zero_im] using hs

private theorem hasDerivAt_arg_circleMap_sub_half {θ : ℝ}
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t => arg (circleMap 0 1 t - (1 / 2 : ℂ)))
      ((1 - Real.cos θ / 2) / ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2) θ ∧
      (2 / 9 : ℝ) ≤ (1 - Real.cos θ / 2) /
        ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2 ∧
      (1 - Real.cos θ / 2) / ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2 ≤ 4 := by
  have hθpi : θ ∈ Ioo (-Real.pi) Real.pi := by
    constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  have hslit := slit_circle_offset_of_angle hθpi
  have hd := ((hasDerivAt_circleMap 0 1 θ).sub_const (1 / 2 : ℂ)).arg_of_mem_slitPlane hslit
  have hformula := im_circle_deriv_div_offset (1 / 2) θ
  rw [normSq_eq_norm_sq] at hformula
  norm_num only [ofReal_div, ofReal_one, ofReal_ofNat] at hformula
  rw [show (1 / 2 : ℝ) * Real.cos θ = Real.cos θ / 2 by ring] at hformula
  have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
  have hcos1 := Real.cos_le_one θ
  have hden := norm_sq_circle_offset (1 / 2) θ
  norm_num only [ofReal_div, ofReal_one, ofReal_ofNat] at hden
  have hdenpos : 0 < ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2 := by nlinarith
  refine ⟨?_, (le_div_iff₀ hdenpos).mpr ?_, (div_le_iff₀ hdenpos).mpr ?_⟩
  · rw [hformula] at hd
    exact hd
  · nlinarith
  · nlinarith

theorem hasDerivAt_arg_inner_circle {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Icc (-Real.arccos (ρ / 2)) (Real.arccos (ρ / 2))) :
    HasDerivAt (fun t => arg (circleMap (-1) ρ t - ((-1 + ρ / 2 : ℝ) : ℂ)))
      ((1 - Real.cos θ / 2) / ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2) θ ∧
      (2 / 9 : ℝ) ≤ (1 - Real.cos θ / 2) /
        ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2 ∧
      (1 - Real.cos θ / 2) / ‖circleMap 0 1 θ - (1 / 2 : ℂ)‖ ^ 2 ≤ 4 := by
  have ha : Real.arccos (ρ / 2) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (by positivity)
  obtain ⟨hd, hlo, hhi⟩ := hasDerivAt_arg_circleMap_sub_half
    (show θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  refine ⟨?_, hlo, hhi⟩
  have heq : (fun t => arg (circleMap (-1) ρ t - ((-1 + ρ / 2 : ℝ) : ℂ))) =
      fun t => arg (circleMap 0 1 t - (1 / 2 : ℂ)) := by
    funext t
    have hpoint : circleMap (-1) ρ t - ((-1 + ρ / 2 : ℝ) : ℂ) =
        (ρ : ℂ) * (circleMap 0 1 t - (1 / 2 : ℂ)) := by
      simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add,
        ofReal_neg, ofReal_div, ofReal_ofNat]
      ring
    rw [hpoint, arg_real_mul _ hρ]
  rw [heq]
  exact hd

private theorem slit_center_sub_circle {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    (((-1 + ρ / 2 : ℝ) : ℂ) - circleMap 0 1 θ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hs : Real.sin θ = 0
  · have hshift : θ - Real.pi ∈ Ioo (-Real.pi) Real.pi := by
      constructor <;> linarith [hθ.1, hθ.2]
    have hsin : Real.sin (θ - Real.pi) = 0 := by rw [Real.sin_sub_pi, hs, neg_zero]
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt hshift.1 hshift.2).mp hsin
    have hθeq : θ = Real.pi := by linarith
    left
    simp only [sub_re, ofReal_re, circleMap_zero_re, one_mul, hθeq, Real.cos_pi]
    linarith
  · right
    simpa only [sub_im, ofReal_im, circleMap_zero_im, one_mul, zero_sub, neg_ne_zero] using hs

private theorem cos_le_at_lens_endpoint {ρ θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hθ : θ ∈ Icc (2 * Real.arccos (ρ / 2))
      (2 * Real.pi - 2 * Real.arccos (ρ / 2))) :
    Real.cos θ ≤ ρ ^ 2 / 2 - 1 := by
  let a := Real.arccos (ρ / 2)
  have ha0 : 0 ≤ a := Real.arccos_nonneg _
  have hapi : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by positivity)
  have hcos : Real.cos (2 * a) = ρ ^ 2 / 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith : -1 ≤ ρ / 2)
      (by linarith : ρ / 2 ≤ 1)]
    ring
  by_cases hθpi : θ ≤ Real.pi
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * a)
      hθpi hθ.1).trans_eq hcos
  · have href := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * a)
      (show 2 * Real.pi - θ ≤ Real.pi by linarith) (show 2 * a ≤ 2 * Real.pi - θ by
        linarith [hθ.2])
    rwa [Real.cos_two_pi_sub, hcos] at href

theorem hasDerivAt_arg_outer_circle {ρ θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hθ : θ ∈ Icc (2 * Real.arccos (ρ / 2))
      (2 * Real.pi - 2 * Real.arccos (ρ / 2))) :
    HasDerivAt (fun t => Real.pi + arg (((-1 + ρ / 2 : ℝ) : ℂ) - circleMap 0 1 t))
      ((1 - (-1 + ρ / 2) * Real.cos θ) /
        ‖circleMap 0 1 θ - ((-1 + ρ / 2 : ℝ) : ℂ)‖ ^ 2) θ ∧
      2 / (9 * ρ) ≤ (1 - (-1 + ρ / 2) * Real.cos θ) /
        ‖circleMap 0 1 θ - ((-1 + ρ / 2 : ℝ) : ℂ)‖ ^ 2 ∧
      (1 - (-1 + ρ / 2) * Real.cos θ) /
        ‖circleMap 0 1 θ - ((-1 + ρ / 2 : ℝ) : ℂ)‖ ^ 2 ≤ 4 / ρ := by
  let c := -1 + ρ / 2
  let z := circleMap 0 1 θ
  have ha0 : 0 < Real.arccos (ρ / 2) := Real.arccos_pos.mpr (by linarith)
  have hθpi : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    constructor <;> linarith [hθ.1, hθ.2]
  have hslit := slit_center_sub_circle hρ hθpi
  have hd := ((hasDerivAt_circleMap 0 1 θ).const_sub (c : ℂ)).arg_of_mem_slitPlane hslit
  have hratio : (-(z * I)) / ((c : ℂ) - z) = (z * I) / (z - (c : ℂ)) := by
    rw [← neg_sub z (c : ℂ), neg_div_neg_eq]
  have hformula := im_circle_deriv_div_offset c θ
  rw [normSq_eq_norm_sq] at hformula
  have hcos := cos_le_at_lens_endpoint hρ hρ1 hθ
  have hcoslow := Real.neg_one_le_cos θ
  have hcneg : c ≤ 0 := by dsimp only [c]; linarith
  have hnumlow : ρ / 2 ≤ 1 - c * Real.cos θ := by
    have hm := mul_le_mul_of_nonpos_left hcoslow hcneg
    dsimp only [c] at hm ⊢
    nlinarith
  have hnumhigh : 1 - c * Real.cos θ ≤ ρ := by
    have hm := mul_le_mul_of_nonpos_left hcos hcneg
    have hρsq : ρ ^ 2 ≤ ρ := by nlinarith
    have hρcube : 0 ≤ ρ ^ 3 := by positivity
    dsimp only [c] at hm ⊢
    nlinarith
  have hden := norm_sq_circle_offset c θ
  have hdenlow : ρ ^ 2 / 4 ≤ ‖z - (c : ℂ)‖ ^ 2 := by
    have hm := mul_le_mul_of_nonpos_left hcoslow hcneg
    change ‖z - (c : ℂ)‖ ^ 2 = _ at hden
    dsimp only [c] at hm hden
    nlinarith
  have hdenhigh : ‖z - (c : ℂ)‖ ^ 2 ≤ 9 * ρ ^ 2 / 4 := by
    have hm := mul_le_mul_of_nonpos_left hcos hcneg
    have hρcube : 0 ≤ ρ ^ 3 := by positivity
    change ‖z - (c : ℂ)‖ ^ 2 = _ at hden
    dsimp only [c] at hm hden
    nlinarith
  have hdenpos : 0 < ‖z - (c : ℂ)‖ ^ 2 := lt_of_lt_of_le (by positivity) hdenlow
  refine ⟨?_, ?_, ?_⟩
  · have hd' := hd.const_add Real.pi
    change HasDerivAt (fun t => Real.pi + arg ((c : ℂ) - circleMap 0 1 t))
      ((-(z * I)) / ((c : ℂ) - z)).im θ at hd'
    rw [hratio] at hd'
    change HasDerivAt (fun t => Real.pi + arg ((c : ℂ) - circleMap 0 1 t))
      ((circleMap 0 1 θ * I) / (circleMap 0 1 θ - (c : ℂ))).im θ at hd'
    rw [hformula] at hd'
    exact hd'
  · apply (le_div_iff₀ hdenpos).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 9 * ρ)).mpr
    change 2 * ‖z - (c : ℂ)‖ ^ 2 ≤ (1 - c * Real.cos θ) * (9 * ρ)
    have hm := mul_le_mul_of_nonneg_right hnumlow (by positivity : 0 ≤ 9 * ρ)
    nlinarith
  · apply (div_le_iff₀ hdenpos).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hρ).mpr
    nlinarith

section CircleArg

attribute [local instance] finrank_real_complex_fact'

theorem coe_unitCircleOf {z : ℂ} (hz : z ≠ 0) : (unitCircleOf z : ℂ) = z / (‖z‖ : ℂ) := by
  simp only [unitCircleOf, hz, ↓reduceDIte]

theorem toCircle_circleArg (z : ℂ) : AddCircle.toCircle (circleArg z) = unitCircleOf z := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact AddCircle.diffeomorphCircle.apply_symm_apply (unitCircleOf z)

theorem coe_toCircle_circleArg {z : ℂ} (hz : z ≠ 0) :
    (AddCircle.toCircle (circleArg z) : ℂ) = z / (‖z‖ : ℂ) := by
  rw [toCircle_circleArg, coe_unitCircleOf hz]

theorem circleArg_eq_iff {z : ℂ} (hz : z ≠ 0) {a : AddCircle (1 : ℝ)} :
    circleArg z = a ↔ (AddCircle.toCircle a : ℂ) = z / (‖z‖ : ℂ) := by
  constructor
  · rintro rfl
    exact coe_toCircle_circleArg hz
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    apply Circle.ext
    rw [coe_toCircle_circleArg hz, h]

theorem circleArg_toCircle (a : AddCircle (1 : ℝ)) :
    circleArg (AddCircle.toCircle a : ℂ) = a := by
  have hz : (AddCircle.toCircle a : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [circleArg_eq_iff hz, Circle.norm_coe, Complex.ofReal_one, div_one]

theorem circleArg_ofReal_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    circleArg ((r : ℂ) * z) = circleArg z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mul_zero]
  have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
  rw [circleArg_eq_iff hrz, coe_toCircle_circleArg hz, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.ofReal_mul]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [mul_div_mul_left _ _ hr']

theorem circleArg_neg {z : ℂ} (hz : z ≠ 0) :
    circleArg (-z) = circleArg z + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [circleArg_eq_iff (neg_ne_zero.mpr hz), AddCircle.toCircle_add, Circle.coe_mul,
    coe_toCircle_circleArg hz, AddCircle.coe_toCircle_coe, Circle.coe_exp, norm_neg]
  have h : Complex.exp (↑(2 * π * (1 / 2 : ℝ)) * I) = -1 := by
    rw [show (2 * π * (1 / 2 : ℝ) : ℝ) = π by ring]
    exact Complex.exp_pi_mul_I
  rw [h, mul_neg_one, neg_div]

theorem circleArg_inv {u : ℂ} (hu : u ≠ 0) : circleArg u⁻¹ = -circleArg u := by
  rw [circleArg_eq_iff (inv_ne_zero hu), AddCircle.toCircle_neg, Circle.coe_inv,
    coe_toCircle_circleArg hu, norm_inv, Complex.ofReal_inv, inv_div, div_inv_eq_mul]
  have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  field_simp

theorem contMDiffAt_circleArg {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ circleArg z := by
  let U : TopologicalSpace.Opens ℂ := ⟨{w | w ≠ 0}, isOpen_ne⟩
  have hdiv : ∀ w : ℂ, w ≠ 0 →
      ContDiffAt ℝ ∞ (fun v : ℂ => v / ((‖v‖ : ℝ) : ℂ)) w := by
    intro w hw
    have hn : ContDiffAt ℝ ∞ (fun v : ℂ => ((‖v‖ : ℝ) : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)
    have he : (fun v : ℂ => v / ((‖v‖ : ℝ) : ℂ)) =
        fun v : ℂ => v * (((‖v‖ : ℝ) : ℂ))⁻¹ := funext fun v => div_eq_mul_inv _ _
    rw [he]
    exact contDiffAt_id.mul (hn.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)))
  have hmem : ∀ w : U, (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro w
    have hw : (w : ℂ) ≠ 0 := w.2
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw)]
  have hval : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : U => (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ)) := fun w =>
    contMDiffAt_subtype_iff.mpr (hdiv w w.2).contMDiffAt
  have hg : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞
      (Set.codRestrict (fun w : U => (w : ℂ) / ((‖(w : ℂ)‖ : ℝ) : ℂ)) _ hmem :
        U → Metric.sphere (0 : ℂ) 1) :=
    hval.codRestrict_sphere hmem
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : U => circleArg w) := by
    have h2 := AddCircle.diffeomorphCircle.symm.contMDiff.comp hg
    refine h2.congr fun w => ?_
    change AddCircle.diffeomorphCircle.symm (unitCircleOf w) = _
    congr 1
    apply Circle.ext
    rw [coe_unitCircleOf w.2]
    rfl
  exact contMDiffAt_subtype_iff.mp (hc ⟨z, hz⟩)

theorem contMDiffAt_circle_arg_mul_inv (w : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => Complex.arg ((z * w⁻¹ : Circle) : ℂ)) w := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => ((z * w⁻¹ : Circle) : ℂ)) w :=
    (hc.comp (contMDiff_mul_right (a := w⁻¹))).contMDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg z) ((w * w⁻¹ : Circle) : ℂ) := by
    rw [mul_inv_cancel, Circle.coe_one]
    have h3 : (fun z : ℂ => Complex.arg z) = fun z => (Complex.log z).im :=
      funext fun z => (Complex.log_im z).symm
    rw [h3]
    exact Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log (by simp)).restrict_scalars ℝ)
  exact ContDiffAt.comp_contMDiffAt (x := w) (f := fun z : Circle => ((z * w⁻¹ : Circle) : ℂ))
    h2 h1

end CircleArg

theorem arg_window_of_sector {w : ℂ} {θ : ℝ} (hθ : 0 < θ) (h : 0 ≤ arg w ∧ arg w ≤ θ) :
    -(θ / 2) < arg w ∧ arg w < 3 * θ / 2 := by
  have hθ2 : (0 : ℝ) < θ / 2 := half_pos hθ
  have hθ3 : θ < 3 * θ / 2 := by
    rw [show 3 * θ / 2 = θ + θ / 2 by ring]
    exact lt_add_of_pos_right θ hθ2
  exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hθ2) h.1, lt_of_le_of_lt h.2 hθ3⟩

theorem arg_mem_of_sides {w : ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    (h1 : 0 < w.im) (h2 : (exp (-((θ : ℂ) * I)) * w).im < 0) :
    w ≠ 0 ∧ 0 < arg w ∧ arg w < θ := by
  have hne : w ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have ha0 : 0 < arg w := lt_of_le_of_ne (arg_nonneg_iff.mpr h1.le) (fun h => by
    have := (arg_eq_zero_iff.mp h.symm).2
    linarith only [this, h1])
  have haπ : arg w < Real.pi := arg_lt_pi_iff.mpr (Or.inr h1.ne')
  have heq : arg (exp ((-θ : ℝ) * I) * w) = -θ + arg w := by
    have hw' := norm_mul_exp_arg_mul_I w
    have e : exp (((-θ : ℝ) : ℂ) * I) * w =
        (‖w‖ : ℂ) * exp (((-θ + arg w : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← hw']
      push_cast
      rw [add_mul, exp_add]
      ring
    rw [e, arg_real_mul _ (norm_pos_iff.mpr hne), exp_mul_I,
      arg_cos_add_sin_mul_I ⟨by linarith only [ha0, hθ, Real.pi_pos],
        by linarith only [haπ, hθ0]⟩]
  have hexp : exp (((-θ : ℝ) : ℂ) * I) = exp (-((θ : ℂ) * I)) := by
    congr 1; push_cast; ring
  have hneg := arg_neg_iff.mpr (show (exp (((-θ : ℝ) : ℂ) * I) * w).im < 0 by
    rw [hexp]; exact h2)
  rw [heq] at hneg
  exact ⟨hne, ha0, by linarith only [hneg]⟩

theorem mul_arg_bounds {θ : ℝ} {p : ℕ} (hθ : θ * p = Real.pi) {w : ℂ}
    (h1 : -(θ / 2) < arg w) (h2 : arg w < 3 * θ / 2) :
    -(Real.pi / 2) < p * arg w ∧ p * arg w < 3 * Real.pi / 2 := by
  have hp : (0 : ℝ) < p := by
    rcases (Nat.cast_nonneg p : (0 : ℝ) ≤ p).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hθ
      exact absurd hθ.symm Real.pi_ne_zero
  have e1 := mul_lt_mul_of_pos_left h1 hp
  have e2 := mul_lt_mul_of_pos_left h2 hp
  constructor <;> nlinarith

theorem arg_conj_of_abs_lt {w : ℂ} {a : ℝ} (ha : a ≤ Real.pi) (h : |arg w| < a) :
    arg (conj w) = -arg w := by
  rw [arg_conj, ite_eq_right]
  intro hπ
  rw [hπ, abs_of_pos Real.pi_pos] at h
  linarith

theorem conj_div_norm_eq {u : ℂ} (hu : u ≠ 0) (α : ℝ) :
    conj u / ‖u‖ = exp (-(((arg (u * exp (-((α : ℂ) * I))) + α : ℝ) : ℂ) * I)) := by
  have hn : (0 : ℝ) < ‖u‖ := norm_pos_iff.2 hu
  have hn' : ‖u * exp (-((α : ℂ) * I))‖ = ‖u‖ := by
    rw [norm_mul, show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hp := norm_mul_exp_arg_mul_I (u * exp (-((α : ℂ) * I)))
  rw [hn'] at hp
  have hu' : u = ‖u‖ * exp ((((arg (u * exp (-((α : ℂ) * I))) + α : ℝ) : ℂ) * I)) := by
    push_cast
    rw [add_mul, exp_add, ← mul_assoc, hp, mul_assoc, ← exp_add, neg_add_cancel,
      exp_zero, mul_one]
  have hc : conj u = ‖u‖ * exp (-(((arg (u * exp (-((α : ℂ) * I))) + α : ℝ) : ℂ) * I)) := by
    conv_lhs => rw [hu']
    rw [map_mul, conj_ofReal, ← exp_conj]
    congr 2
    simp only [map_mul, conj_ofReal, conj_I]
    ring
  rw [hc]
  have : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
  field_simp

theorem im_nonneg_of_arg_mem {w : ℂ} {θ : ℝ} (hθ : θ ≤ Real.pi) (h0 : 0 ≤ arg w)
    (h1 : arg w ≤ θ) : 0 ≤ w.im ∧ 0 ≤ (exp ((θ : ℂ) * I) * conj w).im := by
  refine ⟨arg_nonneg_iff.mp h0, ?_⟩
  have him : (exp ((θ : ℂ) * I) * conj w).im = Real.sin θ * w.re - Real.cos θ * w.im := by
    rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, conj_re, conj_im]
    ring
  rw [him, ← norm_mul_cos_arg w, ← norm_mul_sin_arg w]
  have e : Real.sin θ * (‖w‖ * Real.cos (arg w)) - Real.cos θ * (‖w‖ * Real.sin (arg w)) =
      ‖w‖ * Real.sin (θ - arg w) := by
    rw [Real.sin_sub]
    ring1
  rw [e]
  exact mul_nonneg (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [h1]) (by linarith only [hθ, h0]))

theorem arg_mem_Icc_of_im_nonneg {w : ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hw : w ≠ 0)
    (h1 : 0 ≤ w.im) (h2 : 0 ≤ (exp ((θ : ℂ) * I) * conj w).im) : 0 ≤ arg w ∧ arg w ≤ θ := by
  refine ⟨arg_nonneg_iff.mpr h1, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hπ := arg_le_pi w
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have him : (exp ((θ : ℂ) * I) * conj w).im = Real.sin θ * w.re - Real.cos θ * w.im := by
    rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, conj_re, conj_im]
    ring
  rw [him, ← norm_mul_cos_arg w, ← norm_mul_sin_arg w] at h2
  have e : Real.sin θ * (‖w‖ * Real.cos (arg w)) - Real.cos θ * (‖w‖ * Real.sin (arg w)) =
      -(‖w‖ * Real.sin (arg w - θ)) := by
    rw [Real.sin_sub]
    ring1
  rw [e] at h2
  have hs : 0 < Real.sin (arg w - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hlt, hθ0]) (by linarith only [hπ, hθ0])
  linarith only [h2, mul_pos hr hs]

theorem abs_arg_lt_pi_div_two_of_re_pos {z : ℂ} (h : 0 < z.re) : |arg z| < Real.pi / 2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)

theorem mem_slitPlane_circleExp_neg_mul {a t ρ : ℝ} (hρ : 0 < ρ)
    (h : |2 * Real.pi * (t - a)| < Real.pi) :
    (Circle.exp (-(2 * Real.pi * a)) : ℂ) * ((ρ : ℂ) * Circle.exp (2 * Real.pi * t)) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, DifferentialGeometry.Analysis.arg_circleExp_neg_mul hρ h]
  refine ⟨(abs_lt.1 h).2.ne, ?_⟩
  rw [DifferentialGeometry.Analysis.circleExp_neg_mul_real_mul]
  exact mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero _)

theorem arg_real_mul_exp {r β : ℝ} (hr : 0 < r) (h1 : -Real.pi < β) (h2 : β ≤ Real.pi) :
    arg ((r : ℂ) * exp (β * I)) = β := by
  rw [arg_real_mul _ hr, exp_mul_I, arg_cos_add_sin_mul_I ⟨h1, h2⟩]

theorem exists_rot_window {θ a : ℝ} {p : ℕ} (hp : 0 < p) (hθ : θ * p = Real.pi)
    (ha : -Real.pi < a) (ha2 : a + 2 * θ ≤ Real.pi) {w : ℂ} (hw : w ≠ 0) :
    ∃ k : ℕ, a ≤ arg ((Circle.exp (-2 * Real.pi / p) : ℂ) ^ k * w) ∧
      arg ((Circle.exp (-2 * Real.pi / p) : ℂ) ^ k * w) < a + 2 * θ := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hθp : θ = Real.pi / p := by rw [← hθ, mul_div_cancel_right₀ _ hp0]
  have hθ0 : 0 < θ := by rw [hθp]; exact div_pos Real.pi_pos (by exact_mod_cast hp)
  set n : ℤ := ⌊(arg w - a) / (2 * θ)⌋ with hn
  set β : ℝ := arg w - 2 * n * θ with hβ
  have hfl := Int.floor_le ((arg w - a) / (2 * θ))
  have hlt := Int.lt_floor_add_one ((arg w - a) / (2 * θ))
  rw [← hn] at hfl hlt
  have h2θ : 0 < 2 * θ := by linarith only [hθ0]
  have hb1 : a ≤ β := by
    rw [le_div_iff₀ h2θ] at hfl
    rw [hβ]; nlinarith only [hfl]
  have hb2 : β < a + 2 * θ := by
    rw [div_lt_iff₀ h2θ] at hlt
    rw [hβ]; nlinarith only [hlt, h2θ]
  refine ⟨(n % p).toNat, ?_⟩
  have hmod : ((n % p).toNat : ℤ) = n % p := Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast hp.ne'))
  have hdecomp : n = n % p + p * (n / p) := by
    have := Int.mul_ediv_add_emod n p
    linarith only [this]
  have hkey : ((Circle.exp (-2 * Real.pi / p) : ℂ) ^ (n % p).toNat * w) =
      (‖w‖ : ℂ) * exp (β * I) := by
    rw [← Circle.coe_pow, ← zpow_natCast, ← Circle.exp_intCast_mul, Circle.coe_exp]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    have hj : (((n % p).toNat : ℤ) : ℝ) * (-2 * Real.pi / p) + arg w =
        β + ((n / p : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hmod, hβ, hθp]
      have : ((n : ℤ) : ℝ) = ((n % p : ℤ) : ℝ) + p * ((n / p : ℤ) : ℝ) := by
        conv_lhs => rw [hdecomp]
        push_cast
        ring
      rw [this]
      field_simp
      ring
    rw [← add_mul, ← ofReal_add, hj, ofReal_add, add_mul, Complex.exp_add]
    rw [show (((((n / p : ℤ) : ℝ) * (2 * Real.pi) : ℝ)) : ℂ) * I =
      ((n / p : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  rw [hkey, arg_real_mul_exp (norm_pos_iff.mpr hw) (by linarith only [ha, hb1])
    (by linarith only [hb2, ha2])]
  exact ⟨hb1, hb2⟩

theorem im_nonpos_of_arg_nonpos {x : ℂ} (h : arg x ≤ 0) : x.im ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (arg_neg_iff.mp h).le
  · exact (arg_eq_zero_iff.mp h).2.le

theorem im_rot_nonpos_of_arg_le {w : ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2)
    (h0 : 0 ≤ arg w) (h1 : arg w ≤ θ) : (exp (-((θ : ℂ) * I)) * w).im ≤ 0 := by
  have hexp : exp (-((θ : ℂ) * I)) = exp (((-θ : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [hexp, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ← norm_mul_cos_arg w,
    ← norm_mul_sin_arg w]
  have e : Real.cos (-θ) * (‖w‖ * Real.sin (arg w)) + Real.sin (-θ) * (‖w‖ * Real.cos (arg w)) =
      ‖w‖ * Real.sin (arg w - θ) := by
    rw [Real.sin_sub, Real.cos_neg, Real.sin_neg]
    ring1
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith only [h1])
      (by linarith only [hθ0, hθ, Real.pi_pos, h0]))

theorem arg_conj_of_neg {w : ℂ} (h : arg w < 0) : arg (conj w) = -arg w := by
  rw [arg_conj, ite_eq_right_iff.mpr (fun h' => absurd h' (by linarith only [Real.pi_pos, h, h']))]

theorem im_pow_of_sector {θ : ℝ} {p : ℕ} (hθ : 0 < θ)
    (hp : θ * p = Real.pi) {w : ℂ} (h1 : 0 ≤ w.im)
    (h2 : (exp (-((θ : ℂ) * I)) * w).im ≤ 0) :
    0 ≤ (w ^ p).im ∧
      (0 < w.im → (exp (-((θ : ℂ) * I)) * w).im < 0 → 0 < (w ^ p).im) := by
  have hp0 : (0 : ℝ) < p := by
    by_contra hc
    have : (p : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg p)
    rw [this, mul_zero] at hp
    exact Real.pi_pos.ne hp
  by_cases hw : w = 0
  · subst w
    have hpne : p ≠ 0 := by
      rintro rfl
      simp at hp0
    refine ⟨by rw [zero_pow hpne, zero_im], fun h => ?_⟩
    rw [zero_im] at h
    exact absurd h (lt_irrefl 0)
  have h2' : 0 ≤ (exp (((θ : ℂ) * I)) * conj w).im := by
    have hc : exp (((θ : ℂ) * I)) * conj w = conj (exp (-((θ : ℂ) * I)) * w) := by
      rw [map_mul, ← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hc, Complex.conj_im]
    linarith
  have harg := arg_mem_Icc_of_im_nonneg hθ hw h1 h2'
  have hnorm : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
  have hwrep : w = (‖w‖ : ℂ) * exp ((arg w : ℂ) * I) :=
    (norm_mul_exp_arg_mul_I w).symm
  have hrot : (exp (-((θ : ℂ) * I)) * w).im = ‖w‖ * Real.sin (arg w - θ) := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
    rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ← norm_mul_cos_arg w,
      ← norm_mul_sin_arg w]
    have e : Real.cos (-θ) * (‖w‖ * Real.sin (arg w)) +
        Real.sin (-θ) * (‖w‖ * Real.cos (arg w)) = ‖w‖ * Real.sin (arg w - θ) := by
      rw [Real.sin_sub, Real.cos_neg, Real.sin_neg]
      ring
    rw [e]
  have hpow : (w ^ p).im = ‖w‖ ^ p * Real.sin (p * arg w) := by
    conv_lhs => rw [hwrep]
    rw [mul_pow, ← Complex.ofReal_pow, ← exp_nat_mul]
    rw [show (p : ℂ) * ((arg w : ℂ) * I) = ((p * arg w : ℝ) : ℂ) * I by push_cast; ring]
    rw [mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hpθ : (p : ℝ) * arg w ≤ Real.pi := by
    rw [← hp, mul_comm θ]
    exact mul_le_mul_of_nonneg_left harg.2 hp0.le
  refine ⟨?_, fun h3 h4 => ?_⟩
  · rw [hpow]
    exact mul_nonneg (pow_nonneg (norm_nonneg w) p)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp0.le harg.1) hpθ)
  · have hargpos : 0 < arg w := by
      refine lt_of_le_of_ne harg.1 ?_
      intro h0
      have him0 : w.im = 0 := (arg_eq_zero_iff.mp h0.symm).2
      linarith
    have hltθ : arg w < θ := by
      rcases lt_or_eq_of_le harg.2 with h | h
      · exact h
      · rw [h, sub_self, Real.sin_zero, mul_zero] at hrot
        linarith
    have hsin : 0 < Real.sin (p * arg w) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact mul_pos hp0 hargpos
      · rw [← hp, mul_comm θ]
        exact mul_lt_mul_of_pos_left hltθ hp0
    rw [hpow]
    exact mul_pos (pow_pos hnorm p) hsin

end Complex

end
