module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SymmetricCutoff
public import DifferentialGeometry.Topology.VectorField.CollarExtension

@[expose] public section

open scoped ContDiff

namespace Real.smoothTransition

@[simp] theorem half : Real.smoothTransition ((2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by
  rw [Real.smoothTransition, div_eq_iff (pos_denom _).ne']
  rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
  ring

theorem eq_half_iff {x : ℝ} : Real.smoothTransition x = (2 : ℝ)⁻¹ ↔ x = (2 : ℝ)⁻¹ := by
  constructor
  · intro h
    have heq : expNegInvGlue x = expNegInvGlue (1 - x) := by
      rw [Real.smoothTransition, div_eq_iff (pos_denom x).ne'] at h
      linarith
    have hp : 0 < expNegInvGlue x := by linarith [pos_denom x]
    have hx : 0 < x := by
      by_contra hx
      rw [expNegInvGlue.zero_of_nonpos (not_lt.mp hx)] at hp
      exact lt_irrefl 0 hp
    have hy : 0 < 1 - x := by
      by_contra hy
      rw [heq, expNegInvGlue.zero_of_nonpos (not_lt.mp hy)] at hp
      exact lt_irrefl 0 hp
    simp only [expNegInvGlue, ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr hy)] at heq
    have hi := inv_injective (neg_injective (Real.exp_injective heq))
    linarith
  · rintro rfl
    exact half

theorem hasDerivAt_half : HasDerivAt Real.smoothTransition 2 ((2 : ℝ)⁻¹) := by
  have he : HasDerivAt expNegInvGlue (4 * expNegInvGlue ((2 : ℝ)⁻¹)) ((2 : ℝ)⁻¹) := by
    convert! DifferentialGeometry.VectorField.hasDerivAt_expNegInvGlue ((2 : ℝ)⁻¹) using 1
    norm_num
  have he' : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (-(4 * expNegInvGlue ((2 : ℝ)⁻¹))) ((2 : ℝ)⁻¹) := by
    convert! (DifferentialGeometry.VectorField.hasDerivAt_expNegInvGlue (1 - (2 : ℝ)⁻¹)).comp ((2 : ℝ)⁻¹)
      ((hasDerivAt_id ((2 : ℝ)⁻¹)).const_sub 1) using 1
    norm_num [Function.comp_def]
  have h := he.div (he.add he') (pos_denom ((2 : ℝ)⁻¹)).ne'
  have hp : expNegInvGlue ((2 : ℝ)⁻¹) ≠ 0 :=
    (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).ne'
  change HasDerivAt (fun x => expNegInvGlue x /
    (expNegInvGlue x + expNegInvGlue (1 - x))) 2 ((2 : ℝ)⁻¹)
  convert! h using 1
  simp only [Pi.add_apply]
  rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num]
  field_simp [hp]
  ring

@[simp] theorem deriv_half : deriv Real.smoothTransition ((2 : ℝ)⁻¹) = 2 :=
  hasDerivAt_half.deriv

open scoped Topology

theorem hasCompactSupport_deriv : HasCompactSupport (_root_.deriv Real.smoothTransition) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
  intro t ht
  constructor
  · by_contra h
    have heq : Real.smoothTransition =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (not_le.mp h)] with u hu
      exact Real.smoothTransition.zero_of_nonpos hu.le
    exact ht (by simpa only [deriv_const] using heq.deriv_eq)
  · by_contra h
    have heq : Real.smoothTransition =ᶠ[nhds t] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [lt_mem_nhds (not_le.mp h)] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    exact ht (by simpa only [deriv_const] using heq.deriv_eq)

end Real.smoothTransition

namespace Real

noncomputable def smoothAbs (ε x : ℝ) : ℝ :=
  x + 2 * ∫ t in x..ε, smoothTransition ((ε - t) / (2 * ε))

namespace smoothAbs

private theorem contDiff_integrand (ε : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => smoothTransition ((ε - t) / (2 * ε))) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (2 * ε))

theorem hasDerivAt (ε x : ℝ) :
    HasDerivAt (smoothAbs ε) (1 - 2 * smoothTransition ((ε - x) / (2 * ε))) x := by
  have hc := (contDiff_integrand ε).continuous
  have hi := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x ε)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert! (hasDerivAt_id x).add (hi.const_mul 2) using 1
  ring

theorem deriv (ε x : ℝ) :
    _root_.deriv (smoothAbs ε) x = 1 - 2 * smoothTransition ((ε - x) / (2 * ε)) :=
  (hasDerivAt ε x).deriv

theorem contDiff (ε : ℝ) : ContDiff ℝ ∞ (smoothAbs ε) := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun x => (hasDerivAt ε x).differentiableAt, ?_⟩
  have h : _root_.deriv (smoothAbs ε) =
      fun x => 1 - 2 * smoothTransition ((ε - x) / (2 * ε)) := funext (deriv ε)
  rw [h]
  exact contDiff_const.sub (contDiff_const.mul (contDiff_integrand ε))

theorem deriv_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    _root_.deriv (smoothAbs ε) x = 0 ↔ x = 0 := by
  rw [deriv]
  constructor
  · intro h
    have hhalf : smoothTransition ((ε - x) / (2 * ε)) = (2 : ℝ)⁻¹ := by linarith
    have heq := smoothTransition.eq_half_iff.mp hhalf
    field_simp [hε] at heq
    linarith
  · rintro rfl
    have heq : (ε - 0) / (2 * ε) = (2 : ℝ)⁻¹ := by field_simp [hε]; ring
    rw [heq, smoothTransition.half]
    norm_num

theorem abs_deriv_le_one (ε x : ℝ) : |_root_.deriv (smoothAbs ε) x| ≤ 1 := by
  rw [deriv, abs_le]
  constructor <;> linarith [smoothTransition.nonneg ((ε - x) / (2 * ε)),
    smoothTransition.le_one ((ε - x) / (2 * ε))]

theorem lipschitzWith (ε : ℝ) : LipschitzWith 1 (smoothAbs ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le ((contDiff ε).differentiable (by simp))
  intro x
  exact NNReal.coe_le_coe.mp (by simpa using abs_deriv_le_one ε x)

theorem hasDerivAt_deriv_zero {ε : ℝ} (hε : ε ≠ 0) :
    HasDerivAt (_root_.deriv (smoothAbs ε)) (2 / ε) 0 := by
  have ha : HasDerivAt (fun x : ℝ => (ε - x) / (2 * ε)) (-1 / (2 * ε)) 0 :=
    ((hasDerivAt_id 0).const_sub ε).div_const (2 * ε)
  have heq : (ε - 0) / (2 * ε) = (2 : ℝ)⁻¹ := by field_simp [hε]; ring
  have hh : HasDerivAt smoothTransition 2 ((ε - 0) / (2 * ε)) := by
    rw [heq]
    exact smoothTransition.hasDerivAt_half
  have hd := ((hh.comp 0 ha).const_mul 2).const_sub 1
  convert! hd using 1
  · funext x
    exact deriv ε x
  · field_simp

theorem deriv_deriv_zero {ε : ℝ} (hε : ε ≠ 0) :
    _root_.deriv (_root_.deriv (smoothAbs ε)) 0 = 2 / ε :=
  (hasDerivAt_deriv_zero hε).deriv

theorem convexOn {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ Set.univ (smoothAbs ε) := by
  apply Monotone.convexOn_univ_of_deriv ((contDiff ε).differentiable (by simp))
  intro x y hxy
  rw [deriv, deriv]
  have h := smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hxy ε) (by positivity : 0 ≤ 2 * ε))
  linarith

private theorem eq_self_of_le_aux {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    smoothAbs ε x = x := by
  have hi : (∫ t in x..ε, smoothTransition ((ε - t) / (2 * ε))) = 0 := by
    calc
      _ = ∫ _ in x..ε, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_ge hx] at ht
        exact smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (by positivity))
      _ = 0 := by simp
  simp [smoothAbs, hi]

theorem neg {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) : smoothAbs ε (-x) = smoothAbs ε x := by
  have hd (y : ℝ) : HasDerivAt (fun z => smoothAbs ε (-z) - smoothAbs ε z) 0 y := by
    have harg : (ε - -y) / (2 * ε) = 1 - (ε - y) / (2 * ε) := by
      field_simp [hε]
      ring
    convert! ((hasDerivAt ε (-y)).comp y (hasDerivAt_neg y)).sub (hasDerivAt ε y) using 1
    rw [harg, DifferentialGeometry.Analysis.smoothTransition_one_sub]
    ring
  have h := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  have hz : smoothAbs ε (-x) - smoothAbs ε x = 0 := by simpa using h
  exact sub_eq_zero.mp hz

theorem eq_abs_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) : smoothAbs ε x = |x| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact eq_self_of_le_aux hε hx
  · rw [abs_of_neg hx0] at hx ⊢
    rw [← neg hε.ne' x]
    exact eq_self_of_le_aux hε hx

theorem eq_self_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : smoothAbs ε x = x :=
  (eq_abs_of_le hε (hx.trans (le_abs_self x))).trans (abs_of_nonneg (hε.le.trans hx))

theorem eq_neg_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) : smoothAbs ε x = -x := by
  have hx0 : x ≤ 0 := by linarith
  rw [eq_abs_of_le hε (by rw [abs_of_nonpos hx0]; linarith), abs_of_nonpos hx0]

theorem abs {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) : smoothAbs ε |x| = smoothAbs ε x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, neg hε]

theorem sub_abs_mem_Icc {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothAbs ε x - |x| ∈ Set.Icc 0 (2 * ε) := by
  by_cases hx : ε ≤ |x|
  · rw [eq_abs_of_le hε hx, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · have hxε : |x| ≤ ε := (not_le.mp hx).le
    have hl := (lipschitzWith ε).dist_le_mul |x| ε
    rw [abs hε.ne', eq_self_of_le hε le_rfl] at hl
    have hb : |smoothAbs ε x - ε| ≤ ε - |x| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
        abs_of_nonpos (sub_nonpos.mpr hxε), neg_sub] using hl
    have h := abs_le.mp hb
    constructor <;> linarith [abs_nonneg x]

theorem mul_left (a ε x : ℝ) : smoothAbs (a * ε) (a * x) = a * smoothAbs ε x := by
  by_cases ha : a = 0
  · subst a
    simp [smoothAbs]
  have harg (t : ℝ) : (a * ε - a * t) / (2 * (a * ε)) = (ε - t) / (2 * ε) := by
    rw [← mul_sub, show 2 * (a * ε) = a * (2 * ε) by ring,
      mul_div_mul_left _ _ ha]
  have hi := intervalIntegral.smul_integral_comp_mul_left
    (a := x) (b := ε) (fun t : ℝ => smoothTransition ((a * ε - t) / (2 * (a * ε)))) a
  simp only [harg, smul_eq_mul] at hi
  unfold smoothAbs
  rw [← hi]
  ring

theorem div (ε x a : ℝ) : smoothAbs (ε / a) (x / a) = smoothAbs ε x / a := by
  simpa only [div_eq_mul_inv, mul_comm] using smoothAbs.mul_left a⁻¹ ε x

theorem deriv_pos {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    0 < _root_.deriv (smoothAbs ε) x := by
  have hmono := (convexOn hε).monotoneOn_deriv
    (fun y _ => (contDiff ε).differentiable (by simp) y)
  have hz : _root_.deriv (smoothAbs ε) 0 = 0 := (deriv_eq_zero_iff hε.ne' 0).mpr rfl
  have hn : 0 ≤ _root_.deriv (smoothAbs ε) x := by
    simpa only [hz] using hmono (Set.mem_univ 0) (Set.mem_univ x) hx.le
  exact lt_of_le_of_ne hn (Ne.symm (fun h => hx.ne' ((deriv_eq_zero_iff hε.ne' x).mp h)))

theorem strictMonoOn_Ici {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (smoothAbs ε) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff ε).continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_pos hε hx

theorem image_Ici {ε : ℝ} (hε : 0 < ε) :
    smoothAbs ε '' Set.Ici 0 = Set.Ici (smoothAbs ε 0) := by
  apply (contDiff ε).continuous.continuousOn.image_Ici_of_monotoneOn (strictMonoOn_Ici hε).monotoneOn
  apply Filter.tendsto_id.congr'
  filter_upwards [Filter.eventually_ge_atTop ε] with x hx
  exact (eq_self_of_le hε hx).symm

theorem pos_zero {ε : ℝ} (hε : 0 < ε) : 0 < smoothAbs ε 0 := by
  have hi : 0 < ∫ t : ℝ in 0..ε, smoothTransition ((ε - t) / (2 * ε)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((contDiff_integrand ε).continuous.intervalIntegrable 0 ε) ?_ hε
    intro t ht
    exact smoothTransition.pos_of_pos (div_pos (sub_pos.mpr ht.2) (by positivity))
  unfold smoothAbs
  linarith

theorem apply_zero_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : smoothAbs ε 0 ≤ smoothAbs ε x := by
  have h := (strictMonoOn_Ici hε).monotoneOn (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show |x| ∈ Set.Ici 0 from abs_nonneg x) (abs_nonneg x)
  rwa [abs hε.ne'] at h

theorem pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < smoothAbs ε x :=
  (pos_zero hε).trans_le (apply_zero_le hε x)

end smoothAbs

end Real

namespace DifferentialGeometry.VectorField

theorem deriv_collarTransition_nonneg (t : ℝ) : 0 ≤ deriv collarTransition t :=
  monotone_collarTransition.deriv_nonneg

end DifferentialGeometry.VectorField

section CriticalPointPerturbation

open scoped ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fderiv_add_prod_mul_ne_zero {q η : E → ℝ} {φ ψ : G → ℝ} {x : E} {y : G}
    (hq : DifferentiableAt ℝ q x) (hη : DifferentiableAt ℝ η x)
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y)
    (hsmall : |ψ y| * ‖fderiv ℝ η x‖ < ‖fderiv ℝ q x‖) :
    fderiv ℝ (fun p : E × G => q p.1 + φ p.2 + η p.1 * ψ p.2) (x, y) ≠ 0 := by
  have hF : DifferentiableAt ℝ
      (fun p : E × G => q p.1 + φ p.2 + η p.1 * ψ p.2) (x, y) :=
    ((hq.comp (x, y) differentiableAt_fst).add
      (hφ.comp (x, y) differentiableAt_snd)).add
        ((hη.comp (x, y) differentiableAt_fst).mul
          (hψ.comp (x, y) differentiableAt_snd))
  intro hz
  have hrestricted := hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  have hexplicit := (hq.hasFDerivAt.add_const (φ y)).add (hη.hasFDerivAt.mul_const (ψ y))
  have heq : fderiv ℝ q x + ψ y • fderiv ℝ η x = 0 := by
    simpa only [hz, ContinuousLinearMap.zero_comp] using hexplicit.unique hrestricted
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left heq)
  simp only [norm_neg, norm_smul, Real.norm_eq_abs] at hnorm
  exact (ne_of_lt hsmall) hnorm.symm

theorem exists_pos_forall_fderiv_add_const_smul_ne_zero {q η : E → F} {K : Set E}
    (hK : IsCompact K) (hq : ∀ x ∈ K, ContDiffAt ℝ 1 q x)
    (hη : ∀ x ∈ K, ContDiffAt ℝ 1 η x)
    (hregular : ∀ x ∈ K, fderiv ℝ q x ≠ 0) :
    ∃ ε > 0, ∀ x ∈ K, ∀ s : ℝ, |s| ≤ ε →
      fderiv ℝ (fun z => q z + s • η z) x ≠ 0 := by
  have hcq : ContinuousOn (fun x => ‖fderiv ℝ q x‖) K :=
    fun x hx => ((hq x hx).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  have hcη : ContinuousOn (fderiv ℝ η) K :=
    fun x hx => ((hη x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨μ, hμ, hμq⟩ := hK.exists_forall_le' hcq (fun x hx => norm_pos_iff.mpr (hregular x hx))
  obtain ⟨B, hB, hBη⟩ := (hK.image_of_continuousOn hcη).isBounded.exists_pos_norm_le
  refine ⟨μ / (2 * B), by positivity, ?_⟩
  intro x hx s hs hz
  have hηB : ‖fderiv ℝ η x‖ ≤ B := hBη _ (Set.mem_image_of_mem _ hx)
  have hsmall : |s| * ‖fderiv ℝ η x‖ < ‖fderiv ℝ q x‖ := by
    calc
      _ ≤ |s| * B := mul_le_mul_of_nonneg_left hηB (abs_nonneg _)
      _ ≤ μ / 2 := by
        have h := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hs
        nlinarith
      _ < μ := by linarith
      _ ≤ ‖fderiv ℝ q x‖ := hμq x hx
  have hderiv := ((hq x hx).differentiableAt one_ne_zero).hasFDerivAt.add
    (((hη x hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul s)
  have heq : fderiv ℝ q x + s • fderiv ℝ η x = 0 := by
    rw [← hderiv.fderiv]
    exact hz
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left heq)
  simp only [norm_neg, norm_smul, Real.norm_eq_abs] at hnorm
  exact (ne_of_lt hsmall) hnorm.symm

private theorem abs_translated_smoothAbs_sub_le {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    |a / 2 + Real.smoothAbs (a / 2) (u - a / 2) - u| ≤ 2 * a := by
  have hs := Real.smoothAbs.sub_abs_mem_Icc (by linarith : 0 < a / 2) (u - a / 2)
  have hnorm : |u - a / 2| ≤ u + a / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  apply abs_le.mpr
  constructor <;> linarith [hs.1, hs.2, le_abs_self (u - a / 2)]

theorem exists_pos_forall_fderiv_add_smoothAbs_ne_zero {q η : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hq : ∀ x ∈ K, ContDiffAt ℝ 1 q x)
    (hη : ∀ x ∈ K, ContDiffAt ℝ 1 η x)
    (hregular : ∀ x ∈ K, fderiv ℝ q x ≠ 0) :
    ∃ δ > 0, ∀ a ∈ Set.Ioc 0 δ, ∀ p ∈ K ×ˢ Set.Ici 0,
      fderiv ℝ (fun z : E × ℝ => q z.1 + z.2 + η z.1 *
        (a / 2 + Real.smoothAbs (a / 2) (z.2 - a / 2) - z.2)) p ≠ 0 := by
  obtain ⟨ε, hε, hεreg⟩ := exists_pos_forall_fderiv_add_const_smul_ne_zero hK hq hη hregular
  refine ⟨ε / 2, by positivity, ?_⟩
  intro a ha p hp
  let ψ := fun u => a / 2 + Real.smoothAbs (a / 2) (u - a / 2) - u
  have hsmall : |ψ p.2| ≤ ε :=
    (abs_translated_smoothAbs_sub_le ha.1 hp.2).trans (by linarith [ha.2])
  have hscalar := hεreg p.1 hp.1 (ψ p.2) hsmall
  have hψ : DifferentiableAt ℝ ψ p.2 :=
    ((differentiableAt_const (a / 2)).add
      (((Real.smoothAbs.contDiff (a / 2)).differentiable (by simp) _).comp p.2
        (differentiableAt_id.sub_const (a / 2)))).sub differentiableAt_id
  have hq' := (hq p.1 hp.1).differentiableAt one_ne_zero
  have hη' := (hη p.1 hp.1).differentiableAt one_ne_zero
  have hF : DifferentiableAt ℝ
      (fun z : E × ℝ => q z.1 + z.2 + η z.1 * ψ z.2) p :=
    ((hq'.comp p differentiableAt_fst).add differentiableAt_snd).add
      ((hη'.comp p differentiableAt_fst).mul (hψ.comp p differentiableAt_snd))
  intro hz
  have hrestricted := hF.hasFDerivAt.comp p.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  rw [hz, ContinuousLinearMap.zero_comp] at hrestricted
  change HasFDerivAt (fun z => q z + p.2 + η z * ψ p.2) 0 p.1 at hrestricted
  have heq : (fun z => q z + p.2 + η z * ψ p.2) =
      (fun z => (q z + ψ p.2 • η z) + p.2) := by
    funext z
    simp only [smul_eq_mul]
    ring
  rw [heq] at hrestricted
  exact hscalar (((hq'.add (hη'.const_smul (ψ p.2))).hasFDerivAt.add_const p.2).unique
    hrestricted)

end CriticalPointPerturbation
