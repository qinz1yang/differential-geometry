module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Analysis.Calculus.CompositionBounds
public import DifferentialGeometry.Analysis.Calculus.SecondDerivativeComposition
public import DifferentialGeometry.Analysis.Calculus.WeightedAffineCutoff

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def scaledCutoffBlock (s : ℝ) (φ : E → ℝ) (u : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (φ (s⁻¹ • u) • u, s * φ (s⁻¹ • u))

theorem contDiff_scaledCutoffBlock {φ : E → ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) (s : ℝ) : ContDiff ℝ n (scaledCutoffBlock s φ) := by
  have h : ContDiff ℝ n (fun x : E => φ (s⁻¹ • x)) :=
    hφ.comp (contDiff_const.smul contDiff_id)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    ((h.smul contDiff_id).prodMk (contDiff_const.mul h))


omit [NormedSpace ℝ E] in
theorem scaledCutoffBlock_snd_eventuallyEq_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : F → ℝ} {r s : ℝ} (hφ : ∀ z, ‖z‖ ≤ r → φ z = 1) {u : E → F} {a : E}
    (hu : ContinuousAt u a) (ha : ‖s⁻¹ • u a‖ < r) :
    (fun y => (scaledCutoffBlock s φ (u y)).snd) =ᶠ[𝓝 a] fun _ => s := by
  have hcont : ContinuousAt (fun y => ‖s⁻¹ • u y‖) a :=
    (continuous_norm.continuousAt).comp ((continuous_const_smul s⁻¹).continuousAt.comp hu)
  filter_upwards [hcont.eventually (gt_mem_nhds ha)] with y hy
  change s * φ (s⁻¹ • u y) = s
  rw [hφ _ hy.le, mul_one]

theorem scaledCutoffBlock_derivative_bounds {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {s C L₁ L₂ : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hvalue : ∀ x, φ x ∈ Set.Icc 0 1)
    (hsupport : tsupport φ ⊆ Metric.closedBall 0 C)
    (hfirst : ∀ x, ‖fderiv ℝ φ x‖ ≤ L₁)
    (hsecond : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ L₂) (x : E) :
    ‖fderiv ℝ (scaledCutoffBlock s φ) x‖ ≤ 1 + (C + 1) * L₁ ∧
      ‖fderiv ℝ (fderiv ℝ (scaledCutoffBlock s φ)) x‖ ≤
        (2 * L₁ + (C + 1) * L₂) / s := by
  let S : E →L[ℝ] E := s⁻¹ • ContinuousLinearMap.id ℝ E
  let ψ : E → ℝ := φ ∘ S
  let L : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  let b : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, s)
  have hS : ‖S‖ ≤ s⁻¹ := by
    rw [show S = s⁻¹ • ContinuousLinearMap.id ℝ E from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hs.le)).trans_eq
      (mul_one _)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro y
    change ‖WithLp.toLp 2 (y, (0 : ℝ))‖ ≤ 1 * ‖y‖
    simp
  have hb : ‖b‖ = s := by
    rw [show b = WithLp.toLp 2 ((0 : E), s) from rfl, WithLp.norm_toLp_snd,
      Real.norm_eq_abs, abs_of_pos hs]
  have hψ : ContDiff ℝ 2 ψ := hφ.comp S.contDiff
  have hψderiv (y : E) := linear_precomp_derivative_bounds S hφ (inv_nonneg.mpr hs.le)
    hL₁ hL₂ hS hfirst hsecond y
  have hψsupport : ∀ y ∈ tsupport ψ, ‖L y + b‖ ≤ s * (C + 1) := by
    intro y hy
    have hz := hsupport (tsupport_comp_subset_preimage φ S.continuous hy)
    have hz' : s⁻¹ * ‖y‖ ≤ C := by
      simpa only [Metric.mem_closedBall, dist_zero_right, S, smul_apply,
        ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs)] using hz
    have hy' : ‖y‖ ≤ s * C := by
      have hh := mul_le_mul_of_nonneg_left hz' hs.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hh
    have hLy : ‖L y‖ = ‖y‖ := WithLp.norm_toLp_fst 2 E ℝ y
    have hh := norm_add_le (L y) b
    rw [hLy, hb] at hh
    nlinarith
  have hh := weighted_affine_cutoff_derivative_bounds L b hψ (M := 1) (by norm_num)
    (mul_nonneg hs.le (by linarith)) (mul_nonneg hL₁ (inv_nonneg.mpr hs.le))
    (mul_nonneg hL₂ (sq_nonneg s⁻¹))
    (fun y => by simpa only [ψ, Function.comp_apply, abs_of_nonneg (hvalue (S y)).1]
      using (hvalue (S y)).2)
    (fun y => (hψderiv y).1) (fun y => (hψderiv y).2) hψsupport x
  have heq : (fun y => ψ y • (L y + b)) = scaledCutoffBlock s φ := by
    funext y
    apply (WithLp.equiv 2 (E × ℝ)).injective
    simp [ψ, S, L, b, scaledCutoffBlock, mul_comm]
  dsimp only at hh
  rw [heq] at hh
  have h1 : L₁ * s⁻¹ * (s * (C + 1)) = (C + 1) * L₁ := by field_simp
  have h2 : L₂ * s⁻¹ ^ 2 * (s * (C + 1)) = (C + 1) * L₂ / s := by field_simp
  rw [h1, h2] at hh
  have h3 := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2 * (L₁ * s⁻¹) by positivity)
  constructor
  · nlinarith [hh.1]
  · calc
      _ ≤ 2 * (L₁ * s⁻¹) + (C + 1) * L₂ / s := by nlinarith [hh.2]
      _ = _ := by ring

theorem scaledCutoffBlock_c1_comp_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {s C L₁ L₂ : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hvalue : ∀ y, φ y ∈ Set.Icc 0 1)
    (hsupport : tsupport φ ⊆ Metric.closedBall 0 C)
    (hfirst : ∀ y, ‖fderiv ℝ φ y‖ ≤ L₁)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ L₂)
    {U V : X → E} {x : X} (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hclose : ‖U x - V x‖ ≤ ε) (hDclose : ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ ε)
    (hDV : ‖fderiv ℝ V x‖ ≤ L) :
    max ‖scaledCutoffBlock s φ (U x) - scaledCutoffBlock s φ (V x)‖
      ‖fderiv ℝ (scaledCutoffBlock s φ ∘ U) x -
        fderiv ℝ (scaledCutoffBlock s φ ∘ V) x‖ ≤
      (1 + (C + 1) * L₁ + (2 * L₁ + (C + 1) * L₂) / s * L) * ε := by
  have hW := contDiff_scaledCutoffBlock hφ s
  have hDW : Differentiable ℝ (fderiv ℝ (scaledCutoffBlock s φ)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  have hb (y : E) := scaledCutoffBlock_derivative_bounds hφ hs hC hL₁ hL₂
    hvalue hsupport hfirst hsecond y
  exact c1_comp_sub_le_of_derivative_bounds (hW.differentiable (by norm_num)) hDW hU hV
    (by positivity) (by positivity) hL hε (fun y => (hb y).1) (fun y => (hb y).2)
    hclose hDclose hDV


theorem scaledCutoffBlock_arg_norm_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → ℝ} {s e M r : ℝ} (hs : 0 < s)
    (he : e < s) {η u : F} (hη : ‖η‖ ≤ M)
    (hclose : ‖(WithLp.toLp 2 (s • η, s) : WithLp 2 (F × ℝ)) - scaledCutoffBlock s φ u‖ < e)
    (hr : M + e / s ≤ r * (1 - e / s)) : ‖s⁻¹ • u‖ < r := by
  set m := φ (s⁻¹ • u) with hm
  have hdiff : (WithLp.toLp 2 (s • η, s) : WithLp 2 (F × ℝ)) - scaledCutoffBlock s φ u =
      WithLp.toLp 2 (s • η - m • u, s - s * m) := rfl
  rw [hdiff] at hclose
  have hsnd : ‖s - s * m‖ < e :=
    lt_of_le_of_lt (WithLp.norm_snd_le (x := WithLp.toLp 2 (s • η - m • u, s - s * m))) hclose
  have hfst : ‖s • η - m • u‖ < e :=
    lt_of_le_of_lt (WithLp.norm_fst_le (x := WithLp.toLp 2 (s • η - m • u, s - s * m))) hclose
  rw [Real.norm_eq_abs] at hsnd
  have hes : e / s < 1 := (div_lt_one hs).mpr he
  have hm1 : 1 - e / s < m := by
    have h1 : s * (1 - m) < e := by
      have := (abs_lt.mp hsnd).2
      linarith
    have h2 : 1 - m < e / s := by
      rw [lt_div_iff₀ hs]
      linarith
    linarith
  have hm0 : 0 < m := by linarith
  have hsη : ‖s • η‖ ≤ s * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hη hs.le
  have hmu : m * ‖u‖ < s * M + e := by
    have h1 : ‖m • u‖ ≤ ‖s • η‖ + ‖s • η - m • u‖ := by
      have := norm_sub_le (s • η) (s • η - m • u)
      rwa [sub_sub_cancel] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0] at h1
    linarith
  have hgoal : ‖s⁻¹ • u‖ = ‖u‖ / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div]
  rw [hgoal, div_lt_iff₀ hs]
  have hk : 0 < 1 - e / s := by linarith
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have h1 : (1 - e / s) * ‖u‖ ≤ m * ‖u‖ := mul_le_mul_of_nonneg_right hm1.le hu0
  have h2 : s * M + e = s * (M + e / s) := by field_simp
  have h3 : s * (M + e / s) ≤ s * (r * (1 - e / s)) := mul_le_mul_of_nonneg_left hr hs.le
  have h4 : (1 - e / s) * ‖u‖ < (1 - e / s) * (r * s) := by nlinarith
  exact lt_of_mul_lt_mul_left h4 hk.le

end DifferentialGeometry.Analysis
