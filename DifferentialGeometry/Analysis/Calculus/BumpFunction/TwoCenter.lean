module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SymmetricCutoff

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  unfold Real.smoothTransition
  have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [this]
  have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp
  ring

theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt

noncomputable def twoCenterProfile (R t : ℝ) : ℝ :=
  Real.smoothTransition ((3 / 2 * R - t) / R)

theorem twoCenterProfile_contDiff (R : ℝ) : ContDiff ℝ ∞ (twoCenterProfile R) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub contDiff_id).div_const R)

theorem twoCenterProfile_nonneg (R t : ℝ) : 0 ≤ twoCenterProfile R t :=
  Real.smoothTransition.nonneg _

theorem twoCenterProfile_le_one (R t : ℝ) : twoCenterProfile R t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem twoCenterProfile_eq_one {R t : ℝ} (hR : 0 < R) (ht : t ≤ R / 2) :
    twoCenterProfile R t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hR]
  linarith

theorem twoCenterProfile_eq_zero {R t : ℝ} (hR : 0 < R) (ht : 3 / 2 * R ≤ t) :
    twoCenterProfile R t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le

theorem twoCenterProfile_lt_half_iff {R t : ℝ} (hR : 0 < R) :
    twoCenterProfile R t < 1 / 2 ↔ R < t := by
  by_cases h1 : t ≤ R / 2
  · rw [twoCenterProfile_eq_one hR h1]
    constructor
    · intro h; norm_num at h
    · intro h; linarith
  by_cases h2 : 3 / 2 * R ≤ t
  · rw [twoCenterProfile_eq_zero hR h2]
    constructor
    · intro _; linarith
    · intro _; norm_num
  rw [not_le] at h1 h2
  have hu0 : 0 ≤ (3 / 2 * R - t) / R := div_nonneg (by linarith) hR.le
  have hu1 : (3 / 2 * R - t) / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith
  have key : twoCenterProfile R t < 1 / 2 ↔
      (3 / 2 * R - t) / R < 1 / 2 := by
    conv_lhs => rw [← smoothTransition_half]
    exact smoothTransition_strictMonoOn.lt_iff_lt ⟨hu0, hu1⟩ (by norm_num)
  rw [key, div_lt_iff₀ hR]
  constructor <;> intro h <;> linarith

theorem twoCenterProfile_half_lt_iff {R t : ℝ} (hR : 0 < R) :
    1 / 2 < twoCenterProfile R t ↔ t < R := by
  by_cases h1 : t ≤ R / 2
  · rw [twoCenterProfile_eq_one hR h1]
    constructor
    · intro _; linarith
    · intro _; norm_num
  by_cases h2 : 3 / 2 * R ≤ t
  · rw [twoCenterProfile_eq_zero hR h2]
    constructor
    · intro h; norm_num at h
    · intro h; linarith
  rw [not_le] at h1 h2
  have hu0 : 0 ≤ (3 / 2 * R - t) / R := div_nonneg (by linarith) hR.le
  have hu1 : (3 / 2 * R - t) / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith
  have key : 1 / 2 < twoCenterProfile R t ↔
      1 / 2 < (3 / 2 * R - t) / R := by
    conv_lhs => rw [← smoothTransition_half]
    exact smoothTransition_strictMonoOn.lt_iff_lt (by norm_num) ⟨hu0, hu1⟩
  rw [key, lt_div_iff₀ hR]
  constructor <;> intro h <;> linarith

theorem twoCenterProfile_eq_half_iff {R t : ℝ} (hR : 0 < R) :
    twoCenterProfile R t = 1 / 2 ↔ t = R := by
  constructor
  · intro h
    have h1 : ¬ R < t := by
      rw [← twoCenterProfile_lt_half_iff hR, h]
      exact lt_irrefl _
    have h2 : ¬ t < R := by
      rw [← twoCenterProfile_half_lt_iff hR, h]
      exact lt_irrefl _
    exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)
  · intro h
    have h1 : ¬ twoCenterProfile R t < 1 / 2 := by
      rw [twoCenterProfile_lt_half_iff hR, h]
      exact lt_irrefl _
    have h2 : ¬ 1 / 2 < twoCenterProfile R t := by
      rw [twoCenterProfile_half_lt_iff hR, h]
      exact lt_irrefl _
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem twoCenterProfile_half_le_iff {R t : ℝ} (hR : 0 < R) :
    1 / 2 ≤ twoCenterProfile R t ↔ t ≤ R := by
  rw [← not_lt, twoCenterProfile_lt_half_iff hR, not_lt]

theorem twoCenterProfile_le_half_iff {R t : ℝ} (hR : 0 < R) :
    twoCenterProfile R t ≤ 1 / 2 ↔ R ≤ t := by
  rw [← not_lt, twoCenterProfile_half_lt_iff hR, not_lt]

private theorem smoothTransition_hasDerivAt_aux (x : ℝ) :
    HasDerivAt Real.smoothTransition
      ((expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have hE : ∀ y : ℝ, HasDerivAt expNegInvGlue (expNegInvGlue y * y⁻¹ ^ 2) y := by
    intro y
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (p := (1 : Polynomial ℝ)) y
    simpa [pow_two, Polynomial.derivative_one, mul_comm, mul_left_comm, mul_assoc] using h
  have h2 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(expNegInvGlue (1 - x) * (1 - x)⁻¹ ^ 2)) x := by
    have h3 := hE (1 - x)
    have hneg : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := (hasDerivAt_id x).const_sub 1
    have := h3.comp x hneg
    simpa [Function.comp_def] using this
  have hden : HasDerivAt (fun y : ℝ => expNegInvGlue y + expNegInvGlue (1 - y))
      (expNegInvGlue x * x⁻¹ ^ 2 + -(expNegInvGlue (1 - x) * (1 - x)⁻¹ ^ 2)) x :=
    (hE x).add h2
  have hden_ne : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  have hτ := (hE x).div hden hden_ne
  have hτ' : HasDerivAt Real.smoothTransition
      (((expNegInvGlue x * x⁻¹ ^ 2) * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (expNegInvGlue x * x⁻¹ ^ 2 + -(expNegInvGlue (1 - x) * (1 - x)⁻¹ ^ 2))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    hτ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)
  convert hτ' using 1
  ring

private theorem smoothTransition_deriv_pos_aux {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < deriv Real.smoothTransition x := by
  rw [(smoothTransition_hasDerivAt_aux x).deriv]
  have hE1 : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
  have hE2 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
  have hx2 : 0 < x⁻¹ ^ 2 := by positivity
  have hx3 : 0 < (1 - x)⁻¹ ^ 2 := by
    have : 0 < 1 - x := by linarith
    positivity
  positivity

theorem twoCenterProfile_hasDerivAt_neg {R : ℝ} (hR : 0 < R) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (twoCenterProfile R) d R := by
  have hlin : HasDerivAt (fun t : ℝ => (3 / 2 * R - t) / R) ((-1) / R) R :=
    ((hasDerivAt_id R).const_sub (3 / 2 * R)).div_const R
  have hpt : (3 / 2 * R - R) / R = 1 / 2 := by field_simp; ring
  have hD := smoothTransition_hasDerivAt_aux (1 / 2 : ℝ)
  have hDpos : 0 < deriv Real.smoothTransition (1 / 2) :=
    smoothTransition_deriv_pos_aux (by norm_num) (by norm_num)
  rw [hD.deriv] at hDpos
  have hD' : HasDerivAt Real.smoothTransition
      ((expNegInvGlue (1 / 2) * expNegInvGlue (1 - 1 / 2) *
        ((1 / 2 : ℝ)⁻¹ ^ 2 + (1 - 1 / 2)⁻¹ ^ 2)) /
        (expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2)) ^ 2)
      ((fun t : ℝ => (3 / 2 * R - t) / R) R) := by
    simp only [hpt]
    exact hD
  refine ⟨_, ?_, HasDerivAt.comp (h := fun t : ℝ => (3 / 2 * R - t) / R) R hD' hlin⟩
  have : (-1 : ℝ) / R < 0 := by
    rw [div_neg_iff]
    right
    exact ⟨by norm_num, hR⟩
  exact mul_neg_of_pos_of_neg hDpos this

noncomputable def twoCenterRadial (c : E) (R : ℝ) (x : E) : ℝ :=
  twoCenterProfile R ‖x - c‖

omit [InnerProductSpace ℝ E] in
theorem twoCenterRadial_nonneg (c : E) (R : ℝ) (x : E) :
    0 ≤ twoCenterRadial c R x := twoCenterProfile_nonneg _ _

omit [InnerProductSpace ℝ E] in
theorem twoCenterRadial_eq_zero {c : E} {R : ℝ} (hR : 0 < R)
    {x : E} (hx : 3 / 2 * R ≤ ‖x - c‖) : twoCenterRadial c R x = 0 :=
  twoCenterProfile_eq_zero hR hx

theorem twoCenterRadial_contDiff (c : E) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (twoCenterRadial c R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = c
  · have hev : twoCenterRadial c R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      have hmem : ball c (R / 2) ∈ 𝓝 x := by
        rw [hx]
        exact ball_mem_nhds c (by linarith)
      filter_upwards [hmem] with z hz
      exact twoCenterProfile_eq_one hR (mem_ball_iff_norm.1 hz).le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x - c ≠ 0 := sub_ne_zero.2 hx
    exact (twoCenterProfile_contDiff R).contDiffAt.comp x
      ((contDiffAt_norm ℝ hne).comp x (contDiffAt_id.sub contDiffAt_const))

noncomputable def twoCenterBump (c₀ c₁ : E) (R : ℝ) (x : E) : ℝ :=
  twoCenterRadial c₁ R x - twoCenterRadial c₀ R x

theorem twoCenterBump_contDiff (c₀ c₁ : E) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (twoCenterBump c₀ c₁ R) :=
  (twoCenterRadial_contDiff c₁ hR).sub (twoCenterRadial_contDiff c₀ hR)

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_swap (c₀ c₁ : E) (R : ℝ) (x : E) :
    twoCenterBump c₁ c₀ R x = -twoCenterBump c₀ c₁ R x := by
  simp only [twoCenterBump]; ring

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_cases {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    (‖x - c₀‖ ≤ 3 / 2 * R ∧
        twoCenterBump c₀ c₁ R x = -twoCenterProfile R ‖x - c₀‖) ∨
      (3 / 2 * R < ‖x - c₀‖ ∧ 0 ≤ twoCenterBump c₀ c₁ R x) := by
  by_cases h : ‖x - c₀‖ ≤ 3 / 2 * R
  · left
    refine ⟨h, ?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub c₀ x c₁
    rw [norm_sub_rev c₀ x] at htri
    have h1 : twoCenterRadial c₁ R x = 0 := twoCenterRadial_eq_zero hR (by linarith)
    rw [twoCenterBump, h1, zero_sub, twoCenterRadial]
  · right
    rw [not_le] at h
    refine ⟨h, ?_⟩
    have h0 : twoCenterRadial c₀ R x = 0 := twoCenterRadial_eq_zero hR h.le
    simp only [twoCenterBump, h0, sub_zero]
    exact twoCenterRadial_nonneg _ _ _

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_le_neg_half_iff {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    twoCenterBump c₀ c₁ R x ≤ -1 / 2 ↔ ‖x - c₀‖ ≤ R := by
  rcases twoCenterBump_cases hR hsep x with ⟨_, h⟩ | ⟨h, h'⟩
  · rw [h, ← twoCenterProfile_half_le_iff hR]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h''; linarith
    · intro h''; linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_lt_neg_half_iff {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    twoCenterBump c₀ c₁ R x < -1 / 2 ↔ ‖x - c₀‖ < R := by
  rcases twoCenterBump_cases hR hsep x with ⟨_, h⟩ | ⟨h, h'⟩
  · rw [h, ← twoCenterProfile_half_lt_iff hR]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h''; linarith
    · intro h''; linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_eq_neg_half_iff {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    twoCenterBump c₀ c₁ R x = -1 / 2 ↔ ‖x - c₀‖ = R := by
  rcases twoCenterBump_cases hR hsep x with ⟨_, h⟩ | ⟨h, h'⟩
  · rw [h, ← twoCenterProfile_eq_half_iff hR]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h''; linarith
    · intro h''; linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_half_le_iff {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    1 / 2 ≤ twoCenterBump c₀ c₁ R x ↔ ‖x - c₁‖ ≤ R := by
  rw [← twoCenterBump_le_neg_half_iff hR (by rwa [norm_sub_rev]) x,
    twoCenterBump_swap]
  constructor <;> intro h <;> linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_half_lt_iff {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    1 / 2 < twoCenterBump c₀ c₁ R x ↔ ‖x - c₁‖ < R := by
  rw [← twoCenterBump_lt_neg_half_iff hR (by rwa [norm_sub_rev]) x,
    twoCenterBump_swap]
  constructor <;> intro h <;> linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_eq_half_iff {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    twoCenterBump c₀ c₁ R x = 1 / 2 ↔ ‖x - c₁‖ = R := by
  rw [← twoCenterBump_eq_neg_half_iff hR (by rwa [norm_sub_rev]) x,
    twoCenterBump_swap]
  constructor <;> intro h <;> linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_eq_zero_of_le {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    {x : E} (h₀ : 3 / 2 * R ≤ ‖x - c₀‖) (h₁ : 3 / 2 * R ≤ ‖x - c₁‖) :
    twoCenterBump c₀ c₁ R x = 0 := by
  simp only [twoCenterBump, twoCenterRadial, twoCenterProfile_eq_zero hR h₀,
    twoCenterProfile_eq_zero hR h₁, sub_zero]

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_eq_zero {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    {x : E} (hx : x ∉ closedBall c₀ (3 / 2 * R) ∪ closedBall c₁ (3 / 2 * R)) :
    twoCenterBump c₀ c₁ R x = 0 := by
  simp only [mem_union, mem_closedBall_iff_norm, not_or, not_le] at hx
  exact twoCenterBump_eq_zero_of_le hR hx.1.le hx.2.le

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_eq_neg_one_of_dist_le_half {c₀ c₁ : E} {R : ℝ}
    (hR : 0 < R) (hsep : 3 * R ≤ ‖c₀ - c₁‖) {x : E}
    (hx : ‖x - c₀‖ ≤ R / 2) : twoCenterBump c₀ c₁ R x = -1 := by
  rcases twoCenterBump_cases hR hsep x with ⟨hle, hf⟩ | ⟨hgt, _⟩
  · rw [hf, twoCenterProfile_eq_one hR hx]
  · linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_eq_one_of_dist_le_half {c₀ c₁ : E} {R : ℝ}
    (hR : 0 < R) (hsep : 3 * R ≤ ‖c₀ - c₁‖) {x : E}
    (hx : ‖x - c₁‖ ≤ R / 2) : twoCenterBump c₀ c₁ R x = 1 := by
  have h := twoCenterBump_eq_neg_one_of_dist_le_half (c₀ := c₁) (c₁ := c₀)
    hR (by rwa [norm_sub_rev]) hx
  rw [twoCenterBump_swap] at h
  linarith

theorem twoCenterBump_not_hasFDerivAt_zero {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) {x : E} (hx : ‖x - c₀‖ = R) :
    ¬ HasFDerivAt (twoCenterBump c₀ c₁ R) (0 : E →L[ℝ] ℝ) x := by
  intro hg
  set u : E := R⁻¹ • (x - c₀) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, hx,
      inv_mul_cancel₀ hR.ne']
  set γ : ℝ → E := fun s => c₀ + (R + s) • u with hγ_def
  have hγ0 : γ 0 = x := by
    simp only [hγ_def, hu_def, add_zero, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      add_sub_cancel]
  have hγ : HasDerivAt γ u 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add R).smul_const u).const_add c₀
    simpa [hγ_def] using this
  have hg' : HasFDerivAt (twoCenterBump c₀ c₁ R)
      (0 : E →L[ℝ] ℝ) (γ 0) := hγ0.symm ▸ hg
  have hcomp : HasDerivAt (twoCenterBump c₀ c₁ R ∘ γ) 0 0 := by
    have := hg'.comp_hasDerivAt 0 hγ
    simpa using this
  have hev : (fun s : ℝ => -twoCenterProfile R (R + s)) =ᶠ[𝓝 0]
      twoCenterBump c₀ c₁ R ∘ γ := by
    filter_upwards [Ioo_mem_nhds (show -R < (0 : ℝ) by linarith)
      (show (0 : ℝ) < R / 2 by linarith)] with s hs
    have hn0 : ‖γ s - c₀‖ = R + s := by
      simp only [hγ_def, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (by linarith [hs.1])
    have htri := norm_sub_le_norm_sub_add_norm_sub c₀ (γ s) c₁
    rw [norm_sub_rev c₀ (γ s), hn0] at htri
    have h1 : twoCenterRadial c₁ R (γ s) = 0 :=
      twoCenterRadial_eq_zero hR (by linarith [hs.2])
    change -twoCenterProfile R (R + s) = twoCenterBump c₀ c₁ R (γ s)
    rw [twoCenterBump, h1, zero_sub, twoCenterRadial, hn0]
  have hcomp' : HasDerivAt (fun s : ℝ => -twoCenterProfile R (R + s)) 0 0 :=
    hcomp.congr_of_eventuallyEq hev
  obtain ⟨d, hd, hDd⟩ := twoCenterProfile_hasDerivAt_neg hR
  have hDd' : HasDerivAt (twoCenterProfile R) d ((fun s : ℝ => R + s) 0) := by
    simpa using hDd
  have hother : HasDerivAt (fun s : ℝ => -twoCenterProfile R (R + s)) (-(d * 1)) 0 := by
    have := (hDd'.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add R)).neg
    exact this
  have := hcomp'.unique hother
  linarith

omit [InnerProductSpace ℝ E] in
theorem twoCenterBump_abs_le_one {c₀ c₁ : E} {R : ℝ} (hR : 0 < R)
    (hsep : 3 * R ≤ ‖c₀ - c₁‖) (x : E) :
    twoCenterBump c₀ c₁ R x ∈ Icc (-1) 1 := by
  have h₁ := twoCenterBump_cases hR hsep x
  have h₂ := twoCenterBump_cases (c₀ := c₁) (c₁ := c₀) hR
    (by rwa [norm_sub_rev]) x
  constructor
  · rcases h₁ with ⟨_, hf⟩ | ⟨_, hf⟩
    · rw [hf]
      have := twoCenterProfile_le_one R ‖x - c₀‖
      linarith
    · linarith
  · rcases h₁ with ⟨_, hf⟩ | ⟨_, hf⟩
    · rw [hf]
      have := twoCenterProfile_nonneg R ‖x - c₀‖
      linarith
    · rcases h₂ with ⟨_, hg⟩ | ⟨_, hg⟩
      · have hf' : twoCenterBump c₀ c₁ R x = twoCenterProfile R ‖x - c₁‖ := by
          have h := twoCenterBump_swap c₀ c₁ R x
          linarith
        rw [hf']
        exact twoCenterProfile_le_one R ‖x - c₁‖
      · have hf' : twoCenterBump c₀ c₁ R x ≤ 0 := by
          have h := twoCenterBump_swap c₀ c₁ R x
          linarith
        linarith

theorem exists_contDiff_twoCenterBump (c₀ c₁ : E) {R : ℝ}
    (hR : 0 < R) (hsep : 3 * R ≤ ‖c₀ - c₁‖) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (-1) 1) ∧
      (∀ x, f x ≤ -1 / 2 ↔ x ∈ closedBall c₀ R) ∧
      (∀ x, 1 / 2 ≤ f x ↔ x ∈ closedBall c₁ R) ∧
      (∀ x, f x = -1 / 2 ↔ ‖x - c₀‖ = R) ∧
      (∀ x, f x = 1 / 2 ↔ ‖x - c₁‖ = R) ∧
      (∀ x, ‖x - c₀‖ ≤ R / 2 → f x = -1) ∧
      (∀ x, ‖x - c₁‖ ≤ R / 2 → f x = 1) ∧
      (∀ x, ‖x - c₀‖ = R → ¬ HasFDerivAt f (0 : E →L[ℝ] ℝ) x) ∧
      (∀ x, ‖x - c₁‖ = R → ¬ HasFDerivAt f (0 : E →L[ℝ] ℝ) x) ∧
      ∀ x, 3 / 2 * R ≤ ‖x - c₀‖ → 3 / 2 * R ≤ ‖x - c₁‖ → f x = 0 := by
  refine ⟨twoCenterBump c₀ c₁ R, twoCenterBump_contDiff c₀ c₁ hR,
    twoCenterBump_abs_le_one hR hsep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [twoCenterBump_le_neg_half_iff hR hsep, mem_closedBall, dist_eq_norm]
  · intro x
    rw [twoCenterBump_half_le_iff hR hsep, mem_closedBall, dist_eq_norm]
  · intro x
    exact twoCenterBump_eq_neg_half_iff hR hsep x
  · intro x
    exact twoCenterBump_eq_half_iff hR hsep x
  · intro x
    exact twoCenterBump_eq_neg_one_of_dist_le_half hR hsep
  · intro x
    exact twoCenterBump_eq_one_of_dist_le_half hR hsep
  · intro x
    exact twoCenterBump_not_hasFDerivAt_zero hR hsep
  · intro x hx hg
    apply twoCenterBump_not_hasFDerivAt_zero (c₀ := c₁) (c₁ := c₀) hR
      (by rwa [norm_sub_rev]) (x := x) hx
    have := hg.neg
    rw [neg_zero] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact twoCenterBump_swap c₀ c₁ R y
  · intro x h₀ h₁
    exact twoCenterBump_eq_zero_of_le hR h₀ h₁

end DifferentialGeometry.Analysis
