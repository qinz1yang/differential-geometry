module

public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Ball
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.ResolventBounds
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_sq_norm_div (center : E) (r : ℝ) :
    fderiv ℝ (fun y : E ↦ ‖y - center‖ ^ 2 / r ^ 2) =
      ballCutoffArgumentFDeriv center 0 r := by
  funext x
  have h := (hasFDerivAt_ballCutoffArgument center 0 r x).sub_const 1
  simpa [ballCutoffArgument] using h.fderiv

private theorem fderiv_sq_norm_div_fderiv (center : E) (r : ℝ) :
    fderiv ℝ (ballCutoffArgumentFDeriv center 0 r) =
      fun _ ↦ ballCutoffArgumentFDeriv2 (E := E) 0 r := by
  funext x
  exact (hasFDerivAt_ballCutoffArgumentFDeriv center 0 r x).fderiv

private theorem norm_iteratedFDeriv_sq_norm_div_le
    (center x : E) {r R : ℝ} (hr : 0 < r) (hx : ‖x - center‖ ≤ R * r)
    {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y : E ↦ ‖y - center‖ ^ 2 / r ^ 2) x‖ ≤
      (max 2 (2 * R) / r) ^ i := by
  have hM : 2 ≤ max (2 : ℝ) (2 * R) := le_max_left _ _
  have hM' : 2 * R ≤ max (2 : ℝ) (2 * R) := le_max_right _ _
  have hD : 0 ≤ max (2 : ℝ) (2 * R) / r := by positivity
  obtain i | i := i
  · omega
  obtain i | i := i
  · simp only [Nat.zero_add, pow_one]
    rw [norm_iteratedFDeriv_one, fderiv_sq_norm_div]
    simp only [ballCutoffArgumentFDeriv, zero_pow (by decide : 2 ≠ 0), sub_zero,
      norm_smul, RCLike.norm_nsmul ℝ, innerSL_apply_norm, nsmul_eq_mul,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg r)]
    calc
      (r ^ 2)⁻¹ * (2 * ‖x - center‖) ≤ (r ^ 2)⁻¹ * (2 * (R * r)) := by
        gcongr
      _ = (2 * R) / r := by field_simp
      _ ≤ max 2 (2 * R) / r := div_le_div_of_nonneg_right hM' hr.le
  · rw [← norm_iteratedFDeriv_fderiv, fderiv_sq_norm_div,
      ← norm_iteratedFDeriv_fderiv, fderiv_sq_norm_div_fderiv]
    obtain i | i := i
    · rw [norm_iteratedFDeriv_zero]
      change ‖ballCutoffArgumentFDeriv2 (E := E) 0 r‖ ≤ (max 2 (2 * R) / r) ^ 2
      have hq := norm_ballCutoffArgumentFDeriv2_le (E := E) (r := 0) (by norm_num) hr
      simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hq
      refine hq.trans ?_
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      nlinarith
    · simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact pow_nonneg hD _

theorem norm_iteratedFDeriv_comp_sq_norm_div_le
    {φ : ℝ → ℝ} {n : ℕ} (hφ : ContDiff ℝ n φ)
    (center x : E) {r R B : ℝ} (hr : 0 < r) (hx : ‖x - center‖ ≤ R * r)
    (hB : ∀ j ≤ n, ‖iteratedFDeriv ℝ j φ (‖x - center‖ ^ 2 / r ^ 2)‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y : E ↦ φ (‖y - center‖ ^ 2 / r ^ 2)) x‖ ≤
      (n.factorial : ℝ) * B * (max 2 (2 * R) / r) ^ n := by
  exact norm_iteratedFDeriv_comp_le hφ
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2))
    le_rfl x hB (fun i hi _ ↦ norm_iteratedFDeriv_sq_norm_div_le center x hr hx hi)

omit [InnerProductSpace ℝ E] in
theorem ballCutoff_eq_comp_sq_norm_div (center : E) (r : ℝ) :
    ballCutoff center r (2 * r) =
      fun x ↦ Calculus.Cutoff.Profile.value (1 + (‖x - center‖ ^ 2 / r ^ 2 - 1) / 3) := by
  by_cases hr : r = 0
  · subst r
    funext x
    norm_num [ballCutoff, ballCutoffArgument, Calculus.Cutoff.Profile.one_of_le_one]
  funext x
  unfold ballCutoff ballCutoffArgument
  congr 1
  have hden : (2 * r) ^ 2 - r ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hr]
  field_simp
  ring

private def scaledProfile (t : ℝ) : ℝ := Calculus.Cutoff.Profile.value (1 + (t - 1) / 3)

private theorem scaledProfile_contDiff : ContDiff ℝ ∞ scaledProfile :=
  Calculus.Cutoff.Profile.contDiff.comp
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const 3))

private theorem scaledProfile_one {t : ℝ} (ht : t ≤ 1) : scaledProfile t = 1 :=
  Calculus.Cutoff.Profile.one_of_le_one (by linarith)

private theorem scaledProfile_zero {t : ℝ} (ht : 4 ≤ t) : scaledProfile t = 0 :=
  Calculus.Cutoff.Profile.zero_of_two_le (by linarith)

private theorem scaledProfile_fderiv_hasCompactSupport :
    HasCompactSupport (fderiv ℝ scaledProfile) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 4))
  intro t ht
  by_cases h1 : t < 1
  · have heq : scaledProfile =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with s hs
      exact scaledProfile_one hs.le
    rw [heq.fderiv_eq, fderiv_const_apply]
  · have h4 : 4 < t := by
      by_contra! h4
      exact ht ⟨le_of_not_gt h1, h4⟩
    have heq : scaledProfile =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h4] with s hs
      exact scaledProfile_zero hs.le
    rw [heq.fderiv_eq, fderiv_const_apply]

private theorem exists_scaledProfile_jet_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ n, ∀ t, ‖iteratedFDeriv ℝ j scaledProfile t‖ ≤ B := by
  obtain ⟨B, -, hb⟩ := scaledProfile_fderiv_hasCompactSupport.exists_bound_iteratedFDeriv
    (scaledProfile_contDiff.fderiv_right (m := ∞) (by simp)) n
  refine ⟨max 1 B, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro j hj t
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have hval := Calculus.Cutoff.Profile.mem_Icc (1 + (t - 1) / 3)
    have hval' : ‖scaledProfile t‖ ≤ 1 := by
      simpa only [scaledProfile, Real.norm_eq_abs, abs_of_nonneg hval.1] using hval.2
    exact hval'.trans (le_max_left _ _)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (hb j (by omega) t).trans (le_max_right _ _)

universe u

theorem exists_bound_iteratedFDeriv_ballCutoff (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (center : F) (r : ℝ), 0 < r → ∀ j ≤ n, ∀ x : F,
        ‖iteratedFDeriv ℝ j (ballCutoff center r (2 * r)) x‖ ≤ C / r ^ j := by
  obtain ⟨B, hB, hb⟩ := exists_scaledProfile_jet_bound n
  refine ⟨(n.factorial : ℝ) * B * 4 ^ n, by positivity, ?_⟩
  intro F _ _ center r hr j hj x
  by_cases hx : ‖x - center‖ ≤ 2 * r
  · rw [ballCutoff_eq_comp_sq_norm_div center r]
    have h := norm_iteratedFDeriv_comp_sq_norm_div_le
      (scaledProfile_contDiff.of_le (by simp)) center x hr hx
      (fun i hi ↦ hb i (hi.trans hj) (‖x - center‖ ^ 2 / r ^ 2))
    change ‖iteratedFDeriv ℝ j (fun y : F ↦ scaledProfile (‖y - center‖ ^ 2 / r ^ 2)) x‖ ≤ _
    refine h.trans ?_
    simp only [show (2 : ℝ) * 2 = 4 by norm_num,
      max_eq_right (by norm_num : (2 : ℝ) ≤ 4), div_pow]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hB
    · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hj
    · positivity
    · positivity
  · have heq : ballCutoff center r (2 * r) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hdist : 2 * r < dist x center := by simpa [dist_eq_norm] using not_le.mp hx
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        hdist] with y hy
      exact ballCutoff_eq_zero_of_le_dist hr.le (by linarith) hy.le
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity

end DifferentialGeometry.Analysis
end
end

section

set_option autoImplicit false

noncomputable section

open scoped BigOperators NNReal Topology

namespace DifferentialGeometry.Analysis

theorem sum_norm_iteratedFDeriv_normalized_weights_le
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {U : Set E} (hU : IsOpen U)
    {φ : ι → E → ℝ} {m : ℕ}
    (hφ : ∀ i ∈ S, ContDiffOn ℝ m (φ i) U)
    (hden : ∀ y ∈ U, 1 ≤ ∑ i ∈ S, φ i y)
    {x : E} (hx : x ∈ U) (B : ℝ≥0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hjet : ∀ j, j ≤ m → (∑ i ∈ S, ‖iteratedFDeriv ℝ j (φ i) x‖) ≤ B * σ ^ j) :
    ∀ n, n ≤ m →
      (∑ i ∈ S, ‖iteratedFDeriv ℝ n
        (fun y => φ i y / (∑ k ∈ S, φ k y)) x‖) ≤
          (2 : ℝ) ^ n * B * resolventDerivativeBound 1 B n * σ ^ n := by
  classical
  let d : E → ℝ := fun y => ∑ i ∈ S, φ i y
  let f : E → ℝ := fun y => -d y
  let v : E → ℝ := fun y => (d y)⁻¹
  have hd : ContDiffOn ℝ m d U := ContDiffOn.sum (fun i hi => hφ i hi)
  have hf : ContDiffOn ℝ m f U := hd.neg
  have hdpos (y : E) (hy : y ∈ U) : 0 < d y := lt_of_lt_of_le zero_lt_one (hden y hy)
  have hv : ContDiffOn ℝ m v U := hd.inv (fun y hy => (hdpos y hy).ne')
  have hres (y : E) : resolvent (f y) (0 : ℝ) = v y := by
    simp only [resolvent, f, v, map_zero, zero_sub, neg_neg, Ring.inverse_eq_inv]
  have hμ (y : E) (hy : y ∈ U) : (0 : ℝ) ∈ resolventSet ℝ (f y) := by
    rw [spectrum.mem_resolventSet_iff]
    simpa only [f, map_zero, zero_sub, neg_neg] using
      (isUnit_iff_ne_zero.mpr (hdpos y hy).ne' : IsUnit (d y))
  have hvzero : ‖v x‖ ≤ 1 := by
    change ‖(d x)⁻¹‖ ≤ 1
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (hdpos x hx)]
    exact inv_le_one_of_one_le₀ (hden x hx)
  have hfjet (j : ℕ) (_hj : 1 ≤ j) (hjm : j ≤ m) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ (1 : ℝ) * B * σ ^ j := by
    change ‖iteratedFDeriv ℝ j (-d) x‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg]
    change ‖iteratedFDeriv ℝ j (fun y => ∑ i ∈ S, φ i y) x‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply
      (fun i hi => ((hφ i hi).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjm))]
    simpa only [one_mul] using (norm_sum_le _ _).trans (hjet j hjm)
  have hvjet (j : ℕ) (hjm : j ≤ m) :
      ‖iteratedFDeriv ℝ j v x‖ ≤ (resolventDerivativeBound 1 B j : ℝ) * σ ^ j := by
    by_cases hj : j = 0
    · subst j
      simpa only [norm_iteratedFDeriv_zero, resolventDerivativeBound, NNReal.coe_one,
        pow_zero, mul_one] using hvzero
    · have h := norm_iteratedFDeriv_resolvent_le_of_small_derivatives
        (𝕜 := ℝ) (R := ℝ) hU hf hμ hx
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hσ 1 B
        (by simpa only [hres, NNReal.coe_one] using hvzero) hfjet j (by omega) hjm
      simpa only [hres, one_mul] using h
  intro n hnm
  let C : ℝ := resolventDerivativeBound 1 B n
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hvlow (j : ℕ) (hjn : j ≤ n) : ‖iteratedFDeriv ℝ j v x‖ ≤ C * σ ^ j := by
    apply (hvjet j (hjn.trans hnm)).trans
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast resolventDerivativeBound_mono 1 B hjn) (pow_nonneg hσ j)
  have hprod (i : ι) (hi : i ∈ S) :
      ‖iteratedFDeriv ℝ n (fun y => φ i y / (∑ k ∈ S, φ k y)) x‖ ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (φ i) x‖ * ‖iteratedFDeriv ℝ (n - j) v x‖ := by
    have h := norm_iteratedFDerivWithin_mul_le (hφ i hi) hv hU.uniqueDiffOn hx
      (n := n) (by exact_mod_cast hnm)
    simpa only [iteratedFDerivWithin_of_isOpen _ hU hx, div_eq_mul_inv, v, d] using h
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (φ i) x‖ * ‖iteratedFDeriv ℝ (n - j) v x‖ :=
      Finset.sum_le_sum hprod
    _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
        (∑ i ∈ S, ‖iteratedFDeriv ℝ j (φ i) x‖) *
          ‖iteratedFDeriv ℝ (n - j) v x‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (B * C * σ ^ n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc
        _ ≤ (n.choose j : ℝ) * (B * σ ^ j) * (C * σ ^ (n - j)) := by
          gcongr
          · exact hjet j (hjn.trans hnm)
          · exact hvlow (n - j) (Nat.sub_le n j)
        _ = ((n.choose j : ℝ) * B * C) * (σ ^ j * σ ^ (n - j)) := by ring
        _ = (n.choose j : ℝ) * (B * C * σ ^ n) := by
          rw [← pow_add, Nat.add_sub_of_le hjn]
          ring
    _ = (2 : ℝ) ^ n * B * resolventDerivativeBound 1 B n * σ ^ n := by
      have hchoose : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [← Finset.sum_mul, hchoose]
      dsimp only [C]
      ring

end DifferentialGeometry.Analysis
end
end

section

set_option autoImplicit false
noncomputable section
open scoped BigOperators NNReal ContDiff

namespace DifferentialGeometry.Analysis

universe u v

theorem exists_bound_iteratedFDeriv_normalized_ballCutoffs (m N : ℕ) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (ι : Type v) (S : Finset ι) (c : ι → H) (ρ : ι → ℝ) (U : Set H),
        IsOpen U → S.card ≤ N → (∀ i ∈ S, 0 < ρ i) →
        ∀ r : ℝ, 0 < r → (∀ i ∈ S, r ≤ Λ * ρ i) →
        (∀ y ∈ U, ∃ i ∈ S, dist y (c i) ≤ ρ i) →
        ∀ j ≤ m, ∀ x ∈ U,
          (∑ i ∈ S, ‖iteratedFDeriv ℝ j
            (fun y => ballCutoff (c i) (ρ i) (2 * ρ i) y /
              (∑ k ∈ S, ballCutoff (c k) (ρ k) (2 * ρ k) y)) x‖) ≤ C / r ^ j := by
  obtain ⟨C₀, hC₀, hcutoff⟩ := exists_bound_iteratedFDeriv_ballCutoff.{u} m
  let B : ℝ≥0 := (N : ℝ≥0) * ⟨C₀, hC₀⟩
  let ell : ℝ := max (Λ : ℝ) 1
  let C : ℝ := (2 : ℝ) ^ m * B * resolventDerivativeBound 1 B m * ell ^ m
  have hell : 1 ≤ ell := le_max_right _ _
  have hell0 : 0 ≤ ell := zero_le_one.trans hell
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro H _ _ ι S c ρ U hU hcard hρ r hr hscale hcover
  classical
  let φ : ι → H → ℝ := fun i => ballCutoff (c i) (ρ i) (2 * ρ i)
  let σ : ℝ := ell / r
  have hσ : 0 ≤ σ := div_nonneg hell0 hr.le
  have hB : (B : ℝ) = (N : ℝ) * C₀ := by rfl
  have hφ : ∀ i ∈ S, ContDiffOn ℝ m (φ i) U := by
    intro i _hi
    exact ((ballCutoff_contDiff (c i) (ρ i) (2 * ρ i)).of_le (by simp)).contDiffOn
  have hφnonneg (i : ι) (y : H) : 0 ≤ φ i y :=
    (ballCutoff_mem_Icc (c i) (ρ i) (2 * ρ i) y).1
  have hden (y : H) (hy : y ∈ U) : 1 ≤ ∑ i ∈ S, φ i y := by
    obtain ⟨i, hi, hdist⟩ := hcover y hy
    have hplateau : φ i y = 1 :=
      ballCutoff_eq_one_of_mem_closedBall (hρ i hi).le
        (by linarith [hρ i hi]) (by simpa only [Metric.mem_closedBall] using hdist)
    calc
      1 = φ i y := hplateau.symm
      _ ≤ ∑ k ∈ S, φ k y := Finset.single_le_sum (fun k _hk => hφnonneg k y) hi
  have hraw (j : ℕ) (hjm : j ≤ m) (x : H) :
      (∑ i ∈ S, ‖iteratedFDeriv ℝ j (φ i) x‖) ≤ B * σ ^ j := by
    have hsingle (i : ι) (hi : i ∈ S) :
        ‖iteratedFDeriv ℝ j (φ i) x‖ ≤ C₀ * σ ^ j := by
      have hcomp : r ≤ ell * ρ i :=
        (hscale i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ i hi).le)
      have hinv : (ρ i)⁻¹ ≤ σ := by
        change (ρ i)⁻¹ ≤ ell / r
        rw [inv_eq_one_div]
        apply (div_le_div_iff₀ (hρ i hi) hr).mpr
        simpa only [one_mul] using hcomp
      calc
        _ ≤ C₀ / (ρ i) ^ j := hcutoff H (c i) (ρ i) (hρ i hi) j hjm x
        _ = C₀ * ((ρ i)⁻¹) ^ j := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ C₀ * σ ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hρ i hi).le) hinv j) hC₀
    calc
      _ ≤ ∑ i ∈ S, C₀ * σ ^ j := Finset.sum_le_sum hsingle
      _ = (S.card : ℝ) * (C₀ * σ ^ j) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C₀ * σ ^ j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hC₀ (pow_nonneg hσ j))
      _ = B * σ ^ j := by rw [hB]; ring
  intro j hjm x hx
  have hnorm := sum_norm_iteratedFDeriv_normalized_weights_le
    (φ := φ) (m := m) S hU hφ hden hx B hσ (fun k hkm => hraw k hkm x) j hjm
  have hcoeff : (2 : ℝ) ^ j * B * resolventDerivativeBound 1 B j * ell ^ j ≤ C := by
    have htwo : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hjm
    have hrec : (resolventDerivativeBound 1 B j : ℝ) ≤ resolventDerivativeBound 1 B m := by
      exact_mod_cast resolventDerivativeBound_mono 1 B hjm
    have hellpow : ell ^ j ≤ ell ^ m := pow_le_pow_right₀ hell hjm
    have hleft : (2 : ℝ) ^ j * B * resolventDerivativeBound 1 B j ≤
        (2 : ℝ) ^ m * B * resolventDerivativeBound 1 B m :=
      mul_le_mul (mul_le_mul_of_nonneg_right htwo B.coe_nonneg) hrec
        (NNReal.coe_nonneg _) (by positivity)
    exact mul_le_mul hleft hellpow (pow_nonneg hell0 j) (by positivity)
  calc
    _ ≤ (2 : ℝ) ^ j * B * resolventDerivativeBound 1 B j * σ ^ j := hnorm
    _ = ((2 : ℝ) ^ j * B * resolventDerivativeBound 1 B j * ell ^ j) / r ^ j := by
      dsimp only [σ]
      rw [div_pow, ← mul_div_assoc]
    _ ≤ C / r ^ j := div_le_div_of_nonneg_right hcoeff (pow_nonneg hr.le j)

end DifferentialGeometry.Analysis
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators NNReal ContDiff Topology
open Set Metric

namespace DifferentialGeometry.Analysis
universe u v

theorem exists_bound_iteratedFDeriv_normalized_ballCutoffs_of_active_card_le
    (m N : ℕ) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (ι : Type v) (S : Finset ι) (c : ι → H) (ρ : ι → ℝ) (U : Set H),
        IsOpen U →
        (((S : Set ι) ∩ {i | (closedBall (c i) (2 * ρ i) ∩ U).Nonempty}).ncard ≤ N) →
        (∀ i ∈ S, 0 < ρ i) →
        ∀ r : ℝ, 0 < r →
        (∀ i ∈ S, (closedBall (c i) (2 * ρ i) ∩ U).Nonempty → r ≤ Λ * ρ i) →
        (∀ y ∈ U, ∃ i ∈ S, dist y (c i) ≤ ρ i) →
        ∀ j ≤ m, ∀ x ∈ U,
          (∑ i ∈ S, ‖iteratedFDeriv ℝ j
            (fun y => ballCutoff (c i) (ρ i) (2 * ρ i) y /
              (∑ k ∈ S, ballCutoff (c k) (ρ k) (2 * ρ k) y)) x‖) ≤ C / r ^ j := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_iteratedFDeriv_normalized_ballCutoffs.{u,v} m N Λ
  refine ⟨C, hC, ?_⟩
  intro H _ _ ι S c ρ U hU hcard hρ r hr hscale hcover j hjm x hx
  classical
  let J : Finset ι := S.filter (fun i => (closedBall (c i) (2 * ρ i) ∩ U).Nonempty)
  let φ : ι → H → ℝ := fun i => ballCutoff (c i) (ρ i) (2 * ρ i)
  have hJS : J ⊆ S := Finset.filter_subset _ _
  have hJset : (J : Set ι) = (S : Set ι) ∩ {i | (closedBall (c i) (2 * ρ i) ∩ U).Nonempty} := by
    ext i
    simp only [J, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
  have hJcard : J.card ≤ N := by
    rw [← Set.ncard_coe_finset J, hJset]
    exact hcard
  have hzero (i : ι) (hi : i ∈ S) (hnot : i ∉ J) (y : H) (hy : y ∈ U) : φ i y = 0 := by
    apply ballCutoff_eq_zero_of_not_mem_ball (hρ i hi).le (by linarith [hρ i hi])
    intro hball
    apply hnot
    exact Finset.mem_filter.mpr ⟨hi, y, ball_subset_closedBall hball, hy⟩
  have hden (y : H) (hy : y ∈ U) : (∑ i ∈ S, φ i y) = ∑ i ∈ J, φ i y := by
    exact (Finset.sum_subset hJS (fun i hi hnot => hzero i hi hnot y hy)).symm
  have hcoverJ (y : H) (hy : y ∈ U) : ∃ i ∈ J, dist y (c i) ≤ ρ i := by
    obtain ⟨i, hi, hdist⟩ := hcover y hy
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, y, ?_, hy⟩, hdist⟩
    change dist y (c i) ≤ 2 * ρ i
    linarith [hρ i hi]
  have hlocal := hbound H ι J c ρ U hU hJcard
    (fun i hi => hρ i (hJS hi)) r hr
    (fun i hi => hscale i (hJS hi) (Finset.mem_filter.mp hi).2)
    hcoverJ j hjm x hx
  have heq (i : ι) :
      iteratedFDeriv ℝ j (fun y => φ i y / ∑ k ∈ S, φ k y) x =
        iteratedFDeriv ℝ j (fun y => φ i y / ∑ k ∈ J, φ k y) x := by
    have hf : (fun y => φ i y / ∑ k ∈ S, φ k y) =ᶠ[𝓝 x]
        (fun y => φ i y / ∑ k ∈ J, φ k y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hden y hy]
    exact (hf.iteratedFDeriv ℝ j).eq_of_nhds
  have hout (i : ι) (hi : i ∈ S) (hnot : i ∉ J) :
      iteratedFDeriv ℝ j (fun y => φ i y / ∑ k ∈ S, φ k y) x = 0 := by
    have hf : (fun y => φ i y / ∑ k ∈ S, φ k y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [hzero i hi hnot y hy, zero_div]
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using (hf.iteratedFDeriv ℝ j).eq_of_nhds
  change (∑ i ∈ S, ‖iteratedFDeriv ℝ j (fun y => φ i y / ∑ k ∈ S, φ k y) x‖) ≤ _
  calc
    _ = ∑ i ∈ J, ‖iteratedFDeriv ℝ j (fun y => φ i y / ∑ k ∈ S, φ k y) x‖ := by
      exact (Finset.sum_subset hJS (fun i hi hnot => by rw [hout i hi hnot, norm_zero])).symm
    _ = ∑ i ∈ J, ‖iteratedFDeriv ℝ j (fun y => φ i y / ∑ k ∈ J, φ k y) x‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [heq]
    _ ≤ C / r ^ j := hlocal

end DifferentialGeometry.Analysis
