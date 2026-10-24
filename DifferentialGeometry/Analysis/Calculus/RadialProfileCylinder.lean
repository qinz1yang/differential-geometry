import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

open Set Metric Function
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private def radialProfile (P : ℝ → ℝ) (z : E₂) : E₂ :=
  P (‖z‖ ^ 2) • z

private theorem hasDerivAt_mul_comp_sq {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (r : ℝ) :
    HasDerivAt (fun r : ℝ => r * P (r ^ 2))
      (P (r ^ 2) + 2 * r ^ 2 * deriv P (r ^ 2)) r := by
  have hd : HasDerivAt P (deriv P (r ^ 2)) (r ^ 2) :=
    ((hP.differentiable (by simp)) _).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => P (r ^ 2)) (deriv P (r ^ 2) * (2 * r)) r := by
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact HasDerivAt.comp (h := fun r : ℝ => r ^ 2) r hd hsq
  have h3 := (hasDerivAt_id' r).mul h2
  convert h3 using 1
  ring

private theorem deriv_mul_comp_sq {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (r : ℝ) :
    deriv (fun r : ℝ => r * P (r ^ 2)) r = P (r ^ 2) + 2 * r ^ 2 * deriv P (r ^ 2) :=
  (hasDerivAt_mul_comp_sq hP r).deriv

private theorem strictMonoOn_radialProfile {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r) :
    StrictMonoOn (fun r : ℝ => r * P (r ^ 2)) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact (continuous_id.mul (hP.continuous.comp (continuous_pow 2))).continuousOn
  · intro r hr
    rw [interior_Icc] at hr
    exact hmono r hr.1.le hr.2.le

private theorem contDiff_radialProfile {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (radialProfile P) :=
  (hP.comp (contDiff_norm_sq ℝ)).smul contDiff_id

private theorem norm_radialProfile {P : ℝ → ℝ} (z : E₂) :
    ‖radialProfile P z‖ = |P (‖z‖ ^ 2)| * ‖z‖ := by
  rw [radialProfile, norm_smul, Real.norm_eq_abs]

private theorem hasFDerivAt_radialProfile {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (z : E₂) :
    HasFDerivAt (radialProfile P)
      (P (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ E₂ +
        (deriv P (‖z‖ ^ 2) • (2 • innerSL ℝ z)).smulRight z) z := by
  have h1 : HasFDerivAt (fun w : E₂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z :=
    hasStrictFDerivAt_norm_sq z |>.hasFDerivAt
  have h2 : HasFDerivAt (fun w : E₂ => P (‖w‖ ^ 2))
      (deriv P (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z := by
    have hd : HasDerivAt P (deriv P (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
      ((hP.differentiable (by simp)) _).hasDerivAt
    exact hd.comp_hasFDerivAt z h1
  exact h2.smul (hasFDerivAt_id z)

private theorem bijective_fderiv_radialProfile {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    {z : E₂} (h0 : P (‖z‖ ^ 2) ≠ 0)
    (h1 : P (‖z‖ ^ 2) + 2 * ‖z‖ ^ 2 * deriv P (‖z‖ ^ 2) ≠ 0) :
    Bijective (fderiv ℝ (radialProfile P) z) := by
  rw [(hasFDerivAt_radialProfile hP z).fderiv]
  set L : E₂ →L[ℝ] E₂ :=
    P (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ E₂ +
      (deriv P (‖z‖ ^ 2) • (2 • (innerSL ℝ z))).smulRight z with hL
  have hLv : ∀ v, L v = P (‖z‖ ^ 2) • v + (deriv P (‖z‖ ^ 2) * (2 * inner ℝ z v)) • z := by
    intro v
    have e : deriv P (‖z‖ ^ 2) * (2 * inner ℝ z v) =
        deriv P (‖z‖ ^ 2) * inner ℝ z v + deriv P (‖z‖ ^ 2) * inner ℝ z v := by ring
    rw [e]
    simp [hL, two_smul]
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hLv] at hv
    have hin := congrArg (fun w => inner ℝ z w) hv
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right]
      at hin
    have hzv : inner ℝ z v = 0 := by
      have : (P (‖z‖ ^ 2) + 2 * ‖z‖ ^ 2 * deriv P (‖z‖ ^ 2)) * inner ℝ z v = 0 := by
        linear_combination hin
      exact (mul_eq_zero.mp this).resolve_left h1
    rw [hzv, mul_zero, mul_zero, zero_smul, add_zero] at hv
    exact (smul_eq_zero.mp hv).resolve_left h0
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj⟩

private theorem radialProfile_injOn {P : ℝ → ℝ} {R : ℝ}
    (hpos : ∀ r, 0 ≤ r → r ≤ R → 0 < P (r ^ 2))
    (hmono : StrictMonoOn (fun r : ℝ => r * P (r ^ 2)) (Icc 0 R)) :
    InjOn (radialProfile P) (closedBall 0 R) := by
  intro z hz z' hz' h
  rw [mem_closedBall, dist_zero_right] at hz hz'
  have hn := congrArg norm h
  rw [norm_radialProfile, norm_radialProfile, abs_of_pos (hpos _ (norm_nonneg _) hz),
    abs_of_pos (hpos _ (norm_nonneg _) hz'), mul_comm, mul_comm _ ‖z'‖] at hn
  have hzz : ‖z‖ = ‖z'‖ := hmono.injOn ⟨norm_nonneg _, hz⟩ ⟨norm_nonneg _, hz'⟩ hn
  have h' : P (‖z‖ ^ 2) • z = P (‖z‖ ^ 2) • z' := by
    have := h
    rw [radialProfile, radialProfile, ← hzz] at this
    exact this
  exact smul_right_injective _ (hpos _ (norm_nonneg _) hz).ne' h'

private theorem norm_radialProfile_le_one {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hP1 : P 1 = 1) (hpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s)
    (hmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r)
    {z : E₂} (hz : ‖z‖ ≤ 1) : ‖radialProfile P z‖ ≤ 1 := by
  have hposz : 0 < P (‖z‖ ^ 2) := hpos _ (by positivity) (by nlinarith [norm_nonneg z])
  rw [norm_radialProfile, abs_of_pos hposz, mul_comm]
  have hmonoOn := strictMonoOn_radialProfile hP hmono
  rcases lt_or_eq_of_le hz with hlt | heq
  · have h := hmonoOn ⟨norm_nonneg z, hz⟩ ⟨zero_le_one, le_rfl⟩ hlt
    simpa [hP1] using h.le
  · simp [heq, hP1]

private theorem convex_combination_pos {b x y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < (1 - b) * x + b * y := by
  rcases eq_or_lt_of_le hb0 with h | h
  · rw [← h]
    linarith
  · have h1 : 0 ≤ (1 - b) * x := mul_nonneg (by linarith) hx.le
    have h2 : 0 < b * y := mul_pos h hy
    linarith

private theorem contDiff_affineProfileMix {P₀ P₁ : ℝ → ℝ} (hP₀ : ContDiff ℝ ∞ P₀)
    (hP₁ : ContDiff ℝ ∞ P₁) (b : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => (1 - b) * P₀ s + b * P₁ s) :=
  (contDiff_const.mul hP₀).add (contDiff_const.mul hP₁)

private theorem affineProfileMix_one {P₀ P₁ : ℝ → ℝ} (hP₀1 : P₀ 1 = 1)
    (hP₁1 : P₁ 1 = 1) (b : ℝ) : (1 - b) * P₀ 1 + b * P₁ 1 = 1 := by
  rw [hP₀1, hP₁1]
  ring

private theorem affineProfileMix_pos {P₀ P₁ : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc 0 1)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s)
    (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s) :
    ∀ s, 0 ≤ s → s ≤ 1 → 0 < (1 - b) * P₀ s + b * P₁ s := fun s hs hs' =>
  convex_combination_pos hb.1 hb.2 (hP₀pos s hs hs') (hP₁pos s hs hs')

private theorem affineProfileMix_deriv_pos {P₀ P₁ : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc 0 1)
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r) :
    ∀ r, 0 ≤ r → r ≤ 1 →
      0 < deriv (fun r : ℝ => r * ((1 - b) * P₀ (r ^ 2) + b * P₁ (r ^ 2))) r := by
  intro r hr hr'
  have e : (fun r : ℝ => r * ((1 - b) * P₀ (r ^ 2) + b * P₁ (r ^ 2))) =
      fun r => (1 - b) * (r * P₀ (r ^ 2)) + b * (r * P₁ (r ^ 2)) := by
    funext s
    ring
  have hd0 : HasDerivAt (fun r : ℝ => r * P₀ (r ^ 2))
      (deriv (fun r : ℝ => r * P₀ (r ^ 2)) r) r :=
    (hasDerivAt_mul_comp_sq hP₀ r).differentiableAt.hasDerivAt
  have hd1 : HasDerivAt (fun r : ℝ => r * P₁ (r ^ 2))
      (deriv (fun r : ℝ => r * P₁ (r ^ 2)) r) r :=
    (hasDerivAt_mul_comp_sq hP₁ r).differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun r : ℝ => (1 - b) * (r * P₀ (r ^ 2)) + b * (r * P₁ (r ^ 2)))
      ((1 - b) * deriv (fun r : ℝ => r * P₀ (r ^ 2)) r +
        b * deriv (fun r : ℝ => r * P₁ (r ^ 2)) r) r :=
    (hd0.const_mul (1 - b)).add (hd1.const_mul b)
  rw [e, hsum.deriv]
  exact convex_combination_pos hb.1 hb.2 (hP₀mono r hr hr') (hP₁mono r hr hr')

private theorem contDiff_radialProfileCylinder
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂)
    (hrot : ContDiff ℝ ∞ (fun q : ℝ × E₂ => rot q.1 q.2))
    {P₀ P₁ β φ : ℝ → ℝ} (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hβ : ContDiff ℝ ∞ β) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2)) := by
  have hb : ContDiff ℝ ∞ (fun p : E₂ × ℝ => β p.2) := hβ.comp contDiff_snd
  have hn : ContDiff ℝ ∞ (fun p : E₂ × ℝ => ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have hmix : ContDiff ℝ ∞ (fun p : E₂ × ℝ =>
      (1 - β p.2) * P₀ (‖p.1‖ ^ 2) + β p.2 * P₁ (‖p.1‖ ^ 2)) :=
    ((contDiff_const.sub hb).mul (hP₀.comp hn)).add (hb.mul (hP₁.comp hn))
  have hinput : ContDiff ℝ ∞ (fun p : E₂ × ℝ =>
      (β p.2, ((1 - β p.2) * P₀ (‖p.1‖ ^ 2) + β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1)) :=
    hb.prodMk (hmix.smul contDiff_fst)
  exact (hrot.comp hinput).prodMk (hφ.comp contDiff_snd)

theorem surjOn_radial_disk
    (A : E₂ ≃ₗᵢ[ℝ] E₂) {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) :
    SurjOn (fun z : E₂ => A (P (‖z‖ ^ 2) • z)) (closedBall 0 1) (closedBall 0 1) := by
  intro w hw
  rw [mem_closedBall_zero_iff] at hw
  set u := A.symm w with hu
  have hun : ‖u‖ = ‖w‖ := by rw [hu, LinearIsometryEquiv.norm_map]
  have hcont : ContinuousOn (fun r : ℝ => r * P (r ^ 2)) (Icc 0 1) :=
    (continuous_id.mul (hP.continuous.comp (continuous_pow 2))).continuousOn
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) hcont
  have h01 : ‖u‖ ∈ Icc ((fun r : ℝ => r * P (r ^ 2)) 0) ((fun r : ℝ => r * P (r ^ 2)) 1) := by
    simp only [zero_mul, one_pow, hP1, mul_one]
    exact ⟨norm_nonneg u, hun ▸ hw⟩
  obtain ⟨r, hr, hr'⟩ := hivt h01
  simp only at hr'
  rcases eq_or_ne u 0 with h0 | h0
  · refine ⟨0, by simp, ?_⟩
    have hw0 : w = 0 := by
      have : A u = w := by rw [hu, LinearIsometryEquiv.apply_symm_apply]
      rw [← this, h0, map_zero]
    rw [hw0]
    simp
  · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr h0
    refine ⟨(r / ‖u‖) • u, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
        abs_of_nonneg hr.1, div_mul_cancel₀ _ hnu.ne']
      exact hr.2
    · have hz : ‖(r / ‖u‖) • u‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_nonneg hr.1,
          div_mul_cancel₀ _ hnu.ne']
      change A (P (‖(r / ‖u‖) • u‖ ^ 2) • ((r / ‖u‖) • u)) = w
      rw [hz, smul_smul]
      have hc : P (r ^ 2) * (r / ‖u‖) = 1 := by
        rw [mul_div_assoc', mul_comm, hr', div_self hnu.ne']
      rw [hc, one_smul, hu, LinearIsometryEquiv.apply_symm_apply]

private theorem surjOn_radialProfile
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂) {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1)
    (hφcont : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    SurjOn (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2))
      (closedBall 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨w, u⟩ ⟨hw, hu⟩
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (zero_le_one' ℝ) hφcont
    (by rw [hφ0, hφ1]; exact hu)
  let P : ℝ → ℝ := fun s => (1 - β t) * P₀ s + β t * P₁ s
  have hP : ContDiff ℝ ∞ P := contDiff_affineProfileMix hP₀ hP₁ (β t)
  have hP1 : P 1 = 1 := affineProfileMix_one hP₀1 hP₁1 (β t)
  obtain ⟨z, hz, hzw⟩ := surjOn_radial_disk (rot (β t)) hP hP1 hw
  refine ⟨(z, t), ⟨hz, ht⟩, ?_⟩
  dsimp only
  exact Prod.ext (by simpa [P, radialProfile] using hzw) htu

theorem mapsTo_radial_profile_cylinder
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂) {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s)
    (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    (hβ : ∀ t, β t ∈ Icc 0 1) (hφ : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    MapsTo (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2))
      (closedBall 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  dsimp only
  have hb := hβ t
  let P : ℝ → ℝ := fun s => (1 - β t) * P₀ s + β t * P₁ s
  have hP : ContDiff ℝ ∞ P := contDiff_affineProfileMix hP₀ hP₁ (β t)
  have hP1 : P 1 = 1 := affineProfileMix_one hP₀1 hP₁1 (β t)
  have hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s :=
    affineProfileMix_pos hb hP₀pos hP₁pos
  have hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r :=
    affineProfileMix_deriv_pos hb hP₀ hP₁ hP₀mono hP₁mono
  refine ⟨?_, hφ ht⟩
  have hzle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  have h := norm_radialProfile_le_one hP hP1 hPpos hPmono hzle
  simpa only [radialProfile, P, LinearIsometryEquiv.norm_map, mem_closedBall,
    dist_zero_right] using h

theorem injOn_radial_profile_cylinder
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂) {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s)
    (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    (hβ : ∀ t, β t ∈ Icc 0 1) (hφmono : StrictMonoOn φ (Icc 0 1)) :
    InjOn (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2))
      (closedBall 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩ ⟨z', t'⟩ ⟨hz', ht'⟩ h
  have htt : t = t' := hφmono.injOn ht ht' (congrArg Prod.snd h)
  subst htt
  have hb := hβ t
  let P : ℝ → ℝ := fun s => (1 - β t) * P₀ s + β t * P₁ s
  have hP : ContDiff ℝ ∞ P := contDiff_affineProfileMix hP₀ hP₁ (β t)
  have hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s :=
    affineProfileMix_pos hb hP₀pos hP₁pos
  have hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r :=
    affineProfileMix_deriv_pos hb hP₀ hP₁ hP₀mono hP₁mono
  have hzle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hzle' : ‖z'‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz'
  have hfst : P (‖z‖ ^ 2) • z = P (‖z'‖ ^ 2) • z' := by
    have hfirst : rot (β t) (P (‖z‖ ^ 2) • z) =
        rot (β t) (P (‖z'‖ ^ 2) • z') := by
      simpa only [P] using congrArg Prod.fst h
    exact (rot (β t)).injective hfirst
  have hpos : ∀ r, 0 ≤ r → r ≤ 1 → 0 < P (r ^ 2) :=
    fun r hr0 hr1 => hPpos (r ^ 2) (sq_nonneg r) (by nlinarith)
  have hmono : StrictMonoOn (fun r : ℝ => r * P (r ^ 2)) (Icc 0 1) :=
    strictMonoOn_radialProfile hP hPmono
  have hzz : z = z' := radialProfile_injOn hpos hmono
    (by simpa [mem_closedBall, dist_zero_right] using hz)
    (by simpa [mem_closedBall, dist_zero_right] using hz') (by simpa [radialProfile] using hfst)
  exact Prod.ext hzz rfl

theorem surjOn_radial_profile_cylinder
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂) {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1)
    (hφcont : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    SurjOn (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2))
      (closedBall 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ×ˢ Icc 0 1) :=
  surjOn_radialProfile rot hP₀ hP₁ hP₀1 hP₁1 hφcont hφ0 hφ1

theorem bijective_fderiv_radial_profile_cylinder_of_differentiableAt
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂) {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s)
    (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    {p : E₂ × ℝ} (hβ : β p.2 ∈ Icc 0 1) (hφsmooth : ContDiff ℝ ∞ φ)
    (hp : ‖p.1‖ ≤ 1) (hφp : deriv φ p.2 ≠ 0)
    (hF : DifferentiableAt ℝ (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2)) p) :
    Bijective (fderiv ℝ (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2)) p) := by
  let F : E₂ × ℝ → E₂ × ℝ := fun q =>
    (rot (β q.2) (((1 - β q.2) * P₀ (‖q.1‖ ^ 2) +
      β q.2 * P₁ (‖q.1‖ ^ 2)) • q.1), φ q.2)
  let P : ℝ → ℝ := fun s => (1 - β p.2) * P₀ s + β p.2 * P₁ s
  have hP : ContDiff ℝ ∞ P := contDiff_affineProfileMix hP₀ hP₁ (β p.2)
  have hPpos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P s :=
    affineProfileMix_pos hβ hP₀pos hP₁pos
  have hPmono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P (r ^ 2)) r :=
    affineProfileMix_deriv_pos hβ hP₀ hP₁ hP₀mono hP₁mono
  have hF' : DifferentiableAt ℝ F p := by simpa only [F] using hF
  have hFd : HasFDerivAt F (fderiv ℝ F p) p := hF'.hasFDerivAt
  set D := fderiv ℝ F p with hD
  have hrad : Bijective (fderiv ℝ (radialProfile P) p.1) := by
    apply bijective_fderiv_radialProfile hP
    · exact (hPpos _ (by positivity) (by nlinarith [norm_nonneg p.1])).ne'
    · have h := hPmono ‖p.1‖ (norm_nonneg p.1) hp
      rw [deriv_mul_comp_sq hP] at h
      exact h.ne'
  have hslice : Bijective (fderiv ℝ (fun z : E₂ => rot (β p.2) (P (‖z‖ ^ 2) • z)) p.1) := by
    have hcomp : (fun z : E₂ => rot (β p.2) (P (‖z‖ ^ 2) • z)) =
        (rot (β p.2)).toContinuousLinearEquiv ∘ radialProfile P := rfl
    rw [hcomp, fderiv_comp p.1 (rot (β p.2)).toContinuousLinearEquiv.differentiableAt
      ((contDiff_radialProfile hP).differentiable (by simp) p.1), ContinuousLinearEquiv.fderiv]
    exact (rot (β p.2)).toContinuousLinearEquiv.bijective.comp hrad
  have h2 : HasFDerivAt (fun q : E₂ × ℝ => (F q).2)
      ((ContinuousLinearMap.snd ℝ E₂ ℝ).comp D) p :=
    hasFDerivAt_snd.comp p hFd
  have h2' : HasFDerivAt (fun q : E₂ × ℝ => φ q.2)
      (deriv φ p.2 • ContinuousLinearMap.snd ℝ E₂ ℝ) p :=
    ((hφsmooth.differentiable (by simp) p.2).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_snd
  have e2 := h2.unique h2'
  have hinj : Injective D := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ hv
    have hs : s = 0 := by
      have h := DFunLike.congr_fun e2 (v, s)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h
      rw [hv, Prod.snd_zero] at h
      change 0 = deriv φ p.2 * s at h
      exact (mul_eq_zero.mp h.symm).resolve_left hφp
    subst hs
    have hin := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2
    have h1 := hasFDerivAt_fst.comp p.1 (hFd.comp p.1 hin)
    have hfun : (Prod.fst ∘ F ∘ fun z => (z, p.2)) =
        fun z : E₂ => rot (β p.2) (P (‖z‖ ^ 2) • z) := rfl
    rw [hfun] at h1
    have hslice_deriv : fderiv ℝ (fun z : E₂ => rot (β p.2) (P (‖z‖ ^ 2) • z)) p.1 =
        (ContinuousLinearMap.fst ℝ E₂ ℝ).comp
          (D.comp (ContinuousLinearMap.inl ℝ E₂ ℝ)) := h1.fderiv
    have hfirst : fderiv ℝ (fun z : E₂ => rot (β p.2) (P (‖z‖ ^ 2) • z)) p.1 v = 0 := by
      rw [hslice_deriv]
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_fst', Prod.fst_zero] using
        congrArg Prod.fst (show D (v, 0) = 0 by simpa using hv)
    have hv0 : v = 0 := hslice.1 (by simpa using hfirst)
    exact Prod.ext hv0 rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩

theorem bijective_fderiv_radial_profile_cylinder
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂)
    (hrot : ContDiff ℝ ∞ (fun q : ℝ × E₂ => rot q.1 q.2))
    {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s)
    (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    {p : E₂ × ℝ} (hβ : β p.2 ∈ Icc 0 1) (hβsmooth : ContDiff ℝ ∞ β)
    (hφsmooth : ContDiff ℝ ∞ φ) (hp : ‖p.1‖ ≤ 1) (hφp : deriv φ p.2 ≠ 0) :
    Bijective (fderiv ℝ (fun p : E₂ × ℝ =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2)) p) :=
  bijective_fderiv_radial_profile_cylinder_of_differentiableAt rot hP₀ hP₁ hP₀pos hP₁pos
    hP₀mono hP₁mono hβ hφsmooth hp hφp
    ((contDiff_radialProfileCylinder rot hrot hP₀ hP₁ hβsmooth hφsmooth).differentiable
      (by simp) p)

theorem bijOn_radial_profile_cylinder
    (rot : ℝ → E₂ ≃ₗᵢ[ℝ] E₂)
    (hrot : ContDiff ℝ ∞ (fun q : ℝ × E₂ => rot q.1 q.2))
    {P₀ P₁ β φ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s)
    (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    (hβ : ∀ t, β t ∈ Icc 0 1) (hβsmooth : ContDiff ℝ ∞ β)
    (hφmono : StrictMonoOn φ (Icc 0 1)) (hφcont : ContinuousOn φ (Icc 0 1))
    (hφsmooth : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hφ01 : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hφderiv : ∀ t ∈ Icc 0 1, deriv φ t ≠ 0) :
    let F : E₂ × ℝ → E₂ × ℝ := fun p =>
      (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
        β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2)
    BijOn F (closedBall 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ×ˢ Icc 0 1) ∧
      ∀ p ∈ closedBall 0 1 ×ˢ Icc 0 1, Bijective (fderiv ℝ F p) := by
  dsimp only
  let F : E₂ × ℝ → E₂ × ℝ := fun p =>
    (rot (β p.2) (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) +
      β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1), φ p.2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [F] using mapsTo_radial_profile_cylinder rot hP₀ hP₁ hP₀1 hP₁1 hP₀pos hP₁pos
      hP₀mono hP₁mono hβ hφ01
  · simpa [F] using injOn_radial_profile_cylinder rot hP₀ hP₁ hP₀pos hP₁pos
      hP₀mono hP₁mono hβ hφmono
  · simpa [F] using surjOn_radial_profile_cylinder rot hP₀ hP₁ hP₀1 hP₁1
      hφcont hφ0 hφ1
  · intro p hp
    simpa [F] using bijective_fderiv_radial_profile_cylinder rot hrot hP₀ hP₁ hP₀pos hP₁pos
      hP₀mono hP₁mono (hβ p.2) hβsmooth hφsmooth
      (by simpa [mem_closedBall, dist_zero_right] using hp.1) (hφderiv p.2 hp.2)

end DifferentialGeometry.Analysis
