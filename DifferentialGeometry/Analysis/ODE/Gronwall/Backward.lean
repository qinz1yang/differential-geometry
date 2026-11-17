module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem affine_bound_backward_closed (u : ℝ → ℝ) {c b α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hc : ContinuousOn u (Icc c b)) (hb : 0 ≤ u b)
    (hd : ∀ s ∈ Ioo c b, ∃ d, HasDerivAt u d s ∧ -(α * u s + β) ≤ d)
    (t : ℝ) (ht : t ∈ Icc c b) :
    u t ≤ Real.exp (α * (b - c)) * (u b + β / α) := by
  let F := fun s => Real.exp (α * s) * (u s + β / α)
  have hFc : ContinuousOn F (Icc c b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hc.add continuousOn_const)
  have hFd (s : ℝ) (hs : s ∈ Ioo c b) : ∃ d, HasDerivAt F d s ∧ 0 ≤ d := by
    obtain ⟨d, hd, hb⟩ := hd s hs
    refine ⟨Real.exp (α * s) * α * (u s + β / α) + Real.exp (α * s) * d, ?_, ?_⟩
    · have hh := (((hasDerivAt_id s).const_mul α).exp.mul (hd.add_const (β / α)))
      convert hh using 1 <;> first | rfl | simp only [mul_one, id_eq]
    · have heq : Real.exp (α * s) * α * (u s + β / α) + Real.exp (α * s) * d =
          Real.exp (α * s) * (d + α * u s + β) := by
        field_simp
        ring
      rw [heq]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hmono : MonotoneOn F (Icc c b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc c b) hFc
    · intro s hs
      obtain ⟨d, hd, _⟩ := hFd s (by simpa only [interior_Icc] using hs)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hd, hb⟩ := hFd s (by simpa only [interior_Icc] using hs)
      simpa only [hd.deriv] using hb
  have hh := hmono ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
  have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-α * t)).le
  have he : Real.exp (-α * t) * F t = u t + β / α := by
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add]
    simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [he] at hmul
  have hFb : Real.exp (-α * t) * F b =
      Real.exp (α * (b - t)) * (u b + β / α) := by
    dsimp only [F]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hFb] at hmul
  have hb0 : 0 ≤ β / α := div_nonneg hβ hα.le
  exact (by linarith : u t ≤ Real.exp (α * (b - t)) * (u b + β / α)).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) hα.le))
      (add_nonneg hb hb0))

theorem gronwall_variation_open {gv rv : ℝ → ℝ} {a b η : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn gv (Icc a b))
    (hflow : ∀ ρ ∈ Ioo a b, HasDerivAt gv (-2 * rv ρ) ρ)
    (hdef : ∀ ρ ∈ Ioo a b, |2 * ρ * rv ρ + gv ρ| ≤ η * gv ρ) :
    gv a / a ≤ (b / a) ^ η * (gv b / b) ∧ gv b / b ≤ (b / a) ^ η * (gv a / a) := by
  have hpos : ∀ ρ ∈ Icc a b, 0 < ρ := fun ρ hρ => ha.trans_le hρ.1
  have hφc : ContinuousOn (fun x => gv x / x) (Icc a b) :=
    hc.div continuousOn_id (fun x hx => (hpos x hx).ne')
  have hφ : ∀ s ∈ Ioo a b, HasDerivAt (fun x => gv x / x)
      ((-2 * rv s * s - gv s) / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := (hpos s ⟨hs.1.le, hs.2.le⟩).ne'
    have h := (hflow s hs).div (hasDerivAt_id' s) hs0
    convert h using 1
    ring
  have hbd : ∀ s ∈ Ioo a b, |(-2 * rv s * s - gv s) / s ^ 2| ≤ η / s * (gv s / s) := by
    intro s hs
    have hspos : 0 < s := hpos s ⟨hs.1.le, hs.2.le⟩
    have h1 := hdef s hs
    rw [abs_div, abs_of_pos (pow_pos hspos 2), div_le_iff₀ (pow_pos hspos 2)]
    have : |-2 * rv s * s - gv s| = |2 * s * rv s + gv s| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]
    calc |2 * s * rv s + gv s| ≤ η * gv s := h1
      _ = η / s * (gv s / s) * s ^ 2 := by field_simp
  set φ : ℝ → ℝ := fun x => gv x / x with hφdef
  have hbpos : 0 < b := ha.trans_le hab
  have hp1 : 0 < b ^ η := Real.rpow_pos_of_pos hbpos _
  have hp2 : 0 < a ^ η := Real.rpow_pos_of_pos ha _
  have hrc : ∀ e : ℝ, ContinuousOn (fun x : ℝ => x ^ e) (Icc a b) := fun e x hx =>
    (Real.continuousAt_rpow_const x e (Or.inl (hpos x hx).ne')).continuousWithinAt
  constructor
  · have hψ : ∀ s ∈ Ioo a b, HasDerivAt (fun x => φ x * x ^ η)
        ((-2 * rv s * s - gv s) / s ^ 2 * s ^ η + φ s * (η * s ^ (η - 1))) s := fun s hs =>
      (hφ s hs).mul (Real.hasDerivAt_rpow_const (Or.inl (hpos s ⟨hs.1.le, hs.2.le⟩).ne'))
    have hmono : MonotoneOn (fun x => φ x * x ^ η) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact hφc.mul (hrc η)
      · rw [interior_Icc]
        exact fun s hs => (hψ s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hspos : 0 < s := hpos s ⟨hs.1.le, hs.2.le⟩
        rw [(hψ s hs).deriv]
        have h1 : s ^ (η - 1) = s ^ η / s := by
          rw [Real.rpow_sub hspos, Real.rpow_one]
        have h2 := (abs_le.mp (hbd s hs)).1
        have h3 : 0 < s ^ η := Real.rpow_pos_of_pos hspos _
        rw [h1]
        have : (-2 * rv s * s - gv s) / s ^ 2 * s ^ η + φ s * (η * (s ^ η / s)) =
            ((-2 * rv s * s - gv s) / s ^ 2 + η / s * φ s) * s ^ η := by ring
        rw [this]
        exact mul_nonneg (by simp only [hφdef]; linarith) h3.le
    have key := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only [hφdef] at key
    rw [Real.div_rpow hbpos.le ha.le, div_mul_eq_mul_div, le_div_iff₀ hp2]
    linarith [key]
  · have hψ : ∀ s ∈ Ioo a b, HasDerivAt (fun x => φ x * x ^ (-η))
        ((-2 * rv s * s - gv s) / s ^ 2 * s ^ (-η) + φ s * (-η * s ^ (-η - 1))) s := fun s hs =>
      (hφ s hs).mul (Real.hasDerivAt_rpow_const (Or.inl (hpos s ⟨hs.1.le, hs.2.le⟩).ne'))
    have hanti : AntitoneOn (fun x => φ x * x ^ (-η)) (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact hφc.mul (hrc (-η))
      · rw [interior_Icc]
        exact fun s hs => (hψ s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hspos : 0 < s := hpos s ⟨hs.1.le, hs.2.le⟩
        rw [(hψ s hs).deriv]
        have h1 : s ^ (-η - 1) = s ^ (-η) / s := by
          rw [Real.rpow_sub hspos, Real.rpow_one]
        have h2 := (abs_le.mp (hbd s hs)).2
        have h3 : 0 < s ^ (-η) := Real.rpow_pos_of_pos hspos _
        rw [h1]
        have : (-2 * rv s * s - gv s) / s ^ 2 * s ^ (-η) + φ s * (-η * (s ^ (-η) / s)) =
            ((-2 * rv s * s - gv s) / s ^ 2 - η / s * φ s) * s ^ (-η) := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (by simp only [hφdef]; linarith) h3.le
    have key := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only [hφdef, Real.rpow_neg hbpos.le, Real.rpow_neg ha.le, ← div_eq_mul_inv] at key
    rw [div_le_div_iff₀ hp1 hp2] at key
    rw [Real.div_rpow hbpos.le ha.le, div_mul_eq_mul_div, le_div_iff₀ hp2]
    linarith [key]

theorem backward_doubling_of_quadratic_ode {f : ℝ → ℝ} {c b M C : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hcont : ContinuousOn f (Icc c b))
    (hdiff : ∀ t ∈ Ioc c b, DifferentiableWithinAt ℝ f (Iic t) t)
    (hP2 : ∀ t ∈ Ioc c b, M < f t → |derivWithin f (Iic t) t| ≤ C * f t ^ 2)
    (hb : f b ≤ M) (hwin : b - c ≤ (12 * C * M)⁻¹) :
    ∀ t ∈ Icc c b, f t ≤ 2 * M := by
  set β : ℝ := 2 / (3 * M) with hβ
  let h : ℝ → ℝ := fun σ => f (b - σ)
  let h' : ℝ → ℝ := fun σ => -derivWithin f (Iic (b - σ)) (b - σ)
  let den : ℝ → ℝ := fun σ => β - 2 * C * σ
  let B : ℝ → ℝ := fun σ => (den σ)⁻¹
  let B' : ℝ → ℝ := fun σ => 2 * C / den σ ^ 2
  have hwin' : (b - c) * (12 * C * M) ≤ 1 := by
    have hpos : 0 < 12 * C * M := by positivity
    calc (b - c) * (12 * C * M) ≤ (12 * C * M)⁻¹ * (12 * C * M) :=
          mul_le_mul_of_nonneg_right hwin hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hden : ∀ σ, 0 ≤ σ → σ ≤ b - c → 1 / (2 * M) ≤ den σ := by
    intro σ hσ0 hσ
    have h1 : σ * (12 * C * M) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hσ (by positivity)) hwin'
    have h2 : 2 * C * σ ≤ 1 / (6 * M) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : β = 1 / (2 * M) + 1 / (6 * M) := by
      rw [hβ]; field_simp; ring
    change 1 / (2 * M) ≤ β - 2 * C * σ
    linarith
  have hdenpos : ∀ σ, 0 ≤ σ → σ ≤ b - c → 0 < den σ := fun σ h0 h1 =>
    lt_of_lt_of_le (by positivity) (hden σ h0 h1)
  have hB_le : ∀ σ, 0 ≤ σ → σ ≤ b - c → B σ ≤ 2 * M := by
    intro σ h0 h1
    have hd := hden σ h0 h1
    have hp : 0 < 1 / (2 * M) := by positivity
    calc B σ = (den σ)⁻¹ := rfl
      _ ≤ (1 / (2 * M))⁻¹ := inv_anti₀ hp hd
      _ = 2 * M := by rw [one_div, inv_inv]
  have hB_ge : ∀ σ, 0 ≤ σ → σ ≤ b - c → 3 * M / 2 ≤ B σ := by
    intro σ h0 h1
    have hd := hdenpos σ h0 h1
    have hle : den σ ≤ β := by
      change β - 2 * C * σ ≤ β
      nlinarith
    calc 3 * M / 2 = β⁻¹ := by rw [hβ]; field_simp
      _ ≤ (den σ)⁻¹ := inv_anti₀ hd hle
  have hh' : ∀ σ ∈ Ico (0 : ℝ) (b - c), HasDerivWithinAt h (h' σ) (Ici σ) σ := by
    intro σ hσ
    have ht : b - σ ∈ Ioc c b := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hf := (hdiff (b - σ) ht).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun σ : ℝ => b - σ) (-1) (Ici σ) σ :=
      ((hasDerivAt_id σ).const_sub b).hasDerivWithinAt
    have hmaps : MapsTo (fun σ : ℝ => b - σ) (Ici σ) (Iic (b - σ)) := by
      intro x hx; simp only [mem_Ici] at hx; simp only [mem_Iic]; linarith
    have hcomp := hf.comp σ hlin hmaps
    have heq : derivWithin f (Iic (b - σ)) (b - σ) * (-1) = h' σ := by
      simp only [h', mul_neg, mul_one]
    rw [heq] at hcomp
    exact hcomp
  have hhc : ContinuousOn h (Icc 0 (b - c)) := by
    have hmaps : MapsTo (fun σ : ℝ => b - σ) (Icc 0 (b - c)) (Icc c b) := by
      intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact hcont.comp (continuousOn_const.sub continuousOn_id) hmaps
  have hBc : ContinuousOn B (Icc 0 (b - c)) := by
    refine ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      ?_
    intro σ hσ; exact (hdenpos σ hσ.1 hσ.2).ne'
  have hB' : ∀ σ ∈ Ico (0 : ℝ) (b - c), HasDerivWithinAt B (B' σ) (Ici σ) σ := by
    intro σ hσ
    have hd : HasDerivAt den (-(2 * C)) σ := by
      have := ((hasDerivAt_id σ).const_mul (2 * C)).const_sub β
      simpa [den, mul_one] using this
    have hinv := hd.inv (hdenpos σ hσ.1 hσ.2.le).ne'
    have heq : -(-(2 * C)) / den σ ^ 2 = B' σ := by simp only [neg_neg, B']
    rw [heq] at hinv
    exact hinv.hasDerivWithinAt
  intro t0 ht0
  have hbc : 0 ≤ b - c := by linarith [ht0.1, ht0.2]
  have ha : h 0 ≤ B 0 := by
    have h0 := hB_ge 0 le_rfl hbc
    change f (b - 0) ≤ B 0
    rw [sub_zero]
    linarith
  have bound : ∀ σ ∈ Ico (0 : ℝ) (b - c), h σ = B σ → h' σ < B' σ := by
    intro σ hσ heq
    have ht : b - σ ∈ Ioc c b := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hge := hB_ge σ hσ.1 hσ.2.le
    have hd := hdenpos σ hσ.1 hσ.2.le
    have hfM : M < f (b - σ) := by
      change f (b - σ) = B σ at heq
      rw [heq]; linarith
    have hd2 := hP2 (b - σ) ht hfM
    have hfB : f (b - σ) = (den σ)⁻¹ := heq
    rw [hfB] at hd2
    have hneg : h' σ ≤ |derivWithin f (Iic (b - σ)) (b - σ)| := by
      simp only [h']; exact neg_le_abs _
    have hsq : C * ((den σ)⁻¹) ^ 2 < B' σ := by
      simp only [B', inv_pow, div_eq_mul_inv]
      have : 0 < (den σ ^ 2)⁻¹ := by positivity
      nlinarith
    linarith
  have hcmp := image_le_of_deriv_right_lt_deriv_boundary' hhc hh' ha hBc hB' bound
  have hσ : b - t0 ∈ Icc (0 : ℝ) (b - c) := ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
  have h1 := hcmp hσ
  have h2 := hB_le (b - t0) hσ.1 hσ.2
  have : h (b - t0) = f t0 := by simp only [h, sub_sub_cancel]
  linarith

end DifferentialGeometry.Analysis
