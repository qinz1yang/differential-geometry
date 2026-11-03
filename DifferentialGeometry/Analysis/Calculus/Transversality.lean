module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

set_option autoImplicit false

open Set Filter

noncomputable section

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem uniform_taylor_bound {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [ProperSpace E] {φ : E → F'} {W : Set E} (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ z : E, ‖z - y‖ ≤ r →
      z ∈ W ∧ ‖φ z - φ y - fderiv ℝ φ y (z - y)‖ ≤ C * ‖z - y‖ ^ 2 ∧
        ‖fderiv ℝ φ z - fderiv ℝ φ y‖ ≤ C * ‖z - y‖ := by
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  set T : Set E := Metric.cthickening r K with hTdef
  have hTc : IsCompact T := hK.cthickening
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ φ) W := hφ.fderiv_of_isOpen hW (by norm_num)
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) W :=
    hD1.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ φ)) (hD2c.mono hrW)
  have hφd : ∀ x ∈ W, DifferentiableAt ℝ φ x := fun x hx =>
    ((hφ.differentiableOn (by norm_num)) x hx).differentiableAt (hW.mem_nhds hx)
  have hDd : ∀ x ∈ W, DifferentiableAt ℝ (fderiv ℝ φ) x := fun x hx =>
    ((hD1.differentiableOn one_ne_zero) x hx).differentiableAt (hW.mem_nhds hx)
  refine ⟨r, max M 0, hr, le_max_right _ _, ?_⟩
  intro y hy z hz
  have hball : Metric.closedBall y r ⊆ W :=
    (Metric.closedBall_subset_cthickening hy r).trans hrW
  have hballT : Metric.closedBall y r ⊆ T := Metric.closedBall_subset_cthickening hy r
  have hyB : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hr.le
  have hzB : z ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz
  have hDlip : ∀ x ∈ Metric.closedBall y r,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ max M 0 * ‖x - y‖ := by
    intro x hx
    exact (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hDd w (hball hw))
      (fun w hw => (hM w (hballT hw)).trans (le_max_left _ _)) hyB hx
  refine ⟨hball hzB, ?_, hDlip z hzB⟩
  set ρ : ℝ := ‖z - y‖ with hρ
  have hsub : Metric.closedBall y ρ ⊆ Metric.closedBall y r :=
    _root_.Metric.closedBall_subset_closedBall hz
  have hyρ : y ∈ Metric.closedBall y ρ := Metric.mem_closedBall_self (norm_nonneg _)
  have hzρ : z ∈ Metric.closedBall y ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have key := (convex_closedBall y ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => φ x - fderiv ℝ φ y x) (f' := fun x => fderiv ℝ φ x - fderiv ℝ φ y)
    (C := max M 0 * ρ)
    (fun x hx => (((hφd x (hball (hsub hx))).hasFDerivAt).sub
      (fderiv ℝ φ y).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => by
      refine (hDlip x (hsub hx)).trans ?_
      have : ‖x - y‖ ≤ ρ := by
        have := hx; rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this
      exact mul_le_mul_of_nonneg_left this (le_max_right _ _))
    hyρ hzρ
  have heq : (φ z - fderiv ℝ φ y z) - (φ y - fderiv ℝ φ y y)
      = φ z - φ y - fderiv ℝ φ y (z - y) := by
    rw [map_sub]; abel
  rw [heq] at key
  calc ‖φ z - φ y - fderiv ℝ φ y (z - y)‖ ≤ max M 0 * ρ * ‖z - y‖ := key
    _ = max M 0 * ‖z - y‖ ^ 2 := by rw [hρ]; ring


theorem exists_dist_le_mul_norm_of_transverse {E Ea Eb : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
    {N : E → ℝ} {a : E → Ea} {b : E → Eb} {σ : ℝ → E} {s₁ s₂ : ℝ} {W : Set E}
    (hW : IsOpen W) (hσc : ContinuousOn σ (Icc s₁ s₂))
    (hσW : ∀ s ∈ Icc s₁ s₂, σ s ∈ W) (hN : ContDiffOn ℝ 2 N W) (ha : ContDiffOn ℝ 2 a W)
    (hb : ContDiffOn ℝ 2 b W)
    (hσ : ∀ s ∈ Icc s₁ s₂, N (σ s) = s ∧ a (σ s) = 0 ∧ b (σ s) = 0)
    (hker : ∀ s ∈ Icc s₁ s₂, ∀ w : E, fderiv ℝ N (σ s) w = 0 → fderiv ℝ a (σ s) w = 0 →
      fderiv ℝ b (σ s) w = 0 → w = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ y : E, N y ∈ Icc s₁ s₂ → ‖y - σ (N y)‖ ≤ r →
      y ∈ W ∧ ‖y - σ (N y)‖ ≤ C * (‖a y‖ + ‖b y‖) := by
  classical
  set K : Set E := σ '' Icc s₁ s₂ with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hσc
  have hKW : K ⊆ W := by
    rintro _ ⟨s, hs, rfl⟩
    exact hσW s hs
  obtain ⟨rN, CN, hrN, hCN, hTN⟩ := uniform_taylor_bound hW hN hK hKW
  obtain ⟨ra, Ca, hra, hCa, hTa⟩ := uniform_taylor_bound hW ha hK hKW
  obtain ⟨rb, Cb, hrb, hCb, hTb⟩ := uniform_taylor_bound hW hb hK hKW
  have hmaps : MapsTo σ (Icc s₁ s₂) W := fun s hs => hσW s hs
  have hcN : ContinuousOn (fun s => fderiv ℝ N (σ s)) (Icc s₁ s₂) :=
    (hN.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hσc hmaps
  have hca : ContinuousOn (fun s => fderiv ℝ a (σ s)) (Icc s₁ s₂) :=
    (ha.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hσc hmaps
  have hcb : ContinuousOn (fun s => fderiv ℝ b (σ s)) (Icc s₁ s₂) :=
    (hb.continuousOn_fderiv_of_isOpen hW (by norm_num)).comp hσc hmaps
  let f : ℝ × E → ℝ := fun p =>
    ‖fderiv ℝ N (σ p.1) p.2‖ + ‖fderiv ℝ a (σ p.1) p.2‖ + ‖fderiv ℝ b (σ p.1) p.2‖
  set S : Set (ℝ × E) := Icc s₁ s₂ ×ˢ Metric.sphere (0 : E) 1 with hSdef
  have hfst : MapsTo Prod.fst S (Icc s₁ s₂) := fun p hp => hp.1
  have hcont : ContinuousOn f S := by
    have h1 := (hcN.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    have h2 := (hca.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    have h3 := (hcb.comp continuousOn_fst hfst).clm_apply continuousOn_snd
    exact (h1.norm.add h2.norm).add h3.norm
  have hscale : ∀ s : ℝ, ∀ w : E, w ≠ 0 → f (s, ‖w‖⁻¹ • w) = ‖w‖⁻¹ * f (s, w) := by
    intro s w _
    simp only [f, map_smul, norm_smul, norm_inv, norm_norm]
    ring
  have hsph : ∀ w : E, w ≠ 0 → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have hfnn : ∀ p : ℝ × E, 0 ≤ f p := fun p => by positivity
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc s₁ s₂, ∀ w : E, m * ‖w‖ ≤ f (s, w) := by
    by_cases hne : S.Nonempty
    · obtain ⟨p, hp, hmin⟩ :=
        (isCompact_Icc.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn hne hcont
      have hp2 : p.2 ≠ 0 := by
        intro h0
        have := hp.2
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at this
        exact zero_ne_one this
      refine ⟨f p, ?_, ?_⟩
      · by_contra hle
        have h0 : f p = 0 := le_antisymm (not_lt.mp hle) (hfnn p)
        have n1 := norm_nonneg (fderiv ℝ N (σ p.1) p.2)
        have n2 := norm_nonneg (fderiv ℝ a (σ p.1) p.2)
        have n3 := norm_nonneg (fderiv ℝ b (σ p.1) p.2)
        have e : ‖fderiv ℝ N (σ p.1) p.2‖ + ‖fderiv ℝ a (σ p.1) p.2‖
            + ‖fderiv ℝ b (σ p.1) p.2‖ = 0 := h0
        apply hp2
        apply hker p.1 hp.1 p.2
        · exact norm_eq_zero.mp (by linarith)
        · exact norm_eq_zero.mp (by linarith)
        · exact norm_eq_zero.mp (by linarith)
      · intro s hs w
        by_cases hw : w = 0
        · subst hw
          simp only [norm_zero, mul_zero]
          exact hfnn _
        · have hmem : (s, ‖w‖⁻¹ • w) ∈ S := ⟨hs, hsph w hw⟩
          have h1 : f p ≤ f (s, ‖w‖⁻¹ • w) := hmin hmem
          rw [hscale s w hw] at h1
          have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
          calc f p * ‖w‖ ≤ (‖w‖⁻¹ * f (s, w)) * ‖w‖ :=
                mul_le_mul_of_nonneg_right h1 hwpos.le
            _ = f (s, w) := by field_simp
    · refine ⟨1, one_pos, ?_⟩
      intro s hs w
      by_cases hw : w = 0
      · subst hw
        simp only [norm_zero, mul_zero]
        exact hfnn _
      · exact absurd ⟨(s, ‖w‖⁻¹ • w), hs, hsph w hw⟩ hne
  obtain ⟨m, hm0, hmf⟩ := hm
  set D : ℝ := CN + Ca + Cb with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨min (min rN ra) (min rb (m / (2 * (D + 1)))), 2 / m, ?_, by positivity, ?_⟩
  · have : 0 < m / (2 * (D + 1)) := by positivity
    exact lt_min (lt_min hrN hra) (lt_min hrb this)
  intro y hy hyr
  set s := N y with hs
  set x := σ s with hx
  have hxK : x ∈ K := ⟨s, hy, rfl⟩
  obtain ⟨hNx, hax, hbx⟩ := hσ s hy
  have hr1 : ‖y - x‖ ≤ rN := hyr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : ‖y - x‖ ≤ ra := hyr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : ‖y - x‖ ≤ rb := hyr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : ‖y - x‖ ≤ m / (2 * (D + 1)) :=
    hyr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hyW, hN1, -⟩ := hTN x hxK y hr1
  obtain ⟨-, ha1, -⟩ := hTa x hxK y hr2
  obtain ⟨-, hb1, -⟩ := hTb x hxK y hr3
  refine ⟨hyW, ?_⟩
  set z := y - x with hz
  have eN : N y - N x = 0 := by rw [hNx]; exact sub_self _
  rw [eN, zero_sub, norm_neg] at hN1
  rw [hax, sub_zero] at ha1
  rw [hbx, sub_zero] at hb1
  have ha2 : ‖fderiv ℝ a x z‖ ≤ ‖a y‖ + Ca * ‖z‖ ^ 2 := by
    have : fderiv ℝ a x z = a y - (a y - fderiv ℝ a x z) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb2 : ‖fderiv ℝ b x z‖ ≤ ‖b y‖ + Cb * ‖z‖ ^ 2 := by
    have : fderiv ℝ b x z = b y - (b y - fderiv ℝ b x z) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hmz : m * ‖z‖ ≤ f (s, z) := hmf s hy z
  have hfz : f (s, z) = ‖fderiv ℝ N x z‖ + ‖fderiv ℝ a x z‖ + ‖fderiv ℝ b x z‖ := rfl
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hDz : D * ‖z‖ ≤ m / 2 := by
    have h1 : D * ‖z‖ ≤ (D + 1) * ‖z‖ := by nlinarith
    have h2 : (D + 1) * ‖z‖ ≤ (D + 1) * (m / (2 * (D + 1))) :=
      mul_le_mul_of_nonneg_left hr4 (by linarith)
    have h3 : (D + 1) * (m / (2 * (D + 1))) = m / 2 := by
      field_simp
    linarith
  have hDz2 : D * ‖z‖ ^ 2 ≤ m / 2 * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hDz hz0
    nlinarith
  have hmain : m / 2 * ‖z‖ ≤ ‖a y‖ + ‖b y‖ := by
    have : m * ‖z‖ ≤ ‖a y‖ + ‖b y‖ + D * ‖z‖ ^ 2 := by
      rw [hD]; nlinarith
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  nlinarith


end DifferentialGeometry.Analysis
