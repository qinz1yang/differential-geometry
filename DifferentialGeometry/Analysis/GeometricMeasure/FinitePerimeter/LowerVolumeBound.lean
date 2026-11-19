/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter.Defs
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import DifferentialGeometry.Analysis.Calculus.Derivative.LocallyLipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter

private theorem exists_radial_cutoff : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (s ρ : ℝ), 0 < s → s < ρ → ∃ ζ : EuclideanSpace ℝ (Fin N) → ℝ, (∃ K : ℝ≥0, LipschitzWith K ζ) ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Metric.closedBall x ρ ∧ (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) ∧ (∀ y ∈ Metric.ball x s, ζ y = 1) ∧ (∀ y ∉ Metric.ball x ρ, ζ y = 0) ∧ ∀ G : Set (EuclideanSpace ℝ (Fin N)), NullMeasurableSet G volume → ∫ y in G, ‖fderiv ℝ ζ y‖ = ((volume (G ∩ Metric.ball x ρ)).toReal - (volume (G ∩ Metric.ball x s)).toReal) / (ρ - s) := by
  intro N x s ρ hs hsρ
  have hc : 0 < ρ - s := sub_pos.mpr hsρ
  set K : ℝ≥0 := ⟨(ρ - s)⁻¹, (inv_pos.mpr hc).le⟩ with hK
  set ζ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ min 1 (max 0 ((ρ - dist y x) / (ρ - s))) with hζ
  have hlip : LipschitzWith K ζ := by
    have hg : LipschitzWith K fun y : EuclideanSpace ℝ (Fin N) ↦ (ρ - dist y x) / (ρ - s) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, show (ρ - dist a x) / (ρ - s) - (ρ - dist b x) / (ρ - s) =
        (ρ - s)⁻¹ * (dist b x - dist a x) by ring, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le b a x).trans_eq (dist_comm b a))
        (inv_pos.mpr hc).le
    exact (hg.const_max 0).const_min 1
  have hone : ∀ y : EuclideanSpace ℝ (Fin N), dist y x < s → ζ y = 1 := by
    intro y hy
    have h1 : 1 ≤ (ρ - dist y x) / (ρ - s) := by
      rw [le_div_iff₀ hc]; linarith
    exact min_eq_left (le_max_of_le_right h1)
  have hzero : ∀ y : EuclideanSpace ℝ (Fin N), ρ ≤ dist y x → ζ y = 0 := by
    intro y hy
    have h1 : (ρ - dist y x) / (ρ - s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    simp only [hζ, max_eq_left h1, min_eq_right zero_le_one]
  have hval : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1 := fun y ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hout : ∀ y ∉ Metric.ball x ρ, ζ y = 0 := fun y hy ↦
    hzero y (not_lt.mp (mt Metric.mem_ball.mpr hy))
  have htsupp : tsupport ζ ⊆ Metric.closedBall x ρ := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra hyρ
    exact (Function.mem_support.mp hy) (hout y fun hb ↦ hyρ (Metric.ball_subset_closedBall hb))
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin N) ↦ dist z x := continuous_id.dist continuous_const
  have hpt : ∀ y : EuclideanSpace ℝ (Fin N), dist y x ≠ s → dist y x ≠ ρ →
      ‖fderiv ℝ ζ y‖ = (Metric.ball x ρ \ Metric.ball x s).indicator (fun _ ↦ (ρ - s)⁻¹) y := by
    intro y hys hyρ
    rcases lt_or_gt_of_ne hys with h1 | h1
    · have hev : ∀ᶠ z in 𝓝 y, dist z x < s := (hcont.tendsto y).eventually (gt_mem_nhds h1)
      have hEq : ζ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hev] with z hz using hone z hz
      have hnA : y ∉ Metric.ball x ρ \ Metric.ball x s := fun h ↦ h.2 (Metric.mem_ball.mpr h1)
      rw [Set.indicator_of_notMem hnA, hEq.fderiv_eq, fderiv_const_apply, norm_zero]
    rcases lt_or_gt_of_ne hyρ with h2 | h2
    · have hyA : y ∈ Metric.ball x ρ \ Metric.ball x s :=
        ⟨Metric.mem_ball.mpr h2, fun h ↦ lt_asymm (Metric.mem_ball.mp h) h1⟩
      rw [Set.indicator_of_mem hyA]
      set g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (ρ - ‖z - x‖) * (ρ - s)⁻¹ with hg
      have hev1 : ∀ᶠ z in 𝓝 y, s < dist z x := (hcont.tendsto y).eventually (lt_mem_nhds h1)
      have hev2 : ∀ᶠ z in 𝓝 y, dist z x < ρ := (hcont.tendsto y).eventually (gt_mem_nhds h2)
      have hEq : ζ =ᶠ[𝓝 y] g := by
        filter_upwards [hev1, hev2] with z hz1 hz2
        have hlo : 0 ≤ (ρ - dist z x) / (ρ - s) := div_nonneg (by linarith) hc.le
        have hhi : (ρ - dist z x) / (ρ - s) ≤ 1 := by rw [div_le_one hc]; linarith
        simp only [hζ, hg]
        rw [max_eq_right hlo, min_eq_right hhi, dist_eq_norm, div_eq_mul_inv]
      set v : EuclideanSpace ℝ (Fin N) := y - x with hv
      have hvpos : 0 < ‖v‖ := by rw [hv, ← dist_eq_norm]; linarith
      have hvne : v ≠ 0 := norm_pos_iff.mp hvpos
      have hgd : DifferentiableAt ℝ g y :=
        (((differentiableAt_id.sub_const x).norm ℝ hvne).const_sub ρ).mul_const (ρ - s)⁻¹
      have hline : HasDerivAt (fun t : ℝ ↦ g (y + t • v)) (fderiv ℝ g y v) 0 := by
        have hℓ : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        exact hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
      have hline' : HasDerivAt (fun t : ℝ ↦ g (y + t • v)) (-(‖v‖ / (ρ - s))) 0 := by
        have haff : HasDerivAt (fun t : ℝ ↦ (ρ - (1 + t) * ‖v‖) * (ρ - s)⁻¹)
            (-(‖v‖ / (ρ - s))) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖v‖).const_sub ρ).mul_const
            (ρ - s)⁻¹ |>.congr_deriv (by ring)
        refine haff.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
        have h1t : 0 ≤ 1 + t := by linarith [show (-1 : ℝ) < t from ht]
        have hyt : y + t • v - x = (1 + t) • v := by rw [add_smul, one_smul, hv]; abel
        simp only [hg]
        rw [hyt, norm_smul, Real.norm_of_nonneg h1t]
      have hgv : fderiv ℝ g y v = -(‖v‖ / (ρ - s)) := hline.unique hline'
      refine le_antisymm (norm_fderiv_le_of_lipschitz ℝ hlip) ?_
      rw [hEq.fderiv_eq]
      have h := (fderiv ℝ g y).le_opNorm v
      rw [hgv, norm_neg, Real.norm_of_nonneg (div_nonneg hvpos.le hc.le), div_eq_inv_mul] at h
      exact le_of_mul_le_mul_right h hvpos
    · have hev : ∀ᶠ z in 𝓝 y, ρ < dist z x := (hcont.tendsto y).eventually (lt_mem_nhds h2)
      have hEq : ζ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev] with z hz using hzero z hz.le
      have hnA : y ∉ Metric.ball x ρ \ Metric.ball x s := fun h ↦
        lt_asymm (Metric.mem_ball.mp h.1) h2
      rw [Set.indicator_of_notMem hnA, hEq.fderiv_eq, fderiv_const_apply, norm_zero]
  have hsph : ∀ r : ℝ, 0 < r → volume (Metric.sphere x r) = 0 := by
    intro r hr
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin N)) with hsub | hnt
    · have : Metric.sphere x r = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
        rw [Metric.mem_sphere, Subsingleton.elim y x, dist_self] at hy
        exact hr.ne hy
      rw [this, measure_empty]
    · exact Measure.addHaar_sphere volume x r
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      ‖fderiv ℝ ζ y‖ = (Metric.ball x ρ \ Metric.ball x s).indicator (fun _ ↦ (ρ - s)⁻¹) y := by
    have h0 : volume (Metric.sphere x s ∪ Metric.sphere x ρ) = 0 :=
      measure_union_null (hsph s hs) (hsph ρ (hs.trans hsρ))
    filter_upwards [compl_mem_ae_iff.mpr h0] with y hy
    simp only [Set.mem_compl_iff, Set.mem_union, Metric.mem_sphere, not_or] at hy
    exact hpt y hy.1 hy.2
  refine ⟨ζ, ⟨K, hlip⟩, (isCompact_closedBall x ρ).of_isClosed_subset (isClosed_tsupport ζ) htsupp,
    htsupp, hval, fun y hy ↦ hone y (Metric.mem_ball.mp hy), hout, fun G hG ↦ ?_⟩
  have hAm : MeasurableSet (Metric.ball x ρ \ Metric.ball x s) :=
    measurableSet_ball.diff measurableSet_ball
  have hint : ∫ y in G, ‖fderiv ℝ ζ y‖ =
      ∫ y in G, (Metric.ball x ρ \ Metric.ball x s).indicator (fun _ ↦ (ρ - s)⁻¹) y :=
    integral_congr_ae (ae_restrict_of_ae hae)
  have hset : (Metric.ball x ρ \ Metric.ball x s) ∩ G =
      (G ∩ Metric.ball x ρ) \ (G ∩ Metric.ball x s) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hsub : G ∩ Metric.ball x s ⊆ G ∩ Metric.ball x ρ :=
    Set.inter_subset_inter_right G (Metric.ball_subset_ball hsρ.le)
  have hfin : volume (G ∩ Metric.ball x ρ) ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [hint, integral_indicator_const _ hAm, measureReal_restrict_apply hAm, smul_eq_mul, hset,
    measureReal_def, measure_sdiff hsub (hG.inter measurableSet_ball.nullMeasurableSet)
      (ne_top_of_le_ne_top hfin (measure_mono hsub)),
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin, div_eq_mul_inv]
private theorem exists_mollifier_seq : ∀ (N : ℕ) (r : ℝ), 0 < r → ∃ ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ j, ContDiff ℝ 1 (ρ j)) ∧ (∀ j, HasCompactSupport (ρ j)) ∧ (∀ j y, 0 ≤ ρ j y) ∧ (∀ j, ∫ y, ρ j y = 1) ∧ (∀ j, tsupport (ρ j) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (r / ((j : ℝ) + 1))) ∧ ∀ G : Set (EuclideanSpace ℝ (Fin N)), NullMeasurableSet G volume → (∀ j, ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ ∫ z in G, ρ j (y - z))) ∧ (∀ j y, 0 ≤ (∫ z in G, ρ j (y - z)) ∧ (∫ z in G, ρ j (y - z)) ≤ 1) ∧ (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ ∫ z in G, ρ j (y - z)) atTop (𝓝 (G.indicator (fun _ ↦ (1 : ℝ)) y))) ∧ ∀ h : EuclideanSpace ℝ (Fin N) → ℝ, Integrable h → Tendsto (fun j ↦ ∫ y, (∫ z in G, ρ j (y - z)) * h y) atTop (𝓝 (∫ y in G, h y)) := by
  intro N r hr
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ, ∀ j, s j = r / ((j : ℝ) + 1) :=
    ⟨fun j ↦ r / ((j : ℝ) + 1), fun _ ↦ rfl⟩
  have hs : ∀ j, 0 < s j := fun j ↦ by rw [hs_def]; positivity
  obtain ⟨φ, hφin, hφout⟩ : ∃ φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)),
      (∀ j, (φ j).rIn = s j / 2) ∧ ∀ j, (φ j).rOut = s j :=
    ⟨fun j ↦ ⟨s j / 2, s j, half_pos (hs j), half_lt_self (hs j)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hφint : ∀ j, Integrable (φ j) (volume : Measure (EuclideanSpace ℝ (Fin N))) := fun j ↦
    (φ j).continuous.integrable_of_hasCompactSupport (φ j).hasCompactSupport
  have hball : ∀ (x : EuclideanSpace ℝ (Fin N)) (t : ℝ), 0 < t → 0 < volume.real (Metric.closedBall x t) :=
    fun x t ht ↦ ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x ht).ne'
      measure_closedBall_lt_top.ne
  have hφlow : ∀ j, volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j / 2)) ≤ ∫ x, φ j x := by
    intro j
    calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j / 2))
        = ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j / 2), (1 : ℝ) := by simp
      _ = ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j / 2), φ j x :=
          setIntegral_congr_fun measurableSet_closedBall fun x hx ↦
            ((φ j).one_of_mem_closedBall (by rwa [hφin])).symm
      _ ≤ ∫ x, φ j x :=
          setIntegral_le_integral (hφint j) (Eventually.of_forall fun x ↦ (φ j).nonneg)
  have hc : ∀ j, 0 < ∫ x, φ j x := fun j ↦ (hball 0 _ (half_pos (hs j))).trans_le (hφlow j)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ, ∀ j x, ρ j x = (∫ y, φ j y)⁻¹ * φ j x :=
    ⟨fun j x ↦ (∫ y, φ j y)⁻¹ * φ j x, fun _ _ ↦ rfl⟩
  have hρfun : ∀ j, ρ j = fun x ↦ (∫ y, φ j y)⁻¹ * φ j x := fun j ↦ funext (hρ j)
  have hρ_diff : ∀ j, ContDiff ℝ 1 (ρ j) := fun j ↦ by
    rw [hρfun]
    exact contDiff_const.mul ((φ j).contDiff (n := 1))
  have hρ_nonneg : ∀ j x, 0 ≤ ρ j x := fun j x ↦ by
    rw [hρ]
    exact mul_nonneg (inv_nonneg.2 (hc j).le) (φ j).nonneg
  have hρ_le : ∀ j x, ρ j x ≤ (∫ y, φ j y)⁻¹ := fun j x ↦ by
    rw [hρ]
    exact mul_le_of_le_one_right (inv_nonneg.2 (hc j).le) (φ j).le_one
  have hρ_tsupp : ∀ j, tsupport (ρ j) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j) := fun j ↦ by
    rw [hρfun, ← hφout j, ← (φ j).tsupport_eq]
    exact tsupport_mul_subset_right
  have hρ_zero : ∀ j x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j) → ρ j x = 0 :=
    fun j x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρ_tsupp j h)
  have hρ_cs : ∀ j, HasCompactSupport (ρ j) := fun j ↦
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hρ_tsupp j)
  have hρ_integrable : ∀ j, Integrable (ρ j) (volume : Measure (EuclideanSpace ℝ (Fin N))) := fun j ↦
    (hρ_diff j).continuous.integrable_of_hasCompactSupport (hρ_cs j)
  have hρ_int : ∀ j, ∫ x, ρ j x = 1 := fun j ↦ by
    simp_rw [hρ]
    rw [integral_const_mul, inv_mul_cancel₀ (hc j).ne']
  refine ⟨ρ, hρ_diff, hρ_cs, hρ_nonneg, hρ_int, fun j ↦ by rw [← hs_def]; exact hρ_tsupp j,
    fun G hG ↦ ?_⟩
  have hu_int : ∀ j (y : EuclideanSpace ℝ (Fin N)), Integrable (fun z ↦ ρ j (y - z)) (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    fun j y ↦ (hρ_integrable j).comp_sub_left y
  have hu_total : ∀ j (y : EuclideanSpace ℝ (Fin N)), ∫ z, ρ j (y - z) = 1 := fun j y ↦ by
    rw [integral_sub_left_eq_self (ρ j) volume y, hρ_int]
  have hu_bd : ∀ j y, 0 ≤ (∫ z in G, ρ j (y - z)) ∧ (∫ z in G, ρ j (y - z)) ≤ 1 := fun j y ↦
    ⟨integral_nonneg fun z ↦ hρ_nonneg j _,
      (setIntegral_le_integral (hu_int j y) (Eventually.of_forall fun z ↦ hρ_nonneg j _)).trans
        (hu_total j y).le⟩
  have hLip : ∀ j, ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ ∫ z in G, ρ j (y - z)) := by
    intro j
    obtain ⟨C, hC⟩ :=
      ContDiff.lipschitzWith_of_hasCompactSupport (hρ_cs j) (hρ_diff j) one_ne_zero
    obtain ⟨B, hB⟩ : ∃ B : Set (EuclideanSpace ℝ (Fin N)), B = Metric.closedBall 0 (s j) := ⟨_, rfl⟩
    have hBm : MeasurableSet B := by rw [hB]; exact measurableSet_closedBall
    have hBfin : volume B ≠ ⊤ := by rw [hB]; exact measure_closedBall_lt_top.ne
    have hzero : ∀ x, x ∉ B → ρ j x = 0 := by rw [hB]; exact hρ_zero j
    have hind : ∀ x, 0 ≤ B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) x :=
      Set.indicator_nonneg fun _ _ ↦ zero_le_one
    have hind_int : ∀ y : EuclideanSpace ℝ (Fin N),
        Integrable (fun z ↦ B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y - z)) volume := fun y ↦
      ((integrable_indicator_iff hBm).2 (integrableOn_const (C := (1 : ℝ)) hBfin)).comp_sub_left y
    have hpt : ∀ a b : EuclideanSpace ℝ (Fin N), |ρ j a - ρ j b| ≤
        C * ‖a - b‖ * (B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) a + B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) b) := by
      intro a b
      have hab : |ρ j a - ρ j b| ≤ C * ‖a - b‖ := by
        rw [← Real.dist_eq, ← dist_eq_norm]
        exact hC.dist_le_mul a b
      have h0 : 0 ≤ (C : ℝ) * ‖a - b‖ := by positivity
      by_cases hmem : a ∈ B ∨ b ∈ B
      · have h1 : (1 : ℝ) ≤ B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) a + B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) b := by
          rcases hmem with h | h <;> rw [Set.indicator_of_mem h, Pi.one_apply]
          · linarith [hind b]
          · linarith [hind a]
        calc |ρ j a - ρ j b| ≤ C * ‖a - b‖ * 1 := by rw [mul_one]; exact hab
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0
      obtain ⟨ha, hb⟩ := not_or.1 hmem
      rw [hzero a ha, hzero b hb, sub_zero, abs_zero]
      exact mul_nonneg h0 (add_nonneg (hind a) (hind b))
    refine ⟨C * (2 * (volume B).toNNReal), LipschitzWith.of_dist_le_mul fun y y' ↦ ?_⟩
    change dist (∫ z in G, ρ j (y - z)) (∫ z in G, ρ j (y' - z)) ≤ _
    rw [Real.dist_eq, ← integral_sub (hu_int j y).integrableOn (hu_int j y').integrableOn]
    calc |∫ z in G, (ρ j (y - z) - ρ j (y' - z))|
        ≤ ∫ z in G, |ρ j (y - z) - ρ j (y' - z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, |ρ j (y - z) - ρ j (y' - z)| :=
          setIntegral_le_integral ((hu_int j y).sub (hu_int j y')).abs
            (Eventually.of_forall fun z ↦ abs_nonneg _)
      _ ≤ ∫ z, C * ‖y - y'‖ *
            (B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y - z) + B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) (y' - z)) := by
          refine integral_mono ((hu_int j y).sub (hu_int j y')).abs
            (((hind_int y).add (hind_int y')).const_mul _) fun z ↦ ?_
          simpa only [sub_sub_sub_cancel_right] using hpt (y - z) (y' - z)
      _ = C * ‖y - y'‖ * (volume.real B + volume.real B) := by
          rw [integral_const_mul, integral_add (hind_int y) (hind_int y'),
            integral_sub_left_eq_self (B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) volume y,
            integral_sub_left_eq_self (B.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ)) volume y',
            integral_indicator_one hBm]
      _ = ↑(C * (2 * (volume B).toNNReal)) * dist y y' := by
          simp only [NNReal.coe_mul, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal,
            dist_eq_norm, measureReal_def]
          ring
  have hχ : LocallyIntegrable (G.indicator fun _ ↦ (1 : ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    ((locallyIntegrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable volume G)).congr
      (indicator_ae_eq_of_ae_eq_set hG.toMeasurable_ae_eq)
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hs⟩
    rw [show s = fun j : ℕ ↦ r / ((j : ℝ) + 1) from funext hs_def]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsupp : ∀ j (y : EuclideanSpace ℝ (Fin N)),
      Function.support (fun z ↦ ρ j (y - z)) ⊆ Metric.closedBall y (s j) := by
    intro j y z hz
    by_contra hzB
    refine (Function.mem_support.1 hz) (hρ_zero j _ fun hmem ↦ hzB ?_)
    rw [Metric.mem_closedBall, dist_eq_norm']
    rwa [mem_closedBall_zero_iff] at hmem
  have hbound : ∀ j (y z : EuclideanSpace ℝ (Fin N)),
      |ρ j (y - z)| ≤ 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) / volume.real (Metric.closedBall y (s j)) := by
    intro j y z
    rw [abs_of_nonneg (hρ_nonneg j _), le_div_iff₀ (hball y _ (hs j))]
    refine (mul_le_mul_of_nonneg_right (hρ_le j _) (hball y _ (hs j)).le).trans ?_
    rw [inv_mul_le_iff₀ (hc j)]
    calc volume.real (Metric.closedBall y (s j))
        = 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (s j / 2)) := by
          rw [Measure.addHaar_real_closedBall' volume y (hs j).le,
            Measure.addHaar_real_closedBall' volume 0 (half_pos (hs j)).le, ← mul_assoc,
            ← mul_pow]
          congr 2
          ring
      _ ≤ 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) * ∫ x, φ j x :=
          mul_le_mul_of_nonneg_left (hφlow j) (by positivity)
      _ = (∫ x, φ j x) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := mul_comm _ _
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun j ↦ ∫ z in G, ρ j (y - z)) atTop (𝓝 (G.indicator (fun _ ↦ (1 : ℝ)) y)) := by
    filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (EuclideanSpace ℝ (Fin N)))).ae_tendsto_average_norm_sub
      hχ] with y hy
    have h1 : Tendsto (fun j ↦ ⨍ z in Metric.closedBall y (s j),
        ‖G.indicator (fun _ ↦ (1 : ℝ)) z - G.indicator (fun _ ↦ (1 : ℝ)) y‖) atTop (𝓝 0) :=
      (hy.comp (Besicovitch.tendsto_filterAt volume y)).comp hs0
    have h2 : Tendsto (fun j ↦ ∫ z, ρ j (y - z) • G.indicator (fun _ ↦ (1 : ℝ)) z) atTop
        (𝓝 (G.indicator (fun _ ↦ (1 : ℝ)) y)) :=
      tendsto_integral_smul_of_tendsto_average_norm_sub (2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) h1
        (Eventually.of_forall fun j ↦ hχ.integrableOn_isCompact (isCompact_closedBall _ _))
        (tendsto_const_nhds.congr fun j ↦ (hu_total j y).symm)
        (Eventually.of_forall fun j ↦ hsupp j y) (Eventually.of_forall fun j ↦ hbound j y)
    refine h2.congr fun j ↦ ?_
    rw [← integral_indicator₀ hG]
    congr 1
    funext z
    by_cases hz : z ∈ G <;> simp [hz]
  refine ⟨hLip, hu_bd, hae, fun h hh ↦ ?_⟩
  have hcont : ∀ j, Continuous (fun y ↦ ∫ z in G, ρ j (y - z)) := fun j ↦ by
    obtain ⟨L, hL⟩ := hLip j
    exact hL.continuous
  have hdom : ∀ j y, ‖(∫ z in G, ρ j (y - z)) * h y‖ ≤ ‖h y‖ := fun j y ↦ by
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_bd j y).1]
    exact (hu_bd j y).2
  have key : Tendsto (fun j ↦ ∫ y, (∫ z in G, ρ j (y - z)) * h y) atTop
      (𝓝 (∫ y, G.indicator (fun _ ↦ (1 : ℝ)) y * h y)) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ ‖h y‖)
      (fun j ↦ (hcont j).aestronglyMeasurable.mul hh.aestronglyMeasurable) hh.norm
      (fun j ↦ Eventually.of_forall (hdom j)) (hae.mono fun y hy ↦ hy.mul_const (h y))
  have hlim : ∫ y, G.indicator (fun _ ↦ (1 : ℝ)) y * h y = ∫ y in G, h y := by
    rw [← integral_indicator₀ hG]
    congr 1
    funext y
    by_cases hy : y ∈ G <;> simp [hy]
  rwa [hlim] at key
private theorem lipschitz_mul_fderiv_integral_le : ∀ (N : ℕ) (ζ u : EuclideanSpace ℝ (Fin N) → ℝ) (K L : ℝ≥0), LipschitzWith K ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) → LipschitzWith L u → (∀ y, 0 ≤ u y ∧ u y ≤ 1) → (∃ K' : ℝ≥0, LipschitzWith K' (fun y ↦ ζ y * u y)) ∧ HasCompactSupport (fun y ↦ ζ y * u y) ∧ ∫ y, ‖fderiv ℝ (fun y ↦ ζ y * u y) y‖ ≤ (∫ y, ζ y * ‖fderiv ℝ u y‖) + ∫ y, u y * ‖fderiv ℝ ζ y‖ := by
  intro N ζ u K L hζ hζc hζ0 hu hu01
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ∀ y, ζ y ≤ M := by
    obtain ⟨B, hB⟩ := hζ.continuous.bddAbove_range_of_hasCompactSupport hζc
    exact ⟨B.toNNReal, fun y ↦ (hB (Set.mem_range_self y)).trans (Real.le_coe_toNNReal B)⟩
  have hlip : LipschitzWith (M * L + K) (fun y ↦ ζ y * u y) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hu.dist_le_mul x y
    have h2 := hζ.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    calc |ζ x * u x - ζ y * u y| = |ζ x * (u x - u y) + u y * (ζ x - ζ y)| := by
          congr 1; ring
      _ ≤ |ζ x * (u x - u y)| + |u y * (ζ x - ζ y)| := abs_add_le _ _
      _ = ζ x * |u x - u y| + u y * |ζ x - ζ y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hζ0 x), abs_of_nonneg (hu01 y).1]
      _ ≤ M * (L * dist x y) + 1 * (K * dist x y) := by
          gcongr
          · exact hM x
          · exact (hu01 y).2
      _ = ((M * L + K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  have hcs : HasCompactSupport (fun y ↦ ζ y * u y) := hζc.mul_right
  have hsub : tsupport (fun y ↦ ζ y * u y) ⊆ tsupport ζ := tsupport_mul_subset_left
  have hpt : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      ‖fderiv ℝ (fun y ↦ ζ y * u y) y‖ ≤ ζ y * ‖fderiv ℝ u y‖ + u y * ‖fderiv ℝ ζ y‖ := by
    filter_upwards [hζ.ae_differentiableAt (μ := volume), hu.ae_differentiableAt (μ := volume)]
      with y hy1 hy2
    rw [fderiv_fun_mul hy1 hy2]
    calc ‖ζ y • fderiv ℝ u y + u y • fderiv ℝ ζ y‖
        ≤ ‖ζ y • fderiv ℝ u y‖ + ‖u y • fderiv ℝ ζ y‖ := norm_add_le _ _
      _ = ζ y * ‖fderiv ℝ u y‖ + u y * ‖fderiv ℝ ζ y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hζ0 y), Real.norm_of_nonneg (hu01 y).1]
  have hT : volume (tsupport ζ) ≠ ∞ := hζc.isCompact.measure_lt_top.ne
  have hi1 : Integrable (fun y ↦ ‖fderiv ℝ (fun y ↦ ζ y * u y) y‖) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ζ) ?_ fun y hy ↦ ?_
    · refine Measure.integrableOn_of_bounded (M := ((M * L + K : ℝ≥0) : ℝ)) hT
        (measurable_fderiv ℝ _).norm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [norm_norm]
      exact norm_fderiv_le_of_lipschitz ℝ hlip
    · rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hy (hsub h), norm_zero]
  have hi2 : Integrable (fun y ↦ ζ y * ‖fderiv ℝ u y‖) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ζ) ?_ fun y hy ↦ ?_
    · refine Measure.integrableOn_of_bounded (M := (M : ℝ) * L) hT
        (hζ.continuous.measurable.mul (measurable_fderiv ℝ u).norm).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hζ0 y) (norm_nonneg _))]
      exact mul_le_mul (hM y) (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _) M.2
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hi3 : Integrable (fun y ↦ u y * ‖fderiv ℝ ζ y‖) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ζ) ?_ fun y hy ↦ ?_
    · refine Measure.integrableOn_of_bounded (M := 1 * (K : ℝ)) hT
        (hu.continuous.measurable.mul (measurable_fderiv ℝ ζ).norm).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hu01 y).1 (norm_nonneg _))]
      exact mul_le_mul (hu01 y).2 (norm_fderiv_le_of_lipschitz ℝ hζ) (norm_nonneg _) zero_le_one
    · rw [fderiv_of_notMem_tsupport ℝ hy, norm_zero, mul_zero]
  refine ⟨⟨M * L + K, hlip⟩, hcs, ?_⟩
  calc ∫ y, ‖fderiv ℝ (fun y ↦ ζ y * u y) y‖
      ≤ ∫ y, (ζ y * ‖fderiv ℝ u y‖ + u y * ‖fderiv ℝ ζ y‖) := integral_mono_ae hi1 (hi2.add hi3) hpt
    _ = (∫ y, ζ y * ‖fderiv ℝ u y‖) + ∫ y, u y * ‖fderiv ℝ ζ y‖ := integral_add hi2 hi3
private theorem fderiv_setIntegral_apply : ∀ (N : ℕ) (G : Set (EuclideanSpace ℝ (Fin N))) (ρ : EuclideanSpace ℝ (Fin N) → ℝ), NullMeasurableSet G volume → ContDiff ℝ 1 ρ → HasCompactSupport ρ → ∀ x w : EuclideanSpace ℝ (Fin N), fderiv ℝ (fun x ↦ ∫ z in G, ρ (x - z)) x w = ∫ z in G, fderiv ℝ ρ (x - z) w := by
  intro N G ρ _hG hρ hρc x₀ w
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hρ'c : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hρ'cs : HasCompactSupport (fderiv ℝ ρ) := hρc.fderiv ℝ
  obtain ⟨C, hC⟩ := hρ'c.bounded_above_of_compact_support hρ'cs
  obtain ⟨R, hR⟩ : ∃ R, tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
    hρc.isCompact.isBounded.subset_closedBall 0
  have hrefl : ∀ {E : Type} [NormedAddCommGroup E] (f : EuclideanSpace ℝ (Fin N) → E) (a : EuclideanSpace ℝ (Fin N)), Continuous f →
      HasCompactSupport f → Continuous (fun z ↦ f (a - z)) ∧ IntegrableOn (fun z ↦ f (a - z)) G :=
    fun f a hf hfc ↦ ⟨hf.comp (continuous_const.sub continuous_id),
      ((hf.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hfc.comp_homeomorph (Homeomorph.subLeft a))).integrableOn⟩
  have hderiv : ∀ z x, HasFDerivAt (fun x ↦ ρ (x - z)) (fderiv ℝ ρ (x - z)) x := fun z x ↦
    ((hρd (x - z)).hasFDerivAt.comp x (hasFDerivAt_sub_const z)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hbound : ∀ z, ∀ x ∈ Metric.ball x₀ 1,
      ‖fderiv ℝ ρ (x - z)‖ ≤ (Metric.closedBall x₀ (R + 1)).indicator (fun _ ↦ C) z := by
    intro z x hx
    by_cases hz : z ∈ Metric.closedBall x₀ (R + 1)
    · simpa [hz] using hC (x - z)
    · have hxz : x - z ∉ tsupport ρ := by
        intro h
        apply hz
        have h2 := hR h
        rw [Metric.mem_closedBall, dist_zero_right] at h2
        rw [Metric.mem_ball] at hx
        rw [Metric.mem_closedBall]
        calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
          _ = ‖x - z‖ + dist x x₀ := by rw [dist_eq_norm, norm_sub_rev]
          _ ≤ R + 1 := by linarith
      simp [hz, fderiv_of_notMem_tsupport ℝ hxz]
  have hkey : HasFDerivAt (fun x ↦ ∫ z in G, ρ (x - z)) (∫ z in G, fderiv ℝ ρ (x₀ - z)) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x ↦ (hrefl ρ x hρ.continuous hρc).1.aestronglyMeasurable)
      (hrefl ρ x₀ hρ.continuous hρc).2 (hrefl (fderiv ℝ ρ) x₀ hρ'c hρ'cs).1.aestronglyMeasurable
      (Eventually.of_forall hbound)
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall x₀ (R + 1)).measure_lt_top.ne))
      (Eventually.of_forall fun z x _ ↦ hderiv z x)
  rw [hkey.fderiv, ContinuousLinearMap.integral_apply (hrefl (fderiv ℝ ρ) x₀ hρ'c hρ'cs).2]
private theorem setIntegral_fderiv_kernel_eq : ∀ (N : ℕ) (U G : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → IsGaussGreenPair U G μ ν → ∀ (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) (y w : EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 ρ → HasCompactSupport ρ → tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r → Metric.closedBall y r ⊆ U → ∫ z in G, fderiv ℝ ρ (y - z) w = ∫ z, ρ (y - z) * inner ℝ w (ν z) ∂μ := by
  intro N U G μ ν hU hGG ρ r y w hρ hρc hρr hyU
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hball : ∀ z, y - z ∈ tsupport ρ → z ∈ Metric.closedBall y r := by
    intro z hz
    have h := hρr hz
    rw [Metric.mem_closedBall, dist_zero_right] at h
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact h
  have hφsupp : tsupport (fun z ↦ ρ (y - z)) ⊆ Metric.closedBall y r :=
    closure_minimal (fun z hz ↦ hball z (subset_tsupport _ hz)) Metric.isClosed_closedBall
  have hφd : ∀ z, HasFDerivAt (fun z ↦ ρ (y - z)) (-(fderiv ℝ ρ (y - z))) z := by
    intro z
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ y - z) (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) z :=
      (hasFDerivAt_id z).const_sub y
    exact ((hρd (y - z)).hasFDerivAt.comp z h1).congr_fderiv (by ext v; simp)
  have hhC : ContDiff ℝ 1 (fun z ↦ ρ (y - z) • w) :=
    (hρ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hhsupp : tsupport (fun z ↦ ρ (y - z) • w) ⊆ Metric.closedBall y r :=
    (tsupport_smul_subset_left (fun z ↦ ρ (y - z)) (fun _ ↦ w)).trans hφsupp
  have hhc : HasCompactSupport (fun z ↦ ρ (y - z) • w) :=
    (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport _) hhsupp
  have hGGh := hGG.2.2.2.2 (fun z ↦ ρ (y - z) • w) hhC hhc (hhsupp.trans hyU)
  have hdiv : ∀ z, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (fun z ↦ ρ (y - z) • w) z =
      -(fderiv ℝ ρ (y - z) w) := by
    intro z
    have hfd : fderiv ℝ (fun z ↦ ρ (y - z) • w) z = (-(fderiv ℝ ρ (y - z))).smulRight w :=
      ((hφd z).smul_const w).fderiv
    unfold DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence
    rw [hfd, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
    simp
  have hL : ∫ z in G ∩ U, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence
      (fun z ↦ ρ (y - z) • w) z = -∫ z in G ∩ U, fderiv ℝ ρ (y - z) w := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall hdiv)
  have hR : ∫ z, inner ℝ ((fun z ↦ ρ (y - z) • w) z) (ν z) ∂μ =
      ∫ z, ρ (y - z) * inner ℝ w (ν z) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z ↦ real_inner_smul_left w (ν z) (ρ (y - z)))
  rw [hL, hR] at hGGh
  have hvan : ∀ z, z ∉ U → fderiv ℝ ρ (y - z) w = 0 := by
    intro z hz
    have hz' : y - z ∉ tsupport ρ := fun h ↦ hz (hyU (hball z h))
    rw [fderiv_of_notMem_tsupport ℝ hz']
    simp
  have hrestr : ∫ z in G, fderiv ℝ ρ (y - z) w = ∫ z in G ∩ U, fderiv ℝ ρ (y - z) w := by
    rw [← setIntegral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ U
    · simp [hz]
    · simp [hz, hvan z hz]
  rw [hrestr]
  exact neg_inj.mp hGGh
private theorem norm_fderiv_setIntegral_le : ∀ (N : ℕ) (U G : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν → ∀ (ρ : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) (y : EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 ρ → HasCompactSupport ρ → (∀ x, 0 ≤ ρ x) → tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r → Metric.closedBall y r ⊆ U → ‖fderiv ℝ (fun x ↦ ∫ z in G, ρ (x - z)) y‖ ≤ ∫ z, ρ (y - z) ∂μ := by
  intro N U G μ ν hU hG hGG ρ r y hρ hρc hρ0 hρr hyU
  have hfin : μ (Metric.closedBall y r) < ∞ := hGG.2.1 _ (isCompact_closedBall y r) hyU
  have hφc : Continuous (fun z ↦ ρ (y - z)) :=
    hρ.continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨M, hM⟩ := hρ.continuous.bounded_above_of_compact_support hρc
  have hsupp : Function.support (fun z ↦ ρ (y - z)) ⊆ Metric.closedBall y r := by
    intro z hz
    have h2 := hρr (subset_tsupport _ hz)
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact h2
  have hint : Integrable (fun z ↦ ρ (y - z)) μ := by
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    exact Measure.integrableOn_of_bounded hfin.ne hφc.aestronglyMeasurable (M := M)
      (Eventually.of_forall fun z ↦ hM _)
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z ↦ hρ0 _) fun w ↦ ?_
  rw [fderiv_setIntegral_apply N G ρ hG hρ hρc y w,
    setIntegral_fderiv_kernel_eq N U G μ ν hU hGG ρ r y w hρ hρc hρr hyU,
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint.mul_const _) ?_
  filter_upwards [hGG.2.2.2.1] with z hz
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ0 _)]
  refine mul_le_mul_of_nonneg_left ?_ (hρ0 _)
  calc ‖inner ℝ w (ν z)‖ ≤ ‖w‖ * ‖ν z‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    _ = ‖w‖ := by rw [hz, mul_one]
private theorem integral_mul_swap : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ζ ρ : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ), Continuous ζ → HasCompactSupport ζ → Continuous ρ → HasCompactSupport ρ → tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r → μ (Metric.cthickening r (tsupport ζ)) < ∞ → Integrable (fun y ↦ ζ y * (∫ z, ρ (y - z) ∂μ)) ∧ ∫ y, ζ y * (∫ z, ρ (y - z) ∂μ) = ∫ z, (∫ y, ζ y * ρ (y - z)) ∂μ := by
  intro N μ ζ ρ r hζ hζc hρ hρc hρr hfin
  set K' := Metric.cthickening r (tsupport ζ)
  have hvan : ∀ y z, z ∉ K' → ζ y * ρ (y - z) = 0 := by
    intro y z hz
    by_contra hne
    have hy : y ∈ tsupport ζ := subset_tsupport _ (left_ne_zero_of_mul hne)
    have hyz := hρr (subset_tsupport _ (right_ne_zero_of_mul hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hyz
    exact hz (Metric.mem_cthickening_of_dist_le z y r _ hy
      (by rw [dist_eq_norm, norm_sub_rev]; exact hyz))
  have : IsFiniteMeasure (μ.restrict K') := isFiniteMeasure_restrict.2 hfin.ne
  have hFc : Continuous (Function.uncurry fun y z : EuclideanSpace ℝ (Fin N) ↦ ζ y * ρ (y - z)) :=
    (hζ.comp continuous_fst).mul (hρ.comp (continuous_fst.sub continuous_snd))
  obtain ⟨Mζ, hMζ⟩ := hζ.bounded_above_of_compact_support hζc
  obtain ⟨Mρ, hMρ⟩ := hρ.bounded_above_of_compact_support hρc
  have hFint : Integrable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin N) ↦ ζ y * ρ (y - z))
      ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod (μ.restrict K')) := by
    have hsupp : Function.support (Function.uncurry fun y z : EuclideanSpace ℝ (Fin N) ↦ ζ y * ρ (y - z)) ⊆
        tsupport ζ ×ˢ univ := fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp), trivial⟩
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    refine Measure.integrableOn_of_bounded ?_ hFc.aestronglyMeasurable (M := Mζ * Mρ)
      (Eventually.of_forall fun p ↦ ?_)
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hζc.isCompact.measure_lt_top.ne (measure_ne_top _ _)
    · simp only [Function.uncurry, norm_mul]
      exact mul_le_mul (hMζ _) (hMρ _) (norm_nonneg _) ((norm_nonneg _).trans (hMζ p.1))
  have hin : ∀ y, ∫ z in K', ζ y * ρ (y - z) ∂μ = ζ y * ∫ z, ρ (y - z) ∂μ := by
    intro y
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hvan y z hz,
      integral_const_mul]
  have hout : ∫ z in K', (∫ y, ζ y * ρ (y - z)) ∂μ = ∫ z, (∫ y, ζ y * ρ (y - z)) ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    simp [hvan _ z hz]
  refine ⟨hFint.integral_prod_left.congr (Eventually.of_forall fun y ↦ hin y), ?_⟩
  rw [← hout, ← integral_integral_swap hFint]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ (hin y).symm)
private theorem mollified_fderiv_integral_le : ∀ (N : ℕ) (U G : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν → ∀ (ζ ρ : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ), Continuous ζ → HasCompactSupport ζ → (∀ y, 0 ≤ ζ y) → ContDiff ℝ 1 ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → tsupport ρ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r → Metric.cthickening r (tsupport ζ) ⊆ U → ∫ y, ζ y * ‖fderiv ℝ (fun x ↦ ∫ z in G, ρ (x - z)) y‖ ≤ ∫ z, (∫ y, ζ y * ρ (y - z)) ∂μ := by
  intro N U G μ ν hU hG hGG ζ ρ r hζ hζc hζ0 hρ hρc hρ0 hρr hK
  have hK'fin : μ (Metric.cthickening r (tsupport ζ)) < ∞ :=
    hGG.2.1 _ hζc.isCompact.cthickening hK
  obtain ⟨hint, hswap⟩ :=
    integral_mul_swap N μ ζ ρ r hζ hζc hρ.continuous hρc hρr hK'fin
  rw [← hswap]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun y ↦ mul_nonneg (hζ0 y) (norm_nonneg _)) hint
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ tsupport ζ
  · exact mul_le_mul_of_nonneg_left
      (norm_fderiv_setIntegral_le N U G μ ν hU hG hGG ρ r y hρ hρc hρ0 hρr
        ((Metric.closedBall_subset_cthickening hy r).trans hK)) (hζ0 y)
  · simp [image_eq_zero_of_notMem_tsupport hy]
private theorem tendsto_mollified_integral : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (ρ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (r : ℕ → ℝ) (δ : ℝ), Continuous ζ → HasCompactSupport ζ → μ (Metric.cthickening δ (tsupport ζ)) < ∞ → (∀ j, Continuous (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) → (∀ j, tsupport (ρ j) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (r j)) → (∀ j, r j ≤ δ) → Tendsto r atTop (𝓝 0) → Tendsto (fun j ↦ ∫ z, (∫ y, ζ y * ρ j (y - z)) ∂μ) atTop (𝓝 (∫ z, ζ z ∂μ)) := by
  intro N μ ζ ρ r δ hζc hζs hμK hρc hρnn hρint hρsupp hrδ hr
  set K' := Metric.cthickening δ (tsupport ζ)
  obtain ⟨C, hC⟩ := hζc.bounded_above_of_compact_support hζs
  have hρi : ∀ j, Integrable (ρ j) := fun j ↦
    Integrable.of_integral_ne_zero (by rw [hρint j]; exact one_ne_zero)
  have hmass : ∀ j z, ∫ y, ρ j (y - z) = 1 := fun j z ↦ by
    rw [integral_sub_right_eq_self (ρ j) z, hρint j]
  have hsupp : ∀ j y z, ρ j (y - z) ≠ 0 → dist y z ≤ r j := fun j y z h ↦ by
    have := hρsupp j (subset_tsupport _ h)
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at this
  have hint : ∀ j z, Integrable (fun y ↦ ζ y * ρ j (y - z)) := fun j z ↦
    ((hρi j).comp_sub_right z).bdd_mul hζc.aestronglyMeasurable (Eventually.of_forall hC)
  have hbound : ∀ j z, ‖∫ y, ζ y * ρ j (y - z)‖ ≤ K'.indicator (fun _ ↦ C) z := by
    intro j z
    by_cases hz : z ∈ K'
    · rw [indicator_of_mem hz]
      calc ‖∫ y, ζ y * ρ j (y - z)‖ ≤ ∫ y, C * ρ j (y - z) := by
            refine norm_integral_le_of_norm_le (((hρi j).comp_sub_right z).const_mul C)
              (Eventually.of_forall fun y ↦ ?_)
            rw [norm_mul, Real.norm_of_nonneg (hρnn j _)]
            exact mul_le_mul_of_nonneg_right (hC y) (hρnn j _)
        _ = C := by rw [integral_const_mul, hmass, mul_one]
    · rw [indicator_of_notMem hz]
      have h0 : ∀ y, ζ y * ρ j (y - z) = 0 := by
        intro y
        by_contra h
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
        exact hz (Metric.mem_cthickening_of_dist_le z y δ _ (subset_tsupport _ h1)
          ((dist_comm z y).le.trans ((hsupp j y z h2).trans (hrδ j))))
      simp [h0]
  have hmeas : ∀ j, AEStronglyMeasurable (fun z ↦ ∫ y, ζ y * ρ j (y - z)) μ := fun j ↦ by
    have h : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ζ p.2 * ρ j (p.2 - p.1)) :=
      ((hζc.comp continuous_snd).mul
        ((hρc j).comp (continuous_snd.sub continuous_fst))).stronglyMeasurable
    exact h.integral_prod_right'.aestronglyMeasurable
  have hlim : ∀ z, Tendsto (fun j ↦ ∫ y, ζ y * ρ j (y - z)) atTop (𝓝 (ζ z)) := by
    intro z
    have huc := hζs.uniformContinuous_of_continuous hζc
    rw [Metric.uniformContinuous_iff] at huc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨j₀, hj₀⟩ := (Metric.tendsto_atTop.1 hr) η hη
    refine ⟨j₀, fun j hj ↦ ?_⟩
    have hrj : r j < η := by
      have := hj₀ j hj
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hdiff : (∫ y, ζ y * ρ j (y - z)) - ζ z = ∫ y, (ζ y - ζ z) * ρ j (y - z) := by
      simp_rw [sub_mul]
      rw [integral_sub (hint j z) (((hρi j).comp_sub_right z).const_mul _), integral_const_mul,
        hmass, mul_one]
    rw [Real.dist_eq, hdiff]
    calc |∫ y, (ζ y - ζ z) * ρ j (y - z)| ≤ ∫ y, ε / 2 * ρ j (y - z) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (((hρi j).comp_sub_right z).const_mul _)
            (Eventually.of_forall fun y ↦ ?_)
          rw [norm_mul, Real.norm_of_nonneg (hρnn j _)]
          by_cases hy : ρ j (y - z) = 0
          · rw [hy]; simp
          · refine mul_le_mul_of_nonneg_right ?_ (hρnn j _)
            rw [← dist_eq_norm]
            exact (hηε ((hsupp j y z hy).trans_lt hrj)).le
      _ = ε / 2 := by rw [integral_const_mul, hmass, mul_one]
      _ < ε := half_lt_self hε
  have hK'meas : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  refine tendsto_integral_of_dominated_convergence (K'.indicator fun _ ↦ C) hmeas ?_
    (fun j ↦ Eventually.of_forall (hbound j)) (Eventually.of_forall hlim)
  exact (integrable_indicator_iff hK'meas).2 (integrableOn_const hμK.ne)
private theorem eLpNorm_le_const_mul_integral_fderiv : ∀ (n : ℕ), 0 < n → ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → eLpNorm v ((n + 1 : ℝ≥0∞) / n) volume ≤ ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ v y‖) := by
  intro n hn
  have hpc : NNReal.HolderConjugate ((n + 1 : ℕ) : ℝ≥0) ((n + 1 : ℝ≥0) / n) := by
    refine ⟨?_, ?_, ?_⟩
    · apply NNReal.coe_injective
      push_cast
      field_simp
      ring
    · positivity
    · positivity
  have hpc' : NNReal.HolderConjugate (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      ((n + 1 : ℝ≥0) / n) := by
    simpa using hpc
  have hp_eq : ((n + 1 : ℝ≥0∞) / n) = ((((n + 1 : ℝ≥0) / n) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div]
    · norm_num
    · exact_mod_cast hn.ne'
  refine ⟨(eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    ((n + 1 : ℝ≥0) / n) : ℝ) + 1, by positivity, ?_⟩
  have key : ∀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm v ((n + 1 : ℝ≥0∞) / n) volume ≤
        ENNReal.ofReal ((eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
          ((n + 1 : ℝ≥0) / n) : ℝ) * ∫ y, ‖fderiv ℝ v y‖) := by
    intro v hv hvs
    have h := eLpNorm_le_eLpNorm_fderiv_one
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) hv hvs hpc'
    have hDv : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
    have hcont : Continuous (fun y => ‖fderiv ℝ v y‖) := hDv.norm
    have hsupp : HasCompactSupport (fun y => ‖fderiv ℝ v y‖) := (hvs.fderiv ℝ).norm
    have hInt : Integrable (fun y => ‖fderiv ℝ v y‖) volume :=
      hcont.integrable_of_hasCompactSupport hsupp
    have hnorm : eLpNorm (fderiv ℝ v) 1 volume = ENNReal.ofReal (∫ y, ‖fderiv ℝ v y‖) := by
      rw [eLpNorm_one_eq_lintegral_enorm hDv.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun y => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [hp_eq]
    calc eLpNorm v ((((n + 1 : ℝ≥0) / n) : ℝ≥0) : ℝ≥0∞) volume
        ≤ (eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
            ((n + 1 : ℝ≥0) / n) : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 1 volume := h
      _ = (eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
            ((n + 1 : ℝ≥0) / n) : ℝ≥0∞) * ENNReal.ofReal (∫ y, ‖fderiv ℝ v y‖) := by rw [hnorm]
      _ = ENNReal.ofReal ((eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
            ((n + 1 : ℝ≥0) / n) : ℝ) * ∫ y, ‖fderiv ℝ v y‖) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  intro v hv hvs
  refine (key v hv hvs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hI : (0 : ℝ) ≤ ∫ y, ‖fderiv ℝ v y‖ := integral_nonneg fun y => norm_nonneg _
  nlinarith
private theorem eLpNorm_le_half_mul_integral_fderiv_one : ∀ v : EuclideanSpace ℝ (Fin 1) → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → eLpNorm v ∞ volume ≤ ENNReal.ofReal (1 / 2 * ∫ y, ‖fderiv ℝ v y‖) := by
  intro v hv hvs
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₀
  have hne₀ : ‖e₀‖ = 1 := by simp [he₀]
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  have hι : ∀ t, ι t = t • e₀ := fun t ↦ by simp [ι]
  have hιnorm : ∀ t, ‖ι t‖ = ‖t‖ := fun t ↦ by rw [hι, norm_smul, hne₀, mul_one]
  have hιce : Topology.IsClosedEmbedding ι :=
    (AddMonoidHomClass.isometry_of_norm ι hιnorm).isClosedEmbedding
  have hιsurj : ∀ y : EuclideanSpace ℝ (Fin 1), ι (y 0) = y := by
    intro y
    ext i
    fin_cases i
    simp [hι, he₀]
  let E : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hE : MeasurePreserving E volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hEι : ∀ t, E t = ι t := by
    intro t
    ext i
    fin_cases i
    simp [E, hι, he₀]
  have hchange : ∫ t, ‖fderiv ℝ v (ι t)‖ = ∫ y, ‖fderiv ℝ v y‖ := by
    rw [← hE.integral_comp' (fun y ↦ ‖fderiv ℝ v y‖)]
    simp only [hEι]
  set f : ℝ → ℝ := v ∘ ι with hf_def
  have hf : ContDiff ℝ 1 f := hv.comp ι.contDiff
  have hfs : HasCompactSupport f := hvs.comp_isClosedEmbedding hιce
  have hderiv : ∀ t, HasDerivAt f (fderiv ℝ v (ι t) e₀) t := by
    intro t
    have h1 : HasDerivAt (ι : ℝ → EuclideanSpace ℝ (Fin 1)) e₀ t := by
      have hfun : (ι : ℝ → EuclideanSpace ℝ (Fin 1)) = fun s ↦ s • e₀ := funext hι
      rw [hfun]
      simpa using (hasDerivAt_id t).smul_const e₀
    exact HasFDerivAt.comp_hasDerivAt (x := t)
      (hv.differentiable one_ne_zero (ι t)).hasFDerivAt h1
  have hderiv_eq : ∀ t, deriv f t = fderiv ℝ v (ι t) e₀ := fun t ↦ (hderiv t).deriv
  have hdbound : ∀ t, ‖deriv f t‖ ≤ ‖fderiv ℝ v (ι t)‖ := by
    intro t
    rw [hderiv_eq]
    calc ‖fderiv ℝ v (ι t) e₀‖ ≤ ‖fderiv ℝ v (ι t)‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ v (ι t)‖ := by rw [hne₀, mul_one]
  have hdcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdint : Integrable (deriv f) := hdcont.integrable_of_hasCompactSupport hfs.deriv
  have hgint : Integrable (fun t ↦ ‖fderiv ℝ v (ι t)‖) := by
    have hc : Continuous (fun t ↦ ‖fderiv ℝ v (ι t)‖) :=
      ((hv.continuous_fderiv one_ne_zero).comp ι.continuous).norm
    exact hc.integrable_of_hasCompactSupport
      (((hvs.fderiv ℝ).norm).comp_isClosedEmbedding hιce)
  have hmono : ∫ s, ‖deriv f s‖ ≤ ∫ s, ‖fderiv ℝ v (ι s)‖ :=
    integral_mono hdint.norm hgint hdbound
  have hftc_left : ∀ t, ∫ s in Iic t, deriv f s = f t := fun t ↦
    hfs.integral_Iic_deriv_eq hf t
  have hlim_top : Tendsto f atTop (𝓝 0) := by
    have h := hfs
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h
    exact (h.filter_mono _root_.atTop_le_cocompact).tendsto
  have hftc_right : ∀ t, ∫ s in Ioi t, deriv f s = 0 - f t := fun t ↦
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun s _ ↦ (hf.differentiable one_ne_zero s).hasDerivAt) hdint.integrableOn hlim_top
  have hpt : ∀ t, ‖f t‖ ≤ 1 / 2 * ∫ y, ‖fderiv ℝ v y‖ := by
    intro t
    have h1 : ‖f t‖ ≤ ∫ s in Iic t, ‖deriv f s‖ := by
      rw [← hftc_left t]
      exact norm_integral_le_integral_norm _
    have h2 : ‖f t‖ ≤ ∫ s in Ioi t, ‖deriv f s‖ := by
      have : f t = -∫ s in Ioi t, deriv f s := by rw [hftc_right t]; ring
      rw [this, norm_neg]
      exact norm_integral_le_integral_norm _
    have h3 : (∫ s in Iic t, ‖deriv f s‖) + ∫ s in Ioi t, ‖deriv f s‖ = ∫ s, ‖deriv f s‖ :=
      intervalIntegral.integral_Iic_add_Ioi hdint.norm.integrableOn hdint.norm.integrableOn
    calc ‖f t‖ = 1 / 2 * (‖f t‖ + ‖f t‖) := by ring
      _ ≤ 1 / 2 * ((∫ s in Iic t, ‖deriv f s‖) + ∫ s in Ioi t, ‖deriv f s‖) := by gcongr
      _ = 1 / 2 * ∫ s, ‖deriv f s‖ := by rw [h3]
      _ ≤ 1 / 2 * ∫ s, ‖fderiv ℝ v (ι s)‖ := by gcongr
      _ = 1 / 2 * ∫ y, ‖fderiv ℝ v y‖ := by rw [hchange]
  have hall : ∀ y, ‖v y‖ ≤ 1 / 2 * ∫ y, ‖fderiv ℝ v y‖ := by
    intro y
    have := hpt (y 0)
    rwa [hf_def, Function.comp_apply, hιsurj] at this
  rw [eLpNorm_exponent_top hv.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hall)
private theorem eLpNorm_le_of_approx : ∀ (N : ℕ) (p : ℝ≥0∞) (c : ℝ) (K : ℝ≥0) (S : Set (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N) → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ), IsCompact S → (∀ j, ContDiff ℝ 1 (v j)) → (∀ j, tsupport (v j) ⊆ S) → (∀ j y, ‖fderiv ℝ (v j) y‖ ≤ K) → (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ v j y) atTop (𝓝 (u y))) → (∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ fderiv ℝ (v j) y) atTop (𝓝 (fderiv ℝ u y))) → (∀ j, eLpNorm (v j) p volume ≤ ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ (v j) y‖)) → eLpNorm u p volume ≤ ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ u y‖) := by
  intro N p c K S u v hS hv hsupp hbd hlim hdlim hineq
  have hvm : ∀ j, AEStronglyMeasurable (v j) volume :=
    fun j ↦ (hv j).continuous.aestronglyMeasurable
  have hum : AEStronglyMeasurable u volume := aestronglyMeasurable_of_tendsto_ae atTop hvm hlim
  have hconv : Tendsto (fun j ↦ ∫ y, ‖fderiv ℝ (v j) y‖) atTop (𝓝 (∫ y, ‖fderiv ℝ u y‖)) := by
    refine tendsto_integral_of_dominated_convergence (S.indicator fun _ ↦ (K : ℝ))
      (F := fun j y ↦ ‖fderiv ℝ (v j) y‖) (f := fun y ↦ ‖fderiv ℝ u y‖)
      (fun j ↦ ((hv j).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable)
      ((integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet)
      (fun j ↦ ae_of_all _ fun y ↦ ?_) (hdlim.mono fun y hy ↦ hy.norm)
    change ‖‖fderiv ℝ (v j) y‖‖ ≤ S.indicator (fun _ ↦ (K : ℝ)) y
    by_cases hy : y ∈ S
    · rw [norm_norm, indicator_of_mem hy]
      exact hbd j y
    · rw [indicator_of_notMem hy, fderiv_of_notMem_tsupport ℝ fun h ↦ hy (hsupp j h), norm_zero,
        norm_zero]
  calc eLpNorm u p volume ≤ atTop.liminf fun j ↦ eLpNorm (v j) p volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm hvm u hum hlim
    _ ≤ atTop.liminf fun j ↦ ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ (v j) y‖) :=
        liminf_le_liminf (.of_forall hineq)
    _ = ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ u y‖) :=
        (ENNReal.tendsto_ofReal (hconv.const_mul c)).liminf_eq
private theorem exists_contDiff_approx_of_lipschitz : ∀ (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ) (K : ℝ≥0), LipschitzWith K u → HasCompactSupport u → ∃ v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ j, ContDiff ℝ 1 (v j)) ∧ (∀ j, HasCompactSupport (v j)) ∧ (∀ j, tsupport (v j) ⊆ Metric.cthickening (1 / ((j : ℝ) + 1)) (tsupport u)) ∧ (∀ j y, ‖fderiv ℝ (v j) y‖ ≤ K) ∧ TendstoUniformly v u atTop ∧ ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))), Tendsto (fun j ↦ fderiv ℝ (v j) y) atTop (𝓝 (fderiv ℝ u y)) := by
  intro N u K hu hcu
  set σ : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2) with hσ
  have hσpos : ∀ j, 0 < σ j := fun j ↦ by simp only [hσ]; positivity
  have hσle : ∀ j, σ j ≤ 1 / ((j : ℝ) + 1) := fun j ↦ by
    simp only [hσ]
    gcongr
    linarith
  have hσlim : Tendsto σ atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hσpos j).le) hσle tendsto_one_div_add_atTop_nhds_zero_nat
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun j ↦
    { rIn := σ j / 2, rOut := σ j, rIn_pos := half_pos (hσpos j),
      rIn_lt_rOut := half_lt_self (hσpos j) }
  have hb_int : ∀ j, Integrable (b j) volume := fun j ↦
    (b j).continuous.integrable_of_hasCompactSupport (b j).hasCompactSupport
  have hvol_pos : ∀ (x : EuclideanSpace ℝ (Fin N)) (r : ℝ), 0 < r → 0 < volume.real (Metric.closedBall x r) :=
    fun x r hr ↦ ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hr).ne'
      measure_closedBall_lt_top.ne
  have hc_ge : ∀ j, volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (σ j / 2)) ≤ ∫ x, b j x := by
    intro j
    calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (σ j / 2))
        = ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (σ j / 2), (1 : ℝ) := by simp
      _ = ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (σ j / 2), b j x :=
          setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
            (fun x hx ↦ ((b j).one_of_mem_closedBall hx).symm)
      _ ≤ ∫ x, b j x :=
          setIntegral_le_integral (hb_int j) (Eventually.of_forall fun x ↦ (b j).nonneg)
  have hc_pos : ∀ j, 0 < ∫ x, b j x := fun j ↦
    (hvol_pos 0 _ (half_pos (hσpos j))).trans_le (hc_ge j)
  set φ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦ (∫ y, b j y)⁻¹ * b j x with hφ
  have hφ_nonneg : ∀ j x, 0 ≤ φ j x := fun j x ↦
    mul_nonneg (inv_nonneg.2 (hc_pos j).le) (b j).nonneg
  have hφ_cd : ∀ j, ContDiff ℝ 1 (φ j) := fun j ↦ contDiff_const.mul (b j).contDiff
  have hφ_cs : ∀ j, HasCompactSupport (φ j) := fun j ↦ (b j).hasCompactSupport.mul_left
  have hφ_int : ∀ j, Integrable (φ j) volume := fun j ↦ (hb_int j).const_mul _
  have hφ_one : ∀ j, ∫ x, φ j x = 1 := fun j ↦ by
    simp only [hφ]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (hc_pos j).ne'
  have hφ_supp : ∀ j, Function.support (φ j) ⊆ Metric.ball 0 (σ j) := fun j x hx ↦ by
    have hbx : b j x ≠ 0 := fun h ↦ hx (by simp only [hφ, h, mul_zero])
    exact (b j).support_eq ▸ hbx
  have hφ_le : ∀ j x (y : EuclideanSpace ℝ (Fin N)),
      φ j x ≤ 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) / volume.real (Metric.closedBall y (σ j)) := by
    intro j x y
    have h1 := Measure.addHaar_real_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin N))) y (hσpos j).le
    have h2 := Measure.addHaar_real_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin N))) 0 (half_pos (hσpos j)).le
    have hV := hvol_pos 0 1 one_pos
    calc φ j x = (∫ y, b j y)⁻¹ * b j x := rfl
      _ ≤ (∫ y, b j y)⁻¹ * 1 := by
          gcongr
          · exact inv_nonneg.2 (hc_pos j).le
          · exact (b j).le_one
      _ ≤ (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (σ j / 2)))⁻¹ := by
          rw [mul_one]
          exact inv_anti₀ (hvol_pos _ _ (half_pos (hσpos j))) (hc_ge j)
      _ = 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) / volume.real (Metric.closedBall y (σ j)) := by
          rw [h1, h2, div_pow]
          have := hσpos j
          field_simp
  set v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j ↦
    MeasureTheory.convolution (φ j) u (ContinuousLinearMap.lsmul ℝ ℝ) volume with hv
  have hv_eq : ∀ j y, v j y = ∫ x, φ j (y - x) * u x := fun j y ↦ by
    simp only [hv]
    rw [convolution_eq_swap]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hv_cd : ∀ j, ContDiff ℝ 1 (v j) := fun j ↦
    (hφ_cs j).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := 1) (hφ_cd j)
      hu.continuous.locallyIntegrable
  have hv_cs : ∀ j, HasCompactSupport (v j) := fun j ↦
    (hφ_cs j).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcu
  have hv_tsupp : ∀ j, tsupport (v j) ⊆ Metric.cthickening (1 / ((j : ℝ) + 1)) (tsupport u) := by
    intro j
    have h1 : Function.support (v j) ⊆ Metric.cthickening (σ j) (tsupport u) := by
      intro y hy
      obtain ⟨a, ha, t, ht, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hy
      refine Metric.mem_cthickening_of_dist_le _ t _ _ (subset_tsupport _ ht) ?_
      rw [dist_eq_norm, add_sub_cancel_right]
      have := hφ_supp j ha
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    exact (closure_minimal h1 Metric.isClosed_cthickening).trans
      (Metric.cthickening_mono (hσle j) _)
  have hv_unif : ∀ j y, dist (v j y) (u y) ≤ K * σ j := fun j y ↦
    dist_convolution_le (by positivity) (hφ_supp j) (hφ_nonneg j) (hφ_one j)
      hu.continuous.aestronglyMeasurable
      (fun x hx ↦ (hu.dist_le_mul x y).trans (by gcongr; exact (Metric.mem_ball.1 hx).le))
  have hunif : TendstoUniformly v u atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hKσ : Tendsto (fun j ↦ (K : ℝ) * σ j) atTop (𝓝 0) := by
      simpa using hσlim.const_mul (K : ℝ)
    filter_upwards [hKσ.eventually (gt_mem_nhds hε)] with j hj y
    rw [dist_comm]
    exact (hv_unif j y).trans_lt hj
  have hG_bdd : ∀ x, ‖fderiv ℝ u x‖ ≤ K := fun x ↦ norm_fderiv_le_of_lipschitz ℝ hu
  have hG_memLp : MemLp (fderiv ℝ u) ∞ (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    memLp_top_of_bound (measurable_fderiv ℝ u).aestronglyMeasurable K
      (Eventually.of_forall hG_bdd)
  have hG_loc : LocallyIntegrable (fderiv ℝ u) (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
    hG_memLp.locallyIntegrable le_top
  have hderiv : ∀ j y, fderiv ℝ (v j) y = ∫ x, φ j (y - x) • fderiv ℝ u x := by
    intro j y
    have hg_int : Integrable (fun x ↦ φ j (y - x)) volume := (hφ_int j).comp_sub_left y
    have hint : Integrable (fun x ↦ φ j (y - x) • fderiv ℝ u x) volume :=
      hg_int.smul_of_top_left hG_memLp
    ext h
    rw [ContinuousLinearMap.integral_apply hint]
    have hlim1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (v j (y + t • h) - v j y)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (v j) y h)) :=
      (((hv_cd j).differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt
        h).tendsto_slope_zero_right
    have hlim2 :=
      hu.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (μ := volume) hg_int h
    have hcomp : ∀ s : EuclideanSpace ℝ (Fin N), Integrable (fun x ↦ φ j (y - x) * u (x + s)) volume := by
      intro s
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((hφ_cd j).continuous.comp (continuous_const.sub continuous_id)).mul
          (hu.continuous.comp (continuous_id.add continuous_const))
      · exact ((hφ_cs j).comp_homeomorph (Homeomorph.subLeft y)).mul_right
    have heq : ∀ t : ℝ, t⁻¹ • (v j (y + t • h) - v j y) =
        ∫ x, t⁻¹ • (u (x + t • h) - u x) * φ j (y - x) := by
      intro t
      have hshift : v j (y + t • h) = ∫ x, φ j (y - x) * u (x + t • h) := by
        rw [hv_eq, ← integral_add_right_eq_self _ (t • h)]
        simp only [add_sub_add_right_eq_sub]
      have h0 : v j y = ∫ x, φ j (y - x) * u (x + 0) := by
        rw [hv_eq]
        simp only [add_zero]
      rw [hshift, h0, ← integral_sub (hcomp _) (hcomp _), ← integral_smul]
      congr 1
      ext x
      simp only [add_zero, smul_eq_mul]
      ring
    simp_rw [heq] at hlim1
    rw [tendsto_nhds_unique hlim1 hlim2]
    apply integral_congr_ae
    filter_upwards [hu.ae_differentiableAt (μ := volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hbound : ∀ j y, ‖fderiv ℝ (v j) y‖ ≤ K := by
    intro j y
    rw [hderiv j y]
    calc ‖∫ x, φ j (y - x) • fderiv ℝ u x‖ ≤ ∫ x, (K : ℝ) * φ j (y - x) := by
          refine norm_integral_le_of_norm_le (((hφ_int j).comp_sub_left y).const_mul _) ?_
          filter_upwards with x
          rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg j _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hG_bdd x) (hφ_nonneg j _)
      _ = K := by
          rw [integral_const_mul, integral_sub_left_eq_self (φ j) volume y, hφ_one, mul_one]
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun j ↦ fderiv ℝ (v j) y) atTop (𝓝 (fderiv ℝ u y)) := by
    filter_upwards [(Besicovitch.vitaliFamily
      (volume : Measure (EuclideanSpace ℝ (Fin N)))).ae_tendsto_average_norm_sub hG_loc] with x₀ h₀
    have hσ' : Tendsto σ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hσlim, Eventually.of_forall hσpos⟩
    have hav := (h₀.comp (Besicovitch.tendsto_filterAt volume x₀)).comp hσ'
    simp_rw [hderiv]
    refine tendsto_integral_smul_of_tendsto_average_norm_sub (g := fun j x ↦ φ j (x₀ - x))
      (2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) hav ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun j ↦ hG_loc.integrableOn_isCompact (isCompact_closedBall _ _)
    · refine tendsto_const_nhds.congr fun j ↦ ?_
      rw [integral_sub_left_eq_self (φ j) volume x₀, hφ_one]
    · filter_upwards with j x hx
      have := hφ_supp j hx
      rw [Metric.mem_ball, dist_zero_right] at this
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      exact this.le
    · filter_upwards with j x
      rw [abs_of_nonneg (hφ_nonneg j _)]
      exact hφ_le j _ x₀
  exact ⟨v, hv_cd, hv_cs, hv_tsupp, hbound, hunif, hae⟩
private theorem eLpNorm_le_const_mul_integral_fderiv_of_lipschitz : ∀ (n : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0), LipschitzWith K u → HasCompactSupport u → eLpNorm u ((n + 1 : ℝ≥0∞) / n) volume ≤ ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ u y‖) := by
  intro n
  obtain ⟨c, hc, hsmooth⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 1 v →
      HasCompactSupport v →
        eLpNorm v ((n + 1 : ℝ≥0∞) / n) volume ≤ ENNReal.ofReal (c * ∫ y, ‖fderiv ℝ v y‖) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1 / 2, one_half_pos, fun v hv hvs ↦ ?_⟩
      convert eLpNorm_le_half_mul_integral_fderiv_one v hv hvs using 2
      simp
    · exact eLpNorm_le_const_mul_integral_fderiv n hn
  refine ⟨c, hc, fun u K hu hcu ↦ ?_⟩
  obtain ⟨v, hv_cd, hv_cs, hv_tsupp, hbound, hunif, hae⟩ :=
    exists_contDiff_approx_of_lipschitz (n + 1) u K hu hcu
  have hsupp : ∀ j, tsupport (v j) ⊆ Metric.cthickening 1 (tsupport u) := fun j ↦
    (hv_tsupp j).trans (Metric.cthickening_mono
      (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by positivity)) _)
  exact eLpNorm_le_of_approx (n + 1) _ c K
    (Metric.cthickening 1 (tsupport u)) u v hcu.isCompact.cthickening hv_cd hsupp hbound
    (ae_of_all _ hunif.tendsto_at) hae fun j ↦ hsmooth (v j) (hv_cd j) (hv_cs j)
private theorem integral_fderiv_eq_neg_integral_inner_of_lipschitz : ∀ (N : ℕ) (U G : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν → ∀ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (K : ℝ≥0), LipschitzWith K ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → ∀ w : EuclideanSpace ℝ (Fin N), ∫ y in G ∩ U, fderiv ℝ ζ y w = -∫ y, ζ y * inner ℝ w (ν y) ∂μ := by
  intro N U G μ ν hU _hG hpair ζ K hζ hζc hζU w
  obtain ⟨-, hμK, hν, hν1, hGG⟩ := hpair
  obtain ⟨δ, hδ, hδU⟩ := hζc.isCompact.exists_cthickening_subset_open hU hζU
  have hK₁ : IsCompact (Metric.cthickening 1 (tsupport ζ)) := hζc.isCompact.cthickening
  have hKδ : IsCompact (Metric.cthickening δ (tsupport ζ)) := hζc.isCompact.cthickening
  obtain ⟨v, hvC1, hvc, hvsupp, hvD, hvunif, hvae⟩ :=
    exists_contDiff_approx_of_lipschitz N ζ K hζ hζc
  have hv₁ : ∀ j : ℕ, tsupport (v j) ⊆ Metric.cthickening 1 (tsupport ζ) := fun j =>
    (hvsupp j).trans (Metric.cthickening_mono
      ((Nat.one_div_le_one_div (Nat.zero_le j)).trans (by norm_num)) _)
  have hvδ : ∀ᶠ j : ℕ in atTop, tsupport (v j) ⊆ Metric.cthickening δ (tsupport ζ) := by
    obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hδ
    filter_upwards [eventually_ge_atTop j₀] with j hj
    exact (hvsupp j).trans (Metric.cthickening_mono ((Nat.one_div_le_one_div hj).trans hj₀.le) _)
  have hGGj : ∀ᶠ j : ℕ in atTop,
      -∫ y, v j y * inner ℝ w (ν y) ∂μ = ∫ y in G ∩ U, fderiv ℝ (v j) y w := by
    filter_upwards [hvδ] with j hj
    have h := hGG (fun y => v j y • w) ((hvC1 j).smul contDiff_const)
      ((hvc j).smul_right (f' := fun _ => w))
      ((tsupport_smul_subset_left _ _).trans (hj.trans hδU))
    have hdiv : ∀ y, DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence (fun y => v j y • w) y =
        fderiv ℝ (v j) y w := by
      intro y
      rw [DifferentialGeometry.Analysis.GeometricMeasure.BoundedVariation.euclideanDivergence,
        fderiv_smul_const ((hvC1 j).differentiable one_ne_zero y)]
      exact LinearMap.trace_smulRight _ _
    simp only [hdiv, real_inner_smul_left] at h
    exact h.symm
  have hL : Tendsto (fun j => ∫ y in G ∩ U, fderiv ℝ (v j) y w) atTop
      (𝓝 (∫ y in G ∩ U, fderiv ℝ ζ y w)) := by
    refine tendsto_integral_of_dominated_convergence
      ((Metric.cthickening 1 (tsupport ζ)).indicator fun _ => (K : ℝ) * ‖w‖) (fun j => ?_) ?_
      (fun j => ae_of_all _ fun y => ?_) ?_
    · exact (((hvC1 j).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable
    · refine (integrable_indicator_iff Metric.isClosed_cthickening.measurableSet).2
        (integrableOn_const ?_)
      exact ((Measure.restrict_apply_le _ _).trans_lt hK₁.measure_lt_top).ne
    · by_cases hy : y ∈ Metric.cthickening 1 (tsupport ζ)
      · rw [indicator_of_mem hy]
        exact ((fderiv ℝ (v j) y).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hvD j y) (norm_nonneg w))
      · rw [indicator_of_notMem hy, fderiv_of_notMem_tsupport ℝ (fun h => hy (hv₁ j h)),
          zero_apply, norm_zero]
    · filter_upwards [ae_restrict_of_ae hvae] with y hy
      exact hy.eval_const w
  obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  have hR : Tendsto (fun j => ∫ y, v j y * inner ℝ w (ν y) ∂μ) atTop
      (𝓝 (∫ y, ζ y * inner ℝ w (ν y) ∂μ)) := by
    have hνw : AEStronglyMeasurable (fun y => inner ℝ w (ν y)) μ :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hν
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.cthickening δ (tsupport ζ)).indicator fun _ => (M + 1) * ‖w‖)
      (Eventually.of_forall fun j => (hvC1 j).continuous.aestronglyMeasurable.mul hνw) ?_ ?_ ?_
    · filter_upwards [hvδ, Metric.tendstoUniformly_iff.1 hvunif 1 one_pos] with j hj hj1
      filter_upwards [hν1] with y hy
      by_cases hyδ : y ∈ Metric.cthickening δ (tsupport ζ)
      · rw [indicator_of_mem hyδ, norm_mul]
        have h1 := hj1 y
        rw [dist_eq_norm] at h1
        have h2 : ‖v j y‖ ≤ M + 1 := by
          linarith [norm_sub_norm_le (v j y) (ζ y), norm_sub_rev (ζ y) (v j y), hM y]
        exact mul_le_mul h2 ((norm_inner_le_norm w (ν y)).trans (by rw [hy, mul_one]))
          (norm_nonneg _) ((norm_nonneg _).trans h2)
      · rw [indicator_of_notMem hyδ, image_eq_zero_of_notMem_tsupport (fun h => hyδ (hj h)),
          zero_mul, norm_zero]
    · exact (integrable_indicator_iff Metric.isClosed_cthickening.measurableSet).2
        (integrableOn_const (hμK _ hKδ hδU).ne)
    · exact ae_of_all _ fun y => (hvunif.tendsto_at y).mul_const _
  exact tendsto_nhds_unique hL (hR.neg.congr' hGGj)
theorem integral_normal_inner_le_hasDerivAt : ∀ (N : ℕ) (U G : Set (EuclideanSpace ℝ (Fin N))) (μ : Measure (EuclideanSpace ℝ (Fin N))) (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν → ∀ (x w : EuclideanSpace ℝ (Fin N)) (ρ d : ℝ), 0 < ρ → Metric.closedBall x ρ ⊆ U → ‖w‖ ≤ 1 → HasDerivAt (fun r : ℝ ↦ (volume (G ∩ Metric.ball x r)).toReal) d ρ → ∫ y in Metric.ball x ρ, inner ℝ (ν y) w ∂μ ≤ d := by
  intro N U G μ ν hU hG hpair x w ρ d hρ hcl hw hV
  obtain ⟨-, hμK, hνm, hν1, -⟩ := id hpair
  set V : ℝ → ℝ := fun r ↦ (volume (G ∩ Metric.ball x r)).toReal
  have hμB : μ (Metric.closedBall x ρ) < ∞ := hμK _ (isCompact_closedBall x ρ) hcl
  have hcut : ∀ s : ℝ, ∃ ζ : EuclideanSpace ℝ (Fin N) → ℝ, 0 < s → s < ρ →
      (∃ K : ℝ≥0, LipschitzWith K ζ) ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ Metric.closedBall x ρ ∧ (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) ∧
      (∀ y ∈ Metric.ball x s, ζ y = 1) ∧ (∀ y ∉ Metric.ball x ρ, ζ y = 0) ∧
      ∀ G' : Set (EuclideanSpace ℝ (Fin N)), NullMeasurableSet G' volume → ∫ y in G', ‖fderiv ℝ ζ y‖ =
        ((volume (G' ∩ Metric.ball x ρ)).toReal - (volume (G' ∩ Metric.ball x s)).toReal) /
          (ρ - s) := by
    intro s
    by_cases hs : 0 < s ∧ s < ρ
    · obtain ⟨ζ, hζ⟩ := exists_radial_cutoff N x s ρ hs.1 hs.2
      exact ⟨ζ, fun _ _ ↦ hζ⟩
    · exact ⟨0, fun h₁ h₂ ↦ (hs ⟨h₁, h₂⟩).elim⟩
  choose ζ hζ using hcut
  have hkey : ∀ s, 0 < s → s < ρ →
      ∫ y, ζ s y * inner ℝ (ν y) w ∂μ ≤ (V ρ - V s) / (ρ - s) := by
    intro s hs hsρ
    obtain ⟨⟨K, hK⟩, hcs, hts, -, -, -, hgrad⟩ := hζ s hs hsρ
    have hGG := integral_fderiv_eq_neg_integral_inner_of_lipschitz N U G μ ν hU hG hpair (ζ s) K hK hcs
      (hts.trans hcl) w
    have hGU : ∀ r ≤ ρ, G ∩ U ∩ Metric.ball x r = G ∩ Metric.ball x r := fun r hr ↦ by
      rw [inter_assoc, inter_eq_right.2 ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr)).trans hcl)]
    have hgradGU := hgrad (G ∩ U) (hG.inter hU.measurableSet.nullMeasurableSet)
    rw [hGU ρ le_rfl, hGU s hsρ.le] at hgradGU
    have hint : Integrable (fun y ↦ ‖fderiv ℝ (ζ s) y‖) (volume.restrict (G ∩ U)) := by
      have hKB : Integrable ((Metric.closedBall x ρ).indicator fun _ ↦ (K : ℝ))
          (volume.restrict (G ∩ U)) :=
        ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (C := (K : ℝ)) measure_closedBall_lt_top.ne)).restrict
      refine hKB.mono' (measurable_fderiv ℝ (ζ s)).norm.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [norm_norm]
      by_cases hy : y ∈ Metric.closedBall x ρ
      · rw [indicator_of_mem hy]
        exact norm_fderiv_le_of_lipschitz ℝ hK
      · rw [indicator_of_notMem hy, fderiv_of_notMem_tsupport ℝ fun h ↦ hy (hts h), norm_zero]
    calc ∫ y, ζ s y * inner ℝ (ν y) w ∂μ = -∫ y in G ∩ U, fderiv ℝ (ζ s) y w := by
          rw [hGG, neg_neg]
          exact integral_congr_ae (ae_of_all _ fun y ↦
            congrArg (ζ s y * ·) (real_inner_comm w (ν y)))
      _ ≤ ‖∫ y in G ∩ U, fderiv ℝ (ζ s) y w‖ := by
          rw [Real.norm_eq_abs]
          exact neg_le_abs _
      _ ≤ ∫ y in G ∩ U, ‖fderiv ℝ (ζ s) y w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in G ∩ U, ‖fderiv ℝ (ζ s) y‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _) hint
            (ae_of_all _ fun y ↦ ?_)
          calc ‖fderiv ℝ (ζ s) y w‖ ≤ ‖fderiv ℝ (ζ s) y‖ * ‖w‖ := (fderiv ℝ (ζ s) y).le_opNorm w
            _ ≤ ‖fderiv ℝ (ζ s) y‖ * 1 := by gcongr
            _ = ‖fderiv ℝ (ζ s) y‖ := mul_one _
      _ = (V ρ - V s) / (ρ - s) := hgradGU
  have hR : Tendsto (fun s ↦ (V ρ - V s) / (ρ - s)) (𝓝[<] ρ) (𝓝 d) := by
    rw [hasDerivAt_iff_tendsto_slope] at hV
    refine (hV.mono_left (nhdsWithin_mono _ fun t (ht : t ∈ Iio ρ) ↦ ne_of_lt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < ρ)
    rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hL : Tendsto (fun s ↦ ∫ y, ζ s y * inner ℝ (ν y) w ∂μ) (𝓝[<] ρ)
      (𝓝 (∫ y in Metric.ball x ρ, inner ℝ (ν y) w ∂μ)) := by
    rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall x ρ).indicator fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hρ] with s hs
      obtain ⟨⟨K, hK⟩, -⟩ := hζ s hs.1 hs.2
      exact hK.continuous.aestronglyMeasurable.mul
        ((continuous_id.inner continuous_const).comp_aestronglyMeasurable hνm)
    · filter_upwards [Ioo_mem_nhdsLT hρ] with s hs
      obtain ⟨-, -, -, h01, -, h0, -⟩ := hζ s hs.1 hs.2
      filter_upwards [hν1] with y hy
      by_cases hyb : y ∈ Metric.ball x ρ
      · rw [indicator_of_mem (Metric.ball_subset_closedBall hyb), norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (h01 y).1]
        calc ζ s y * ‖inner ℝ (ν y) w‖ ≤ 1 * 1 := by
              gcongr
              · exact (h01 y).2
              · exact (norm_inner_le_norm (ν y) w).trans (by rw [hy, one_mul]; exact hw)
          _ = 1 := one_mul 1
      · rw [h0 y hyb, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) y
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (C := (1 : ℝ)) hμB.ne)
    · refine ae_of_all _ fun y ↦ ?_
      by_cases hyb : y ∈ Metric.ball x ρ
      · rw [indicator_of_mem hyb]
        refine tendsto_const_nhds.congr' ?_
        have hdy : dist y x < ρ := hyb
        filter_upwards [Ioo_mem_nhdsLT hdy] with s hs
        obtain ⟨-, -, -, -, h1, -⟩ := hζ s (dist_nonneg.trans_lt hs.1) hs.2
        rw [h1 y hs.1, one_mul]
      · rw [indicator_of_notMem hyb]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hρ] with s hs
        obtain ⟨-, -, -, -, -, h0, -⟩ := hζ s hs.1 hs.2
        rw [h0 y hyb, zero_mul]
  exact le_of_tendsto_of_tendsto hL hR
    (by filter_upwards [Ioo_mem_nhdsLT hρ] with s hs using hkey s hs.1 hs.2)
private theorem eLpNorm_indicator_le : ∀ (n : ℕ), ∃ c : ℝ, 0 < c ∧
    ∀ (U G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν →
      ∀ (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : ℝ≥0), LipschitzWith K ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ U → (∀ y, 0 ≤ ζ y) →
        eLpNorm (G.indicator ζ) ((n + 1 : ℝ≥0∞) / n) volume ≤
          ENNReal.ofReal (c * (∫ y, ζ y ∂μ + ∫ y in G, ‖fderiv ℝ ζ y‖)) := by
  intro n
  obtain ⟨c, hc, hsob⟩ := eLpNorm_le_const_mul_integral_fderiv_of_lipschitz n
  refine ⟨c, hc, ?_⟩
  intro U G μ ν hU hG hGG ζ K hζ hζc hζU hζ0
  obtain ⟨δ, hδ, hδU⟩ := hζc.isCompact.exists_cthickening_subset_open hU hζU
  have hδμ : μ (Metric.cthickening δ (tsupport ζ)) < ∞ :=
    hGG.2.1 _ hζc.isCompact.cthickening hδU
  obtain ⟨ρ, hρC, hρc, hρ0, hρ1, hρs, hρG⟩ :=
    exists_mollifier_seq (n + 1) δ hδ
  obtain ⟨hLip, hbd, hae, hweak⟩ := hρG G hG
  have hr : ∀ j : ℕ, δ / ((j : ℝ) + 1) ≤ δ := fun j ↦
    div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hr0 : Tendsto (fun j : ℕ ↦ δ / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hw : ∀ j : ℕ, (∃ K' : ℝ≥0, LipschitzWith K' (fun y ↦ ζ y * ∫ z in G, ρ j (y - z))) ∧
      HasCompactSupport (fun y ↦ ζ y * ∫ z in G, ρ j (y - z)) ∧
      ∫ y, ‖fderiv ℝ (fun y ↦ ζ y * ∫ z in G, ρ j (y - z)) y‖ ≤
        (∫ y, ζ y * ‖fderiv ℝ (fun x ↦ ∫ z in G, ρ j (x - z)) y‖) +
          ∫ y, (∫ z in G, ρ j (y - z)) * ‖fderiv ℝ ζ y‖ := fun j ↦ by
    obtain ⟨L, hL⟩ := hLip j
    exact lipschitz_mul_fderiv_integral_le (n + 1) ζ
      (fun x ↦ ∫ z in G, ρ j (x - z)) K L hζ hζc hζ0 hL (hbd j)
  have hkey : ∀ j : ℕ, ∫ y, ζ y * ‖fderiv ℝ (fun x ↦ ∫ z in G, ρ j (x - z)) y‖ ≤
      ∫ z, (∫ y, ζ y * ρ j (y - z)) ∂μ := fun j ↦
    mollified_fderiv_integral_le (n + 1) U G μ ν hU hG hGG ζ (ρ j)
      (δ / ((j : ℝ) + 1)) hζ.continuous hζc hζ0 (hρC j) (hρc j) (hρ0 j) (hρs j)
      ((Metric.cthickening_mono (hr j) _).trans hδU)
  have hμlim := tendsto_mollified_integral (n + 1) μ ζ ρ
    (fun j : ℕ ↦ δ / ((j : ℝ) + 1)) δ hζ.continuous hζc hδμ (fun j ↦ (hρC j).continuous)
    hρ0 hρ1 hρs hr hr0
  have hDζ : Integrable (fun y ↦ ‖fderiv ℝ ζ y‖) := by
    have hsupp : Function.support (fun y ↦ ‖fderiv ℝ ζ y‖) ⊆ tsupport ζ := by
      intro y hy
      by_contra h
      exact hy (by simp [fderiv_of_notMem_tsupport ℝ h])
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    exact Measure.integrableOn_of_bounded (M := K) hζc.isCompact.measure_lt_top.ne
      (measurable_fderiv ℝ ζ).norm.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hζ)
  have hlim := hμlim.add (hweak (fun y ↦ ‖fderiv ℝ ζ y‖) hDζ)
  have hbound : ∀ j : ℕ, eLpNorm (fun y ↦ ζ y * ∫ z in G, ρ j (y - z)) ((n + 1 : ℝ≥0∞) / n)
      volume ≤ ENNReal.ofReal (c * ((∫ z, (∫ y, ζ y * ρ j (y - z)) ∂μ) +
        ∫ y, (∫ z in G, ρ j (y - z)) * ‖fderiv ℝ ζ y‖)) := by
    intro j
    obtain ⟨⟨K', hK'⟩, hcs, hgrad⟩ := hw j
    refine (hsob _ K' hK' hcs).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (hgrad.trans (by linarith [hkey j])) hc.le
  have hwlim : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      Tendsto (fun j : ℕ ↦ ζ y * ∫ z in G, ρ j (y - z)) atTop (𝓝 (G.indicator ζ y)) := by
    filter_upwards [hae] with y hy
    have hy' : G.indicator ζ y = ζ y * G.indicator (fun _ ↦ (1 : ℝ)) y := by
      by_cases hyG : y ∈ G <;> simp [hyG]
    rw [hy']
    exact hy.const_mul (ζ y)
  calc eLpNorm (G.indicator ζ) ((n + 1 : ℝ≥0∞) / n) volume
      ≤ atTop.liminf fun j : ℕ ↦
          eLpNorm (fun y ↦ ζ y * ∫ z in G, ρ j (y - z)) ((n + 1 : ℝ≥0∞) / n) volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun j ↦ (hw j).1.choose_spec.continuous.aestronglyMeasurable) _
          (hζ.continuous.aestronglyMeasurable.indicator₀ hG) hwlim
    _ ≤ atTop.liminf fun j : ℕ ↦ ENNReal.ofReal (c * ((∫ z, (∫ y, ζ y * ρ j (y - z)) ∂μ) +
          ∫ y, (∫ z in G, ρ j (y - z)) * ‖fderiv ℝ ζ y‖)) :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = ENNReal.ofReal (c * (∫ y, ζ y ∂μ + ∫ y in G, ‖fderiv ℝ ζ y‖)) :=
        ((ENNReal.continuous_ofReal.tendsto _).comp (hlim.const_mul c)).liminf_eq
private theorem ball_volume_rpow_le_of_isoperimetric : ∀ (n : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ (U G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν → ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (ρ d : ℝ), 0 < ρ → Metric.closedBall x ρ ⊆ U → 0 < volume (G ∩ Metric.ball x ρ) → HasDerivAt (fun r : ℝ ↦ (volume (G ∩ Metric.ball x r)).toReal) d ρ → (volume (G ∩ Metric.ball x ρ)).toReal ^ ((n : ℝ) / (n + 1)) ≤ c * ((μ (Metric.ball x ρ)).toReal + d) := by
  intro n
  obtain ⟨c, hc, hsob⟩ := eLpNorm_indicator_le n
  refine ⟨c, hc, fun U G μ ν hU hG hμν x ρ d hρ hcl hpos hderiv ↦ ?_⟩
  have hp0 : (n + 1 : ℝ≥0∞) / n ≠ 0 := ENNReal.div_ne_zero.2 ⟨by simp, ENNReal.natCast_ne_top n⟩
  have hpa : 1 / ((n + 1 : ℝ≥0∞) / n).toReal = (n : ℝ) / (n + 1) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one, one_div_div]
  set V : ℝ → ℝ := fun r ↦ (volume (G ∩ Metric.ball x r)).toReal
  have hfin : ∀ r, volume (G ∩ Metric.ball x r) ≠ ∞ := fun r ↦
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hVρ : 0 < V ρ := ENNReal.toReal_pos hpos.ne' (hfin ρ)
  have hμB : μ (Metric.ball x ρ) ≠ ∞ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (hμν.2.1 _ (isCompact_closedBall x ρ) hcl)).ne
  have hstar : ∀ s, 0 < s → s < ρ → 0 < volume (G ∩ Metric.ball x s) →
      V s ^ ((n : ℝ) / (n + 1)) ≤ c * ((μ (Metric.ball x ρ)).toReal + (V ρ - V s) / (ρ - s)) := by
    intro s hs hsρ hVs
    obtain ⟨ζ, ⟨K, hK⟩, hζc, hζt, hζ01, hζ1, hζ0, hζD⟩ :=
      exists_radial_cutoff (n + 1) x s ρ hs hsρ
    have hS := hsob U G μ ν hU hG hμν ζ K hK hζc (hζt.trans hcl) fun y ↦ (hζ01 y).1
    have hD : ∫ y in G, ‖fderiv ℝ ζ y‖ = (V ρ - V s) / (ρ - s) := hζD G hG
    have hD0 : 0 ≤ (V ρ - V s) / (ρ - s) :=
      div_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (hfin ρ)
        (measure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hsρ.le)))))
        (sub_nonneg.2 hsρ.le)
    have hI0 : 0 ≤ ∫ y, ζ y ∂μ := integral_nonneg fun y ↦ (hζ01 y).1
    have hI : ∫ y, ζ y ∂μ ≤ (μ (Metric.ball x ρ)).toReal := by
      calc ∫ y, ζ y ∂μ ≤ ∫ y, (Metric.ball x ρ).indicator 1 y ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ (hζ01 y).1)
              ((integrable_indicator_iff measurableSet_ball).2
                (integrableOn_const (C := (1 : ℝ)) hμB)) (ae_of_all _ fun y ↦ ?_)
            by_cases hy : y ∈ Metric.ball x ρ
            · rw [indicator_of_mem hy]
              exact (hζ01 y).2
            · rw [indicator_of_notMem hy, hζ0 y hy]
        _ = (μ (Metric.ball x ρ)).toReal := integral_indicator_one measurableSet_ball
    have hGs : NullMeasurableSet (G ∩ Metric.ball x s) volume :=
      hG.inter measurableSet_ball.nullMeasurableSet
    have hlow : volume (G ∩ Metric.ball x s) ^ ((n : ℝ) / (n + 1)) ≤
        eLpNorm (G.indicator ζ) ((n + 1 : ℝ≥0∞) / n) volume := by
      have h1 := eLpNorm_indicator_const' (c := (1 : ℝ)) hGs hVs.ne' hp0
      rw [hpa, enorm_one, one_mul] at h1
      rw [← h1]
      refine eLpNorm_mono (aestronglyMeasurable_const.indicator₀ hGs) fun y ↦ ?_
      by_cases hy : y ∈ G ∩ Metric.ball x s
      · rw [indicator_of_mem hy, indicator_of_mem hy.1, hζ1 y hy.2]
      · rw [indicator_of_notMem hy, norm_zero]
        exact norm_nonneg _
    have hR0 : 0 ≤ c * (∫ y, ζ y ∂μ + ∫ y in G, ‖fderiv ℝ ζ y‖) := by
      rw [hD]
      exact mul_nonneg hc.le (add_nonneg hI0 hD0)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlow.trans hS)
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hR0, hD] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_left (add_le_add hI le_rfl) hc.le)
  have hcont : Tendsto V (𝓝[<] ρ) (𝓝 (V ρ)) :=
    hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun s ↦ (V ρ - V s) / (ρ - s)) (𝓝[<] ρ) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono _ fun s (hs : s < ρ) ↦ hs.ne)).congr fun s ↦ by
        rw [slope_comm, slope_def_field]
  change V ρ ^ ((n : ℝ) / (n + 1)) ≤ c * ((μ (Metric.ball x ρ)).toReal + d)
  refine le_of_tendsto_of_tendsto (hcont.rpow_const (Or.inl hVρ.ne'))
    ((tendsto_const_nhds.add hslope).const_mul c) ?_
  filter_upwards [Ioo_mem_nhdsLT hρ, hcont.eventually (lt_mem_nhds hVρ)] with s hs hVs
  exact hstar s hs.1 hs.2 (ENNReal.toReal_pos_iff.1 hVs).1
private theorem pow_le_of_differential_inequality : ∀ (n : ℕ) (K ρ₁ : ℝ) (V : ℝ → ℝ), 0 < K → MonotoneOn V (Ioo 0 ρ₁) → (∀ ρ ∈ Ioo 0 ρ₁, 0 < V ρ) → (∀ᵐ ρ ∂(volume : Measure ℝ), ρ ∈ Ioo 0 ρ₁ → ∃ d : ℝ, HasDerivAt V d ρ ∧ V ρ ^ ((n : ℝ) / (n + 1)) ≤ K * d) → ∀ ρ ∈ Ioo 0 ρ₁, (ρ / ((n + 1) * K)) ^ (n + 1) ≤ V ρ := by
  intro n K ρ₁ V hK hmono hpos hderiv ρ hρ
  set b : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hb_def
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set W : ℝ → ℝ := fun t => V t ^ b
  have hWmono : MonotoneOn W (Ioo 0 ρ₁) := fun x hx y hy hxy =>
    Real.rpow_le_rpow (hpos x hx).le (hmono hx hy hxy) hb.le
  have hWpos : ∀ t ∈ Ioo 0 ρ₁, 0 < W t := fun t ht => Real.rpow_pos_of_pos (hpos t ht) b
  set s : ℝ := (((n : ℝ) + 1) * K)⁻¹ with hs_def
  have hs : 0 < s := inv_pos.mpr (by positivity)
  have hsb : s = b / K := by
    rw [hs_def, hb_def, mul_inv, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  have hWderiv : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 ρ₁ →
      ∃ w : ℝ, HasDerivAt W w t ∧ s ≤ w := by
    filter_upwards [hderiv] with t ht htI
    obtain ⟨d, hd, hdK⟩ := ht htI
    have hVt := hpos t htI
    refine ⟨d * b * V t ^ (b - 1), hd.rpow_const (Or.inl hVt.ne'), ?_⟩
    have hexp : b - 1 = -((n : ℝ) / (n + 1)) := by
      rw [hb_def]; push_cast; field_simp; ring
    rw [hexp, Real.rpow_neg hVt.le]
    have hA : 0 < V t ^ ((n : ℝ) / (n + 1)) := Real.rpow_pos_of_pos hVt _
    rw [le_mul_inv_iff₀ hA, hsb]
    calc b / K * V t ^ ((n : ℝ) / (n + 1)) = b * (V t ^ ((n : ℝ) / (n + 1)) / K) := by ring
      _ ≤ b * d := mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hK]; linarith) hb.le
      _ = d * b := by ring
  have key : s * ρ ≤ W ρ := by
    have hρ0 : 0 < ρ := hρ.1
    have hρ1 : ρ < ρ₁ := hρ.2
    have hmemI : ∀ x, 0 < x → min x ρ ∈ Ioo 0 ρ₁ := fun x hx =>
      ⟨lt_min hx hρ0, (min_le_right x ρ).trans_lt hρ1⟩
    set g : ℝ → ℝ := fun x => if x ≤ 0 then 0 else W (min x ρ) with hg_def
    have hg : Monotone g := by
      intro x y hxy
      simp only [hg_def]
      split_ifs with hx hy hy
      · exact le_rfl
      · exact (hWpos _ (hmemI y (not_le.mp hy))).le
      · exact absurd (hxy.trans hy) hx
      · exact hWmono (hmemI x (not_le.mp hx)) (hmemI y (not_le.mp hy)) (min_le_min_right ρ hxy)
    set μ : Measure ℝ := hg.stieltjesFunction.measure with hμ
    have hμle : μ (Ioc 0 ρ) ≤ ENNReal.ofReal (W ρ) := by
      rw [hμ, StieltjesFunction.measure_Ioc, hg.stieltjesFunction_eq, hg.stieltjesFunction_eq]
      apply ENNReal.ofReal_le_ofReal
      have h1 : Function.rightLim g ρ ≤ g (ρ + 1) := hg.rightLim_le (by linarith)
      have h2 : g 0 ≤ Function.rightLim g 0 := hg.le_rightLim le_rfl
      have h3 : g (ρ + 1) = W ρ := by
        simp only [hg_def]
        rw [ite_eq_right (not_le.mpr (by linarith)), min_eq_right (by linarith)]
      have h4 : g 0 = 0 := by simp [hg_def]
      linarith
    have hae : ∀ᵐ x ∂(volume.restrict (Ioo 0 ρ)), ENNReal.ofReal s ≤ μ.rnDeriv volume x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hWderiv, hg.ae_hasDerivAt] with x hx hgx hxI
      obtain ⟨w, hw, hsw⟩ := hx ⟨hxI.1, hxI.2.trans hρ1⟩
      have hgw : HasDerivAt g w x := by
        apply hw.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
        simp only [hg_def]
        rw [ite_eq_right (not_le.mpr hy.1), min_eq_left hy.2.le]
      have hwx := hgx.unique hgw
      calc ENNReal.ofReal s ≤ ENNReal.ofReal w := ENNReal.ofReal_le_ofReal hsw
        _ = ENNReal.ofReal (μ.rnDeriv volume x).toReal := by rw [hwx]
        _ ≤ μ.rnDeriv volume x := ENNReal.ofReal_toReal_le
    have hint : ENNReal.ofReal s * volume (Ioo 0 ρ) ≤ μ (Ioc 0 ρ) :=
      calc ENNReal.ofReal s * volume (Ioo 0 ρ) = ∫⁻ _ in Ioo 0 ρ, ENNReal.ofReal s := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Ioo 0 ρ, μ.rnDeriv volume x := lintegral_mono_ae hae
        _ ≤ volume.withDensity (μ.rnDeriv volume) (Ioo 0 ρ) := withDensity_apply_le _ _
        _ ≤ μ (Ioo 0 ρ) := Measure.le_iff'.1 (Measure.withDensity_rnDeriv_le μ volume) _
        _ ≤ μ (Ioc 0 ρ) := measure_mono Ioo_subset_Ioc_self
    rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hs.le] at hint
    exact (ENNReal.ofReal_le_ofReal_iff (hWpos ρ hρ).le).mp (hint.trans hμle)
  have hsρ : ρ / ((n + 1) * K) = s * ρ := by rw [hs_def]; ring
  calc (ρ / ((n + 1) * K)) ^ (n + 1) = (s * ρ) ^ (n + 1) := by rw [hsρ]
    _ ≤ W ρ ^ (n + 1) := pow_le_pow_left₀ (mul_pos hs hρ.1).le key _
    _ = V ρ := Real.rpow_inv_natCast_pow (hpos ρ hρ).le (Nat.succ_ne_zero n)
theorem IsGaussGreenPair.ball_volume_ge_of_half_average : ∀ (n : ℕ), ∃ c : ℝ, 0 < c ∧ ∀ (U G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → NullMeasurableSet G volume → IsGaussGreenPair U G μ ν → ∀ (x w : EuclideanSpace ℝ (Fin (n + 1))) (ρ₁ : ℝ), ‖w‖ ≤ 1 → Metric.ball x ρ₁ ⊆ U → (∀ ρ ∈ Ioo 0 ρ₁, 0 < μ (Metric.ball x ρ) ∧ (μ (Metric.ball x ρ)).toReal ≤ 2 * ∫ y in Metric.ball x ρ, inner ℝ (ν y) w ∂μ) → ∀ ρ ∈ Ioo 0 ρ₁, ENNReal.ofReal (c * ρ ^ (n + 1)) ≤ volume (G ∩ Metric.ball x ρ) := by
  intro n
  obtain ⟨cF, hcF, hiso⟩ := ball_volume_rpow_le_of_isoperimetric n
  have hK : 0 < 3 * cF := by positivity
  refine ⟨(1 / ((n + 1) * (3 * cF))) ^ (n + 1), by positivity, ?_⟩
  intro U G μ ν hU hG hGG x w ρ₁ hw hball hmass ρ hρ
  set V : ℝ → ℝ := fun r ↦ (volume (G ∩ Metric.ball x r)).toReal
  have hfin : ∀ r, volume (G ∩ Metric.ball x r) ≠ ∞ := fun r ↦
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hVmono : Monotone V := fun r s hrs ↦ ENNReal.toReal_mono (hfin s)
    (measure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball hrs)))
  have hcl : ∀ r ∈ Ioo 0 ρ₁, Metric.closedBall x r ⊆ U := fun r hr ↦
    (Metric.closedBall_subset_ball hr.2).trans hball
  have hm : ∀ r ∈ Ioo 0 ρ₁, 0 < (μ (Metric.ball x r)).toReal := fun r hr ↦
    ENNReal.toReal_pos (hmass r hr).1.ne' ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (hGG.2.1 _ (isCompact_closedBall x r) (hcl r hr))).ne
  have hVpos : ∀ r ∈ Ioo 0 ρ₁, 0 < V r := by
    intro r hr
    by_contra hVr
    have hr2 : r / 2 ∈ Ioo 0 ρ₁ := ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩
    have hd : HasDerivAt V 0 (r / 2) := by
      refine (hasDerivAt_const (r / 2) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (half_lt_self hr.1)] with t ht
      exact le_antisymm ((hVmono ht.le).trans (not_lt.1 hVr)) ENNReal.toReal_nonneg
    have h₁ := integral_normal_inner_le_hasDerivAt (n + 1) U G μ ν hU hG hGG x w (r / 2) 0
      hr2.1 (hcl _ hr2) hw hd
    linarith [(hmass _ hr2).2, hm _ hr2]
  have hae : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo 0 ρ₁ →
      ∃ d : ℝ, HasDerivAt V d r ∧ V r ^ ((n : ℝ) / (n + 1)) ≤ 3 * cF * d := by
    filter_upwards [hVmono.ae_differentiableAt] with r hr hrI
    have h₁ := integral_normal_inner_le_hasDerivAt (n + 1) U G μ ν hU hG hGG x w r
      (deriv V r) hrI.1 (hcl r hrI) hw hr.hasDerivAt
    have h₂ := hiso U G μ ν hU hG hGG x r (deriv V r) hrI.1 (hcl r hrI)
      (ENNReal.toReal_pos_iff.1 (hVpos r hrI)).1 hr.hasDerivAt
    have h₃ : (μ (Metric.ball x r)).toReal ≤ 2 * deriv V r := by linarith [(hmass r hrI).2]
    refine ⟨deriv V r, hr.hasDerivAt, h₂.trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left h₃ hcF.le]
  have hV := pow_le_of_differential_inequality n (3 * cF) ρ₁ V hK (hVmono.monotoneOn _)
    hVpos hae ρ hρ
  rw [ENNReal.ofReal_le_iff_le_toReal (hfin ρ), ← mul_pow, one_div_mul_eq_div]
  exact hV
end DifferentialGeometry.Analysis.GeometricMeasure.FinitePerimeter
