/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.WeakLimitPositiveDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.MassMeasureRepresentation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassRepresentation
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
@[expose] public section
namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal _root_.Topology
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
private theorem euclideanCovectorCoordinate_sum_smul_wedgeCovectors :
    ∀ (P k : ℕ) (c : IncreasingMultiIndex k P → ℝ) (J : IncreasingMultiIndex k P),
      euclideanCovectorCoordinate (∑ I : IncreasingMultiIndex k P,
        c I • wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) : Covector (EuclideanSpace ℝ (Fin P)) k) J = c J := by
  intro P k c J
  classical
  have hK : ∀ I : IncreasingMultiIndex k P, wedgeCovectors k (fun j => EuclideanSpace.proj (I j))
      (fun j => EuclideanSpace.single (J j) (1 : ℝ)) = if I = J then 1 else 0 := by
    intro I
    rw [wedgeCovectors_apply_det]
    split_ifs with hIJ
    · subst hIJ
      convert Matrix.det_one (n := Fin k) (R := ℝ)
      ext i j
      simp [Matrix.one_apply, PiLp.single_apply, I.injective.eq_iff]
    · obtain ⟨i, hi⟩ : ∃ i, ∀ j, I i ≠ J j := by
        by_contra! h
        apply hIJ
        rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
        have hsub : Set.range I ⊆ Set.range J := by
          rintro _ ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := h i
          exact ⟨j, hj.symm⟩
        refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range J)
        rw [Set.ncard_range_of_injective J.injective, Set.ncard_range_of_injective I.injective]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [PiLp.single_apply, hi j]
  rw [euclideanCovectorCoordinate, ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]



private theorem euclideanCovectorNorm_eq_sqrt_sum_coordinate_sq :
    ∀ (P k : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) k), euclideanCovectorNorm α =
      Real.sqrt (∑ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate α I ^ 2) := by
  intro P k α
  unfold euclideanCovectorNorm
  congr 1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun I _ => ⇑I)
    (fun f hf => OrderEmbedding.ofStrictMono f (Finset.mem_filter.1 hf).2)
    (fun I _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, I.strictMono⟩)
    (fun _ _ => Finset.mem_univ _) (fun I _ => ?_) (fun f _ => ?_) (fun I _ => ?_)
  · exact RelEmbedding.ext fun _ => rfl
  · exact OrderEmbedding.coe_ofStrictMono _
  · simp only [euclideanCovectorCoordinate, EuclideanSpace.basisFun_apply]

private theorem exists_unit_field_integral_ge : ∀ (N : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure (EuclideanSpace ℝ (Fin N))) (R : ℝ) (g : EuclideanSpace ℝ (Fin N) → E), IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin N)) R) μ → ∀ ε : ℝ, 0 < ε → ∃ F : EuclideanSpace ℝ (Fin N) → E, Continuous F ∧ tsupport F ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R ∧ (∀ x, ‖F x‖ ≤ 1) ∧ Integrable (fun x => inner ℝ (F x) (g x)) μ ∧ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ‖g x‖ ∂μ ≤ ∫ x, inner ℝ (F x) (g x) ∂μ + ε := by
  intro N E _ _ μ R g hg ε hε
  have hpair : ∀ F : EuclideanSpace ℝ (Fin N) → E, Continuous F → tsupport F ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R →
      (∀ x, ‖F x‖ ≤ 1) → Integrable (fun x => inner ℝ (F x) (g x)) μ ∧
        ∫ x, inner ℝ (F x) (g x) ∂μ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, inner ℝ (F x) (g x) ∂μ := by
    intro F hFc hFs hF1
    have hzero : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) R → inner ℝ (F x) (g x) = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hFs h), inner_zero_left]
    have hint : IntegrableOn (fun x => inner ℝ (F x) (g x)) (ball (0 : EuclideanSpace ℝ (Fin N)) R) μ :=
      (Integrable.norm hg).mono' (continuous_inner.comp_aestronglyMeasurable
        (hFc.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
        (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hF1 x)))
    exact ⟨(integrableOn_iff_integrable_of_support_subset fun x hx =>
      not_not.mp fun h => hx (hzero x h)).mp hint,
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm⟩
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, continuous_const, by rw [tsupport_zero]; exact empty_subset _, fun x => by simp,
      by simp, ?_⟩
    rw [ball_eq_empty.mpr hR]
    simp [hε.le]
  obtain ⟨g', hg'm, hgg'⟩ := hg.aestronglyMeasurable
  obtain ⟨ρ, hρ⟩ : ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ, ρ = fun x => ‖g' x‖ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin N) → E, u = fun x => (ρ x)⁻¹ • g' x := ⟨_, rfl⟩
  have hρx : ∀ x, ρ x = ‖g' x‖ := fun x => by rw [hρ]
  have hux : ∀ x, u x = (ρ x)⁻¹ • g' x := fun x => by rw [hu]
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => by rw [hρx]; exact norm_nonneg _
  have hρm : StronglyMeasurable ρ := by rw [hρ]; exact hg'm.norm
  have hum : StronglyMeasurable u := by
    rw [hu]; exact hρm.measurable.inv.stronglyMeasurable.smul hg'm
  have hgρu : ∀ x, g' x = ρ x • u x := by
    intro x
    rw [hux, smul_smul]
    rcases eq_or_ne (g' x) 0 with h | h
    · rw [h, smul_zero]
    · rw [mul_inv_cancel₀ (by rw [hρx]; exact norm_ne_zero_iff.mpr h), one_smul]
  have hu1 : ∀ x, ‖u x‖ ≤ 1 := by
    intro x
    rw [hux, norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 x), hρx]
    rcases eq_or_ne ‖g' x‖ 0 with h | h
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have hu1' : ∀ x, g' x ≠ 0 → ‖u x‖ = 1 := by
    intro x hx
    rw [hux, norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 x), hρx,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hgρ : (fun x => ‖g x‖) =ᵐ[μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)] ρ :=
    hgg'.mono fun x hx => by simp only [hρx, hx]
  have hρi : Integrable ρ (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) := (Integrable.norm hg).congr hgρ
  have hρ_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ‖g x‖ ∂μ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ρ x ∂μ :=
    integral_congr_ae hgρ
  have hρmeas : Measurable fun x => ENNReal.ofReal (ρ x) := hρm.measurable.ennreal_ofReal
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (EuclideanSpace ℝ (Fin N)),
      ν = (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)).withDensity fun x => ENNReal.ofReal (ρ x) :=
    ⟨_, rfl⟩
  have : IsFiniteMeasure ν := by
    rw [hν]
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall hρ0)]
    exact ENNReal.ofReal_ne_top
  have hνS : ∀ S, MeasurableSet S → S ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R →
      ν S = ENNReal.ofReal (∫ x in S, ρ x ∂μ) := by
    intro S hS hSB
    rw [hν, withDensity_apply _ hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSB,
      ofReal_integral_eq_lintegral_ofReal (IntegrableOn.mono_set hρi hSB)
        (Eventually.of_forall hρ0)]
  have huL1 : MemLp u 1 ν := MemLp.of_bound hum.aestronglyMeasurable 1 (Eventually.of_forall hu1)
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨R', hR'0, hR'R, hνR'⟩ : ∃ R', 0 < R' ∧ R' < R ∧
      ν (ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R') < ENNReal.ofReal (ε / 4) := by
    have hanti : Antitone fun n : ℕ => ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 (R - R / (n + 2)) := by
      intro m n hmn
      refine sdiff_subset_sdiff_right (closedBall_subset_closedBall ?_)
      have : R / (n + 2) ≤ R / (m + 2) := div_le_div_of_nonneg_left hR.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 2)
      linarith
    have hempty : (⋂ n : ℕ, ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 (R - R / (n + 2))) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hx 0).1
      obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - ‖x‖))
      have hpos : 0 < R - ‖x‖ := sub_pos.mpr hxR
      have hlt : R / (n + 2) < R - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hn
        nlinarith
      exact (hx n).2 (mem_closedBall_zero_iff.mpr (by linarith))
    have htend := tendsto_measure_iInter_atTop (μ := ν)
      (fun n => (measurableSet_ball.diff measurableSet_closedBall).nullMeasurableSet) hanti
      ⟨0, measure_ne_top ν _⟩
    rw [hempty, measure_empty] at htend
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε4))).exists
    refine ⟨R - R / (n + 2), ?_, ?_, hn⟩
    · have : R / (n + 2) < R := div_lt_self hR (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      linarith
    · have : 0 < R / (n + 2) := by positivity
      linarith
  obtain ⟨g₀, hg₀s, hg₀L1, hg₀c, -⟩ :=
    MemLp.exists_hasCompactSupport_eLpNorm_sub_le (α := EuclideanSpace ℝ (Fin N)) (E := E) (μ := ν) (p := 1) (f := u) ENNReal.one_ne_top huL1 (ε := ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr hε4).ne'
  obtain ⟨C₀, hC₀⟩ := hg₀c.bounded_above_of_compact_support hg₀s
  have h51 : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (ρ x * ‖g₀ x - u x‖) ∂μ ≤
      ENNReal.ofReal (ε / 4) :=
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (ρ x * ‖g₀ x - u x‖) ∂μ
        = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
            ((fun x => ENNReal.ofReal (ρ x)) * fun x => ‖(u - g₀) x‖ₑ) x ∂μ := by
          refine lintegral_congr fun x => ?_
          change ENNReal.ofReal (ρ x * ‖g₀ x - u x‖) = ENNReal.ofReal (ρ x) * ‖u x - g₀ x‖ₑ
          rw [ENNReal.ofReal_mul (hρ0 x), ofReal_norm, enorm_sub_rev]
      _ = ∫⁻ x, ‖(u - g₀) x‖ₑ ∂ν := by
          rw [hν, lintegral_withDensity_eq_lintegral_mul _ hρmeas
            (hum.sub hg₀c.stronglyMeasurable).enorm]
      _ ≤ eLpNorm (u - g₀) 1 ν := lintegral_enorm_le_eLpNorm_one
      _ ≤ ENNReal.ofReal (ε / 4) := hg₀L1
  obtain ⟨R'', hR''⟩ : ∃ R'' : ℝ, R'' = (R + R') / 2 := ⟨_, rfl⟩
  have hR'R'' : R' < R'' := by rw [hR'']; linarith
  have hR''R : R'' < R := by rw [hR'']; linarith
  obtain ⟨χ, hχ⟩ : ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ, χ = fun x => min 1 (max 0 ((R'' - ‖x‖) / (R'' - R'))) :=
    ⟨_, rfl⟩
  have hχx : ∀ x, χ x = min 1 (max 0 ((R'' - ‖x‖) / (R'' - R'))) := fun x => by rw [hχ]
  have hχc : Continuous χ := by
    rw [hχ]
    exact continuous_const.min (continuous_const.max
      ((continuous_const.sub continuous_norm).div_const _))
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by rw [hχx]; exact le_min zero_le_one (le_max_left _ _)
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => by rw [hχx]; exact min_le_left _ _
  have hχin : ∀ x, ‖x‖ ≤ R' → χ x = 1 := by
    intro x hx
    rw [hχx, min_eq_left]
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hχout : ∀ x, R'' ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    rw [hχx, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      min_eq_right zero_le_one]
  have hχs : tsupport χ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
    have hsupp : Function.support χ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R'' := fun x hx =>
      mem_ball_zero_iff.mpr (not_le.mp fun h => hx (hχout x h))
    exact (closure_mono hsupp).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR''R))
  have hmax : ∀ a : E, 0 < max 1 ‖a‖ := fun a => zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨pr, hpr⟩ : ∃ pr : E → E, pr = fun a => (max 1 ‖a‖)⁻¹ • a := ⟨_, rfl⟩
  have hprx : ∀ a, pr a = (max 1 ‖a‖)⁻¹ • a := fun a => by rw [hpr]
  have hprc : Continuous pr := by
    rw [hpr]
    exact ((continuous_const.max continuous_norm).inv₀ fun a => (hmax a).ne').smul continuous_id
  have hpr1 : ∀ a, ‖pr a‖ ≤ 1 := by
    intro a
    rw [hprx, norm_smul, norm_inv, Real.norm_of_nonneg (hmax a).le, inv_mul_le_iff₀ (hmax a),
      mul_one]
    exact le_max_right _ _
  have hpr2 : ∀ a b : E, ‖b‖ ≤ 1 → ‖pr a - b‖ ≤ 2 * ‖a - b‖ := by
    intro a b hb
    rcases le_or_gt ‖a‖ 1 with ha | ha
    · rw [hprx, max_eq_left ha, inv_one, one_smul]
      linarith [norm_nonneg (a - b)]
    · have ha0 : 0 < ‖a‖ := zero_lt_one.trans ha
      have h1 : ‖pr a - a‖ = ‖a‖ - 1 := by
        rw [hprx, max_eq_right ha.le,
          show ‖a‖⁻¹ • a - a = (‖a‖⁻¹ - 1) • a by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ ha.le)),
          neg_sub, sub_mul, one_mul, inv_mul_cancel₀ ha0.ne']
      have h2 : ‖a‖ - 1 ≤ ‖a - b‖ := by linarith [norm_sub_norm_le a b]
      calc ‖pr a - b‖ = ‖(pr a - a) + (a - b)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖pr a - a‖ + ‖a - b‖ := norm_add_le _ _
        _ ≤ 2 * ‖a - b‖ := by linarith
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ (Fin N) → E, F = fun x => χ x • pr (g₀ x) := ⟨_, rfl⟩
  have hFx : ∀ x, F x = χ x • pr (g₀ x) := fun x => by rw [hF]
  have hFc : Continuous F := by rw [hF]; exact hχc.smul (hprc.comp hg₀c)
  have hFs : tsupport F ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R := by
    rw [hF]; exact (tsupport_smul_subset_left _ _).trans hχs
  have hF1 : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    rw [hFx, norm_smul, Real.norm_of_nonneg (hχ0 x)]
    nlinarith [hχ0 x, hχ1 x, hpr1 (g₀ x), norm_nonneg (pr (g₀ x))]
  obtain ⟨hFi, hFeq⟩ := hpair F hFc hFs hF1
  refine ⟨F, hFc, hFs, hF1, hFi, ?_⟩
  have h9 : ∀ x, ρ x - ρ x * (1 - χ x) - 2 * (ρ x * ‖g₀ x - u x‖) ≤ inner ℝ (F x) (g' x) := by
    intro x
    have hinner : inner ℝ (F x) (g' x) = χ x * ρ x * inner ℝ (pr (g₀ x)) (u x) := by
      rw [hFx, hgρu x, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hinner]
    rcases eq_or_ne (g' x) 0 with h0 | h0
    · have : ρ x = 0 := by rw [hρx, h0, norm_zero]
      rw [this]; simp
    · have hux1 : ‖u x‖ = 1 := hu1' x h0
      have hlow : 1 - 2 * ‖g₀ x - u x‖ ≤ inner ℝ (pr (g₀ x)) (u x) := by
        have e1 : inner ℝ (pr (g₀ x)) (u x) = 1 + inner ℝ (pr (g₀ x) - u x) (u x) := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq, hux1]; ring
        have e2 := abs_real_inner_le_norm (pr (g₀ x) - u x) (u x)
        have e3 := hpr2 (g₀ x) (u x) (hu1 x)
        rw [hux1, mul_one] at e2
        rw [e1]
        linarith [neg_abs_le (inner ℝ (pr (g₀ x) - u x) (u x))]
      have hd0 : 0 ≤ ‖g₀ x - u x‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hlow (mul_nonneg (hχ0 x) (hρ0 x)),
        mul_nonneg (sub_nonneg.mpr (hχ1 x)) (mul_nonneg (hρ0 x) hd0)]
  have hi2 : Integrable (fun x => ρ x * (1 - χ x)) (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    hρi.mul_bdd (c := 1) (continuous_const.sub hχc).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχ1 x))]; linarith [hχ0 x])
  have hi3 : Integrable (fun x => ρ x * ‖g₀ x - u x‖) (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    hρi.mul_bdd (c := C₀ + 1) (hg₀c.stronglyMeasurable.sub hum).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hC₀ x) (hu1 x)))
  have hi4 : Integrable (fun x => inner ℝ (F x) (g' x)) (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    hρi.mono' (continuous_inner.comp_aestronglyMeasurable
      (hFc.aestronglyMeasurable.prodMk hg'm.aestronglyMeasurable))
      (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans (by
        rw [hρx]; exact mul_le_of_le_one_left (norm_nonneg _) (hF1 x)))
  have hAm : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R') :=
    measurableSet_ball.diff measurableSet_closedBall
  have h11a : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ρ x * (1 - χ x) ∂μ ≤ ε / 4 := by
    have hle : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ρ x * (1 - χ x) ∂μ ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R').indicator ρ x ∂μ := by
      refine setIntegral_mono_on hi2 (hρi.indicator hAm) measurableSet_ball fun x hx => ?_
      by_cases hxA : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R'
      · rw [indicator_of_mem hxA]
        nlinarith [hρ0 x, hχ0 x]
      · have hxR' : ‖x‖ ≤ R' := by
          by_contra h
          exact hxA ⟨hx, fun h' => h (mem_closedBall_zero_iff.mp h')⟩
        rw [indicator_of_notMem hxA, hχin x hxR', sub_self, mul_zero]
    have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
          (ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R').indicator ρ x ∂μ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R', ρ x ∂μ := by
      rw [setIntegral_indicator hAm, inter_eq_right.mpr sdiff_subset]
    have hlt : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R \ closedBall 0 R', ρ x ∂μ < ε / 4 := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hε4, ← hνS _ hAm sdiff_subset]
      exact hνR'
    linarith
  have h11b : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ρ x * ‖g₀ x - u x‖ ∂μ ≤ ε / 4 := by
    rw [← ENNReal.ofReal_le_ofReal_iff hε4.le, ofReal_integral_eq_lintegral_ofReal hi3
      (Eventually.of_forall fun x => mul_nonneg (hρ0 x) (norm_nonneg _))]
    exact h51
  have hiA : Integrable (fun x => ρ x - ρ x * (1 - χ x)) (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) :=
    hρi.sub hi2
  have hiB : Integrable (fun x => ρ x - ρ x * (1 - χ x) - 2 * (ρ x * ‖g₀ x - u x‖))
      (μ.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)) := hiA.sub (hi3.const_mul 2)
  have h12 := integral_mono hiB hi4 h9
  rw [integral_sub hiA (hi3.const_mul 2), integral_sub hρi hi2, integral_const_mul] at h12
  have hFg : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, inner ℝ (F x) (g x) ∂μ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, inner ℝ (F x) (g' x) ∂μ :=
    integral_congr_ae (hgg'.mono fun x hx => by simp only [hx])
  rw [hρ_eq, hFeq, hFg]
  linarith
private theorem exists_form_lintegral_coordNorm_le : ∀ (N k : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (κ : EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k) (R : ℝ), (∀ γ : IncreasingMultiIndex k N, IntegrableOn (fun x => euclideanNVectorCoordinate (κ x) γ) (ball (0 : EuclideanSpace ℝ (Fin N)) R) μ) → ∀ ε : ℝ, 0 < ε → ∃ ω : EuclideanSpace ℝ (Fin N) → Covector (EuclideanSpace ℝ (Fin N)) k, Continuous ω ∧ tsupport ω ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R ∧ (∀ x, euclideanCovectorNorm (ω x) ≤ 1) ∧ Integrable (fun x => κ x (ω x)) μ ∧ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (Real.sqrt (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2)) ∂μ ≤ ENNReal.ofReal (∫ x, κ x (ω x) ∂μ + ε) := by
  intro N k μ κ R hκ ε hε
  classical
  obtain ⟨c, hc_apply⟩ : ∃ c : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (IncreasingMultiIndex k N),
      ∀ x γ, c x γ = euclideanNVectorCoordinate (κ x) γ :=
    ⟨fun x => WithLp.toLp 2 fun γ => euclideanNVectorCoordinate (κ x) γ, fun _ _ => rfl⟩
  have hc_sum : c = fun x => ∑ γ : IncreasingMultiIndex k N,
      euclideanNVectorCoordinate (κ x) γ • EuclideanSpace.single γ (1 : ℝ) := by
    funext x
    ext β
    simp [hc_apply, Pi.single_apply, mul_ite]
  have hc : IntegrableOn c (ball (0 : EuclideanSpace ℝ (Fin N)) R) μ := by
    rw [hc_sum]
    exact integrable_finsetSum _ fun γ _ => (hκ γ).smul_const _
  have hc_norm : ∀ x, ‖c x‖ =
      Real.sqrt (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2) := by
    intro x
    simp [EuclideanSpace.norm_eq, hc_apply]
  obtain ⟨F, hF, hFB, hF1, hFi, hFle⟩ := exists_unit_field_integral_ge N
    (EuclideanSpace ℝ (IncreasingMultiIndex k N)) μ R c hc ε hε
  obtain ⟨ω, hω⟩ : ∃ ω : EuclideanSpace ℝ (Fin N) → Covector (EuclideanSpace ℝ (Fin N)) k, ∀ x, ω x = ∑ γ : IncreasingMultiIndex k N,
      F x γ • wedgeCovectors k (fun j => EuclideanSpace.proj (γ j)) :=
    ⟨_, fun _ => rfl⟩
  have hpair : (fun x => κ x (ω x)) = fun x => inner ℝ (F x) (c x) := by
    funext x
    simp only [hω, map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, hc_apply, euclideanNVectorCoordinate, mul_comm]
  refine ⟨ω, ?_, ?_, fun x => ?_, ?_, ?_⟩
  · rw [show ω = _ from funext hω]
    fun_prop
  · refine (closure_mono (Function.support_subset_iff'.2 fun x hx => ?_)).trans hFB
    rw [Function.notMem_support] at hx
    simp [hω, hx]
  · have hcoord : ∀ β, euclideanCovectorCoordinate (ω x) β = F x β := by
      intro β
      rw [hω]
      exact euclideanCovectorCoordinate_sum_smul_wedgeCovectors N k (fun γ => F x γ) β
    calc euclideanCovectorNorm (ω x)
        = Real.sqrt (∑ β : IncreasingMultiIndex k N, (F x β) ^ 2) := by
          rw [euclideanCovectorNorm_eq_sqrt_sum_coordinate_sq]
          simp only [hcoord]
      _ = ‖F x‖ := by simp [EuclideanSpace.norm_eq]
      _ ≤ 1 := hF1 x
  · rw [hpair]
    exact hFi
  · rw [hpair]
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (Real.sqrt
          (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2)) ∂μ
        = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal ‖c x‖ ∂μ := by simp only [hc_norm]
      _ = ENNReal.ofReal (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ‖c x‖ ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (Integrable.norm hc)
          (Eventually.of_forall fun x => norm_nonneg (c x))).symm
      _ ≤ ENNReal.ofReal (∫ x, inner ℝ (F x) (c x) ∂μ + ε) := ENNReal.ofReal_le_ofReal hFle
theorem nVector_pairing_expansion : ∀ (P n : ℕ) (w : NVector (EuclideanSpace ℝ (Fin P)) n) (c : Covector (EuclideanSpace ℝ (Fin P)) n), w c = ∑ I : IncreasingMultiIndex n P, euclideanCovectorCoordinate c I * w (wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) := by
  intro P n w c
  have hc : c = ∑ I : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate c I • wedgeCovectors n (fun j => EuclideanSpace.proj (I j)) := by
    refine DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.pairing_covector_ext P n _ _ fun J => ?_
    have hsum : euclideanCovectorCoordinate (∑ I : IncreasingMultiIndex n P,
          euclideanCovectorCoordinate c I • wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) J =
        ∑ I : IncreasingMultiIndex n P, euclideanCovectorCoordinate c I *
          euclideanCovectorCoordinate (wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) J := by
      simp only [euclideanCovectorCoordinate, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [hsum, Finset.sum_eq_single J]
    · rw [(DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.pairing_wedge_kronecker P n J).1, mul_one]
    · intro I _ hIJ
      rw [(DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.pairing_wedge_kronecker P n I).2 J (Ne.symm hIJ), mul_zero]
    · intro hJ
      exact absurd (Finset.mem_univ J) hJ
  calc w c = w (∑ I : IncreasingMultiIndex n P,
        euclideanCovectorCoordinate c I • wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) :=
        congrArg w hc
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
private theorem lintegral_coordNorm_le_mass : ∀ (N k : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k) (μ : Measure (EuclideanSpace ℝ (Fin N))) (κ : EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k), IsMeasureRepresentation Y μ κ → ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2)) ∂μ ≤ Y.mass := by
  intro N k Y μ κ hY
  rcases eq_or_ne Y.mass ∞ with hM | hM
  · rw [hM]
    exact le_top
  have hball : ∀ R : ℕ, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (Real.sqrt
      (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2)) ∂μ ≤ Y.mass := by
    intro R
    have hint : ∀ γ : IncreasingMultiIndex k N,
        IntegrableOn (fun x => euclideanNVectorCoordinate (κ x) γ) (ball (0 : EuclideanSpace ℝ (Fin N)) R) μ :=
      fun γ => (DifferentialGeometry.Analysis.GeometricMeasure.Currents.isMeasureRepresentation_integrableOn_coord N k univ univ
        isOpen_univ subset_rfl Y μ κ hY (closedBall 0 R) (isCompact_closedBall 0 R)
        (subset_univ _) γ).mono_set ball_subset_closedBall
    have hW : IsCompactlyContainedOpen (ball (0 : EuclideanSpace ℝ (Fin N)) R) univ :=
      ⟨isOpen_ball, (isCompact_closedBall 0 R).closure_of_subset ball_subset_closedBall,
        subset_univ _⟩
    have hmass : Y.massOn (ball (0 : EuclideanSpace ℝ (Fin N)) R) ≤ ENNReal.ofReal Y.mass.toReal := by
      rw [ENNReal.ofReal_toReal hM]
      exact Y.massOn_mono (subset_univ _)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨ω, hω, hωR, hω1, -, hle⟩ := exists_form_lintegral_coordNorm_le
      N k μ κ R hint ε (NNReal.coe_pos.mpr hε)
    have hωM : ∫ x, κ x (ω x) ∂μ ≤ Y.mass.toReal := by
      have h := (DifferentialGeometry.Analysis.GeometricMeasure.Currents.isMeasureRepresentation_abs_integral_le_of_massOn_le N k univ _ hW Y μ κ hY
        Y.mass.toReal 1 ENNReal.toReal_nonneg hmass ω hω hωR hω1).2
      rw [mul_one] at h
      exact (le_abs_self _).trans h
    calc _ ≤ ENNReal.ofReal (∫ x, κ x (ω x) ∂μ + ε) := hle
      _ ≤ ENNReal.ofReal (Y.mass.toReal + ε) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = Y.mass + ε := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg, ENNReal.ofReal_toReal hM,
          ENNReal.ofReal_coe_nnreal]
  calc _ = ∫⁻ x in ⋃ R : ℕ, ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (Real.sqrt
        (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2)) ∂μ := by
        rw [iUnion_ball_nat, Measure.restrict_univ]
    _ = ⨆ R : ℕ, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, ENNReal.ofReal (Real.sqrt
        (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (κ x) γ) ^ 2)) ∂μ :=
        setLIntegral_iUnion_of_directed _
          (Monotone.directed_le fun _ _ h => ball_subset_ball (Nat.cast_le.mpr h))
    _ ≤ Y.mass := iSup_le hball
private theorem ae_tendsto_of_summable_lintegral :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (E : Type) [NormedAddCommGroup E] [CompleteSpace E] (f : ℕ → X → E), (∀ n, AEStronglyMeasurable (f n) μ) → (∑' n, ∫⁻ x, ‖f (n + 1) x - f n x‖ₑ ∂μ) ≠ ∞ → ∃ g : X → E, AEStronglyMeasurable g μ ∧ (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧ Tendsto (fun n => ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  intro X _ μ E _ _ f hf hsum
  set d : ℕ → X → ℝ≥0∞ := fun n x => ‖f (n + 1) x - f n x‖ₑ
  have hd : ∀ n, AEMeasurable (d n) μ := fun n => ((hf (n + 1)).sub (hf n)).enorm
  have hS : ∫⁻ x, ∑' n, d n x ∂μ = ∑' n, ∫⁻ x, d n x ∂μ := lintegral_tsum hd
  have hfin : ∀ᵐ x ∂μ, ∑' n, d n x < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hd) (by rw [hS]; exact hsum)
  have hedist : ∀ x n, edist (f n x) (f (n + 1) x) ≤ d n x := fun x n => by
    rw [edist_comm, edist_eq_enorm_sub]
  have hcauchy : ∀ᵐ x ∂μ, CauchySeq (fun n => f n x) := by
    filter_upwards [hfin] with x hx
    exact cauchySeq_of_edist_le_of_tsum_ne_top (fun n => d n x) (hedist x) hx.ne
  set g : X → E := fun x => limUnder atTop (fun n => f n x)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    filter_upwards [hcauchy] with x hx
    exact hx.tendsto_limUnder
  refine ⟨g, aestronglyMeasurable_of_tendsto_ae atTop hf hlim, hlim, ?_⟩
  have htail : ∀ n, ∀ᵐ x ∂μ, ‖f n x - g x‖ₑ ≤ ∑' m, d (n + m) x := by
    intro n
    filter_upwards [hfin, hlim] with x hx hxl
    rw [← edist_eq_enorm_sub]
    exact edist_le_tsum_of_edist_le_of_tendsto (fun m => d m x) (hedist x) hxl n
  have hbound : ∀ n, ∫⁻ x, ‖f n x - g x‖ₑ ∂μ ≤ ∑' m, ∫⁻ x, d (n + m) x ∂μ := by
    intro n
    calc ∫⁻ x, ‖f n x - g x‖ₑ ∂μ ≤ ∫⁻ x, ∑' m, d (n + m) x ∂μ := lintegral_mono_ae (htail n)
      _ = ∑' m, ∫⁻ x, d (n + m) x ∂μ := lintegral_tsum fun m => hd (n + m)
  have htend : Tendsto (fun n => ∑' m, ∫⁻ x, d (n + m) x ∂μ) atTop (𝓝 0) := by
    have := ENNReal.tendsto_sum_nat_add (fun m => ∫⁻ x, d m x ∂μ) hsum
    simpa [add_comm] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun n => bot_le) hbound
theorem density_bound_of_weightedTangent : ∀ (Q n : ℕ) (M C : Set (EuclideanSpace ℝ (Fin Q))) (θ : EuclideanSpace ℝ (Fin Q) → ℝ) (y : EuclideanSpace ℝ (Fin Q)) (T : Submodule ℝ (EuclideanSpace ℝ (Fin Q))), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → NullMeasurableSet C (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → C ⊆ M → (∀ x ∈ M, 0 ≤ θ x) → 0 < θ y → HasWeightedApproximateTangentSpaceAt n M θ y T → (∃ r : ℝ, 0 < r ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y r) < ∞ ∧ IntegrableOn θ (M ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) → ContinuousWithinAt θ C y → ∃ K : ℝ≥0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y ρ) ≤ K * ENNReal.ofReal (ρ ^ n) := by
  intro Q n M C θ y T hM hC hCM hθ hθy hT ⟨r, hr, hfin, hint⟩ hθC
  have hzero : ∀ z : EuclideanSpace ℝ (Fin Q), 2 ≤ ‖z‖ → min 1 (max 0 (2 - ‖z‖)) = (0 : ℝ) := fun z hz => by
    rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  let φ₀ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin Q)) ℝ :=
    ⟨⟨fun z => min 1 (max 0 (2 - ‖z‖)), by fun_prop⟩,
      HasCompactSupport.intro (isCompact_closedBall 0 2) fun z hz =>
        hzero z (not_le.1 (mt mem_closedBall_zero_iff.2 hz)).le⟩
  have hφ₀ : ∀ z, φ₀ z = min 1 (max 0 (2 - ‖z‖)) := fun _ => rfl
  have hφ₀01 : ∀ z, 0 ≤ φ₀ z ∧ φ₀ z ≤ 1 := fun z => by
    rw [hφ₀]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hφ₀one : ∀ z, ‖z‖ ≤ 1 → φ₀ z = 1 := fun z hz => by
    rw [hφ₀]
    exact min_eq_left (le_max_of_le_right (by linarith))
  set L₀ : ℝ := ∫ z in (T : Set (EuclideanSpace ℝ (Fin Q))), φ₀ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
  obtain ⟨δ, hδ, hδθ⟩ := Metric.continuousWithinAt_iff.1 hθC (θ y / 2) (half_pos hθy)
  refine ⟨((θ y * L₀ + 1) / (θ y / 2)).toNNReal, ?_⟩
  filter_upwards [(hT.2 φ₀).eventually (eventually_le_nhds (lt_add_one (θ y * L₀))),
    Ioo_mem_nhdsGT (lt_min (half_pos hr) hδ)] with ρ hρ ⟨hρ0, hρrδ⟩
  have hρr : ρ < r / 2 := hρrδ.trans_le (min_le_left _ _)
  have hρδ : ρ < δ := hρrδ.trans_le (min_le_right _ _)
  have hρn : 0 < ρ ^ n := pow_pos hρ0 n
  have hnorm : ∀ x, ‖blowUp y ρ x‖ = ρ⁻¹ * dist x y := by
    intro x
    rw [blowUp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ0), dist_eq_norm]
  have hcont : Continuous (blowUp y ρ) := by
    unfold blowUp
    fun_prop
  have hψM : IntegrableOn (fun x => φ₀ (blowUp y ρ x) * θ x) M
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    have hψr : IntegrableOn (fun x => φ₀ (blowUp y ρ x) * θ x)
        (M ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) :=
      Integrable.bdd_mul (c := 1) hint (φ₀.continuous.comp hcont).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (hφ₀01 _).1]
          exact (hφ₀01 _).2)
    refine hψr.of_ae_sdiff_eq_zero hM (ae_of_all _ fun x hx => ?_)
    have hxr : r < dist x y := not_le.1 fun h => hx.2 ⟨hx.1, h⟩
    have h2 : 2 ≤ ‖blowUp y ρ x‖ := by
      rw [hnorm, le_inv_mul_iff₀ hρ0]
      linarith
    rw [hφ₀, hzero _ h2, zero_mul]
  have hψ0 : 0 ≤ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict M]
      fun x => φ₀ (blowUp y ρ x) * θ x := by
    filter_upwards [ae_restrict_mem₀ hM] with x hx
    exact mul_nonneg (hφ₀01 _).1 (hθ x hx)
  have hA : NullMeasurableSet (C ∩ closedBall y ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) :=
    hC.inter measurableSet_closedBall.nullMeasurableSet
  have hAM : C ∩ closedBall y ρ ⊆ M := inter_subset_left.trans hCM
  have hfinρ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y ρ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin.ne (measure_mono (inter_subset_inter_right _
      (closedBall_subset_closedBall (by linarith))))
  have hle : θ y / 2 * (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).real (C ∩ closedBall y ρ) ≤
      ∫ x in M, φ₀ (blowUp y ρ x) * θ x
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    calc θ y / 2 * (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).real (C ∩ closedBall y ρ)
        = ∫ _ in C ∩ closedBall y ρ, θ y / 2 ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in C ∩ closedBall y ρ, φ₀ (blowUp y ρ x) * θ x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
          refine setIntegral_mono_ae_restrict (integrableOn_const hfinρ) (hψM.mono_set hAM) ?_
          filter_upwards [ae_restrict_mem₀ hA] with x hx
          have h1 : ‖blowUp y ρ x‖ ≤ 1 := by
            rw [hnorm, inv_mul_le_iff₀ hρ0, mul_one]
            exact hx.2
          have hθx := hδθ hx.1 ((mem_closedBall.1 hx.2).trans_lt hρδ)
          rw [Real.dist_eq, abs_lt] at hθx
          rw [hφ₀one _ h1, one_mul]
          linarith [hθx.1]
      _ ≤ ∫ x in M, φ₀ (blowUp y ρ x) * θ x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) :=
          setIntegral_mono_set hψM hψ0 hAM.eventuallySubset
  have hη : ∀ x, y + ρ • blowUp y ρ x = x := fun x => by
    rw [blowUp, smul_inv_smul₀ hρ0.ne', add_sub_cancel]
  have hW : ∫ x in M, φ₀ (blowUp y ρ x) * θ x
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ρ ^ n * ∫ z in blowUp y ρ '' M, φ₀ z * θ (y + ρ • z)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    rw [DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.blowup_set_integral_image Q n y ρ M _ hρ0, mul_inv_cancel_left₀ hρn.ne']
    simp_rw [hη]
  have hkey : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).real (C ∩ closedBall y ρ) ≤
      (θ y * L₀ + 1) / (θ y / 2) * ρ ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hθy)]
    have hup := mul_le_mul_of_nonneg_left hρ hρn.le
    rw [← hW] at hup
    linarith
  calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y ρ)
      = ENNReal.ofReal ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).real (C ∩ closedBall y ρ)) :=
        (ofReal_measureReal hfinρ).symm
    _ ≤ ENNReal.ofReal ((θ y * L₀ + 1) / (θ y / 2) * ρ ^ n) := ENNReal.ofReal_le_ofReal hkey
    _ = ((θ y * L₀ + 1) / (θ y / 2)).toNNReal * ENNReal.ofReal (ρ ^ n) :=
        ENNReal.ofReal_mul' hρn.le
theorem approxTangent_of_weightedTangent : ∀ (Q n : ℕ) (M C : Set (EuclideanSpace ℝ (Fin Q))) (θ : EuclideanSpace ℝ (Fin Q) → ℝ) (y : EuclideanSpace ℝ (Fin Q)) (T : Submodule ℝ (EuclideanSpace ℝ (Fin Q))), NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → NullMeasurableSet C (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → C ⊆ M → (∀ x ∈ M, 0 ≤ θ x) → 0 < θ y → HasWeightedApproximateTangentSpaceAt n M θ y T → (∃ r : ℝ, 0 < r ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y r) < ∞ ∧ IntegrableOn θ (M ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) → ContinuousWithinAt θ C y → Tendsto (fun ρ : ℝ => (∫⁻ x in (M \ C) ∩ closedBall y ρ, ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 0) → DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt n C y T := by
  intro Q n M C θ y T hM hC hCM hθ hθy hW hr hθC hdens
  have hK := DifferentialGeometry.Analysis.GeometricMeasure.Currents.density_bound_of_weightedTangent Q n M C θ y T hM hC hCM hθ hθy
    hW hr hθC
  refine ⟨hW.1, fun φ => ?_⟩
  have ha : Tendsto (fun t : ℝ => (t ^ n)⁻¹ * ∫ x in M,
      φ (blowUp y t x) * θ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
      (𝓝[>] 0) (𝓝 (θ y * ∫ z in (T : Set (EuclideanSpace ℝ (Fin Q))), φ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))) := by
    refine (hW.2 φ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hη : ∀ x, y + t • blowUp y t x = x := fun x => by
      rw [blowUp, smul_inv_smul₀ (ne_of_gt ht), add_sub_cancel]
    have h := DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.blowup_set_integral_image Q n y t M
      (fun z => φ z * θ (y + t • z)) ht
    simp only [hη] at h
    exact h
  have hb := DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.weighted_tangent_continuity_error_vanishes Q n C θ y φ hC hθC hK
  have hc := DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.weighted_tangent_remainder_vanishes Q n (M \ C) θ y φ (hM.diff hC)
    (fun x hx => hθ x hx.1) hdens
  have hm := ((ha.sub hb).sub hc).const_mul (θ y)⁻¹
  rw [sub_zero, sub_zero, ← mul_assoc, inv_mul_cancel₀ hθy.ne', one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.weighted_tangent_blowup_integral_split Q n M C θ y φ hM hC hCM hr,
    self_mem_nhdsWithin] with t hsplit ht
  rw [DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.blowup_set_integral_image Q n y t C φ ht, hsplit]
  field_simp
  ring
private theorem ae_zero_density_off_set :
    ∀ (Q n : ℕ) (S : Set (EuclideanSpace ℝ (Fin Q))) (g : EuclideanSpace ℝ (Fin Q) → ℝ≥0∞), NullMeasurableSet S (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → ∫⁻ x in S ∩ K, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) < ∞) → ∀ᵐ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))), y ∉ S → Tendsto (fun ρ : ℝ => (∫⁻ x in S ∩ closedBall y ρ, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 0) := by
  intro Q n S g hS hfin
  set μ : Measure (EuclideanSpace ℝ (Fin Q)) := μHE[n] with hμ
  set ν : Measure (EuclideanSpace ℝ (Fin Q)) := (μ.restrict S).withDensity g with hν
  have hνB : ∀ B : Set (EuclideanSpace ℝ (Fin Q)), MeasurableSet B → ν B = ∫⁻ x in S ∩ B, g x ∂μ := by
    intro B hB
    rw [hν, withDensity_apply _ hB, Measure.restrict_restrict hB, inter_comm B S]
  set A : Set (EuclideanSpace ℝ (Fin Q)) := toMeasurable μ S
  have hAm : MeasurableSet A := measurableSet_toMeasurable μ S
  have hνA : ν Aᶜ = 0 := by
    rw [hνB _ hAm.compl,
      (disjoint_compl_right_iff_subset.mpr (subset_toMeasurable μ S)).inter_eq,
      Measure.restrict_empty, lintegral_zero_measure]
  have hdiam : ∀ (c : EuclideanSpace ℝ (Fin Q)) (s : ℝ), ediam (closedBall c s) ≤ ENNReal.ofReal (2 * s) :=
    fun c s => ediam_le_of_forall_dist_le fun y hy z hz => by
      have := dist_triangle_right y z c
      rw [mem_closedBall] at hy hz
      linarith
  have hcore : ∀ m : Measure (EuclideanSpace ℝ (Fin Q)), m univ ≠ ∞ → m Aᶜ = 0 → ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
      μH[n] {y | y ∉ A ∧ ∀ δ > 0, ∃ ρ ∈ Ioo 0 δ,
        ε * ENNReal.ofReal ρ ^ n < m (closedBall y ρ)} = 0 := by
    intro m hm hmA ε hε0 hεtop
    set Z := {y | y ∉ A ∧ ∀ δ > 0, ∃ ρ ∈ Ioo 0 δ,
      ε * ENNReal.ofReal ρ ^ n < m (closedBall y ρ)}
    have : IsFiniteMeasure m := ⟨lt_top_iff_ne_top.mpr hm⟩
    have hstep : ∀ k : ℕ, ∃ u : Set (EuclideanSpace ℝ (Fin Q) × ℝ), u.Countable ∧
        (∀ b ∈ u, b.2 ∈ Ioo 0 (1 / ((k : ℝ) + 1))) ∧
        Z ⊆ ⋃ b ∈ u, closedBall b.1 (5 * b.2) ∧
        ε * ∑' b : u, ENNReal.ofReal b.1.2 ^ n ≤ (k : ℝ≥0∞)⁻¹ := by
      intro k
      obtain ⟨C, hCA, hCc, hCm⟩ := hAm.exists_isClosed_sdiff_lt (μ := m) (measure_ne_top m A)
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k))
      let t : Set (EuclideanSpace ℝ (Fin Q) × ℝ) := {b | b.1 ∈ Z ∧ b.2 ∈ Ioo 0 (1 / ((k : ℝ) + 1)) ∧
        closedBall b.1 b.2 ⊆ Cᶜ ∧ ε * ENNReal.ofReal b.2 ^ n < m (closedBall b.1 b.2)}
      obtain ⟨u, hut, hudisj, hucov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t Prod.fst Prod.snd
          (1 / ((k : ℝ) + 1)) (fun b hb => hb.2.1.2.le) 5 (by norm_num)
      have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun b hb =>
        (nonempty_ball.mpr (hut hb).2.1.1).mono ball_subset_interior_closedBall
      refine ⟨u, hucount, fun b hb => (hut hb).2.1, ?_, ?_⟩
      · intro y hy
        obtain ⟨δ₀, hδ₀, hδ₀C⟩ := Metric.isOpen_iff.mp hCc.isOpen_compl y fun h => hy.1 (hCA h)
        obtain ⟨ρ, hρ, hρm⟩ := hy.2 (min δ₀ (1 / ((k : ℝ) + 1))) (by positivity)
        have hρC : closedBall y ρ ⊆ Cᶜ :=
          (closedBall_subset_ball (hρ.2.trans_le (min_le_left _ _))).trans hδ₀C
        obtain ⟨b, hbu, hb⟩ :=
          hucov (y, ρ) ⟨hy, ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩, hρC, hρm⟩
        exact mem_iUnion₂.mpr ⟨b, hbu, hb (mem_closedBall_self hρ.1.le)⟩
      · have := hucount.to_subtype
        calc ε * ∑' b : u, ENNReal.ofReal b.1.2 ^ n
            = ∑' b : u, ε * ENNReal.ofReal b.1.2 ^ n := ENNReal.tsum_mul_left.symm
          _ ≤ ∑' b : u, m (closedBall b.1.1 b.1.2 ∩ Cᶜ) := ENNReal.tsum_le_tsum fun b => by
              rw [inter_eq_left.mpr (hut b.2).2.2.1]
              exact (hut b.2).2.2.2.le
          _ = m (⋃ b : u, closedBall b.1.1 b.1.2 ∩ Cᶜ) := (measure_iUnion
              (fun i j hij => (hudisj i.2 j.2 (Subtype.coe_ne_coe.mpr hij)).mono
                inter_subset_left inter_subset_left)
              (fun _ => measurableSet_closedBall.inter hCc.isOpen_compl.measurableSet)).symm
          _ ≤ m Cᶜ := measure_mono (iUnion_subset fun _ => inter_subset_right)
          _ ≤ m ((A \ C) ∪ Aᶜ) := measure_mono fun x hx => by
              by_cases h : x ∈ A
              exacts [Or.inl ⟨h, hx⟩, Or.inr h]
          _ ≤ m (A \ C) + m Aᶜ := measure_union_le _ _
          _ ≤ (k : ℝ≥0∞)⁻¹ := by
              rw [hmA, add_zero]
              exact hCm.le
    choose u hucount hurad hucov husum using hstep
    have : ∀ k, Countable (u k) := fun k => (hucount k).to_subtype
    refine le_antisymm ?_ bot_le
    calc μH[n] Z ≤ liminf (fun k => ∑' b : u k, ediam (closedBall b.1.1 (5 * b.1.2)) ^ (n : ℝ))
          atTop := by
          refine Measure.hausdorffMeasure_le_liminf_tsum (n : ℝ) Z
            (fun k : ℕ => ENNReal.ofReal (10 * (1 / ((k : ℝ) + 1)))) ?_
            (fun k (b : u k) => closedBall b.1.1 (5 * b.1.2)) ?_ ?_
          · simpa using ENNReal.tendsto_ofReal
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10)
          · refine Eventually.of_forall fun k b => (hdiam _ _).trans (ENNReal.ofReal_le_ofReal ?_)
            have := (hurad k b.1 b.2).2
            linarith
          · refine Eventually.of_forall fun k y hy => ?_
            obtain ⟨b, hbu, hb⟩ := mem_iUnion₂.mp (hucov k hy)
            exact mem_iUnion.mpr ⟨⟨b, hbu⟩, hb⟩
      _ ≤ liminf (fun k : ℕ => 10 ^ n * ((k : ℝ≥0∞)⁻¹ / ε)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          calc ∑' b : u k, ediam (closedBall b.1.1 (5 * b.1.2)) ^ (n : ℝ)
              ≤ ∑' b : u k, 10 ^ n * ENNReal.ofReal b.1.2 ^ n :=
                ENNReal.tsum_le_tsum fun b => by
                  rw [ENNReal.rpow_natCast, ← mul_pow]
                  gcongr
                  refine (hdiam _ _).trans ?_
                  rw [← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_mul (by norm_num)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)
            _ = 10 ^ n * ∑' b : u k, ENNReal.ofReal b.1.2 ^ n := ENNReal.tsum_mul_left
            _ ≤ 10 ^ n * ((k : ℝ≥0∞)⁻¹ / ε) := by
                gcongr
                rw [ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl hεtop), mul_comm]
                exact husum k
      _ = 0 := by
          refine Tendsto.liminf_eq ?_
          simpa using ENNReal.Tendsto.const_mul
            (ENNReal.Tendsto.div_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hε0))
            (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  have hmain : ∀ᵐ y ∂μ, y ∉ A →
      Tendsto (fun ρ : ℝ => ν (closedBall y ρ) / ENNReal.ofReal (ρ ^ n)) (𝓝[>] 0) (𝓝 0) := by
    rw [ae_iff]
    apply measure_null_of_locally_null
    intro x _
    set m := ν.restrict (closedBall x (2 / 3)) with hm_def
    have hm : m univ ≠ ∞ := by
      rw [hm_def, Measure.restrict_apply_univ, hνB _ measurableSet_closedBall]
      exact (hfin _ (isCompact_closedBall x _)).ne
    have hmA : m Aᶜ = 0 := by
      rw [hm_def, Measure.restrict_apply hAm.compl]
      exact measure_mono_null inter_subset_left hνA
    have hr : (0 : ℝ) < 1 / 3 := by norm_num
    refine ⟨_ ∩ ball x (1 / 3), inter_mem_nhdsWithin _ (ball_mem_nhds x hr), ?_⟩
    rw [hμ, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    refine (congrArg _ (measure_mono_null ?_ (measure_iUnion_null fun k : ℕ =>
      hcore m hm hmA ((k : ℝ≥0∞) + 1)⁻¹ (by simp) (by simp)))).trans (smul_zero _)
    rintro y ⟨hy, hyx⟩
    simp only [mem_ofPred_eq, not_imp] at hy
    obtain ⟨hyA, hyT⟩ := hy
    rw [ENNReal.tendsto_nhds_zero] at hyT
    push Not at hyT
    obtain ⟨ε, hε, hfreq⟩ := hyT
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine mem_iUnion.mpr ⟨k, hyA, fun δ hδ => ?_⟩
    obtain ⟨ρ, hρf, hρ⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_min hδ hr))).exists
    refine ⟨ρ, ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have hsub : closedBall y ρ ⊆ closedBall x (2 / 3) := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hyx
      linarith [dist_triangle z y x, hρ.2.trans_le (min_le_right δ (1 / 3))]
    rw [hm_def, Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hsub,
      ← ENNReal.ofReal_pow hρ.1.le]
    refine ENNReal.mul_lt_of_lt_div (lt_of_le_of_lt ?_ hρf)
    exact (ENNReal.inv_le_inv.mpr (by simp)).trans hk.le
  filter_upwards [hmain, hS.toMeasurable_ae_eq] with y hy hyA hyS
  refine (hy fun h => hyS (hyA ▸ h)).congr fun ρ => ?_
  rw [hνB _ measurableSet_closedBall]
private theorem approxTangent_iff_of_subset :
    ∀ (N k : ℕ) (E E' : Set (EuclideanSpace ℝ (Fin N))), E ⊆ E' → NullMeasurableSet E (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) →
      NullMeasurableSet E' (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (E' ∩ K) < ∞) →
      ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin N))).restrict E), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k E x Q ↔
          DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k E' x Q := by
  intro N k E E' hEE' hE hE' hfin
  have hS : NullMeasurableSet (E' \ E) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) := hE'.diff hE
  have hSfin : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      ∫⁻ _ in (E' \ E) ∩ K, (1 : ℝ≥0∞) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) < ∞ := by
    intro K hK
    rw [setLIntegral_one]
    exact (measure_mono (inter_subset_inter_left K sdiff_subset)).trans_lt (hfin K hK)
  filter_upwards [ae_restrict_of_ae
      (ae_zero_density_off_set N k (E' \ E) (fun _ => 1) hS hSfin),
    ae_restrict_mem₀ hE] with x hx hxE Q
  have hdens := hx fun h => h.2 hxE
  simp only [setLIntegral_one] at hdens
  have key : ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin N)) ℝ, Tendsto (fun r : ℝ =>
      (∫ y in blowUp x r '' E', f y ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) -
        ∫ y in blowUp x r '' E, f y ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))))
      (𝓝[>] 0) (𝓝 0) := by
    intro f
    obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
    obtain ⟨R, hR, hRf⟩ :=
      f.hasCompactSupport.isCompact.isBounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin N))
    have hvan : ∀ r : ℝ, 0 < r → ∀ z, z ∉ closedBall x (R * r) →
        f (blowUp x r z) = 0 := by
      intro r hr z hz
      by_contra hne
      have hmem := hRf (subset_tsupport f hne)
      rw [mem_closedBall, dist_zero_right, blowUp, norm_smul,
        norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr] at hmem
      rw [mem_closedBall, dist_eq_norm, not_le] at hz
      linarith [mul_comm R r]
    have hbound : ∀ r : ℝ, 0 < r →
        ‖(∫ y in blowUp x r '' E', f y
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) -
          ∫ y in blowUp x r '' E, f y
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))‖ ≤
        C * R ^ k * ((μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) ((E' \ E) ∩ closedBall x (R * r)) /
          ENNReal.ofReal ((R * r) ^ k)).toReal := by
      intro r hr
      have hcont : Continuous fun z => f (blowUp x r z) := by
        refine f.continuous.comp ?_
        unfold blowUp
        fun_prop
      have hint : IntegrableOn (fun z => f (blowUp x r z)) E'
          (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) := by
        have : IsFiniteMeasureOnCompacts ((μHE[k] : Measure (EuclideanSpace ℝ (Fin N))).restrict E') := by
          refine ⟨fun K hK => ?_⟩
          rw [Measure.restrict_apply hK.measurableSet, inter_comm]
          exact hfin K hK
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall x (R * r)) (hvan r hr))
      have hsplit : (∫ z in E', f (blowUp x r z)
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) -
          ∫ z in E, f (blowUp x r z)
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) =
          ∫ z in (E' \ E) ∩ closedBall x (R * r), f (blowUp x r z)
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) := by
        rw [← setIntegral_sdiff₀ hE hint hEE']
        exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS inter_subset_left
          (Eventually.of_forall fun z hz => hvan r hr z fun h => hz.2 ⟨hz.1, h⟩)
      have hfinB : (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) ((E' \ E) ∩ closedBall x (R * r)) < ∞ :=
        (measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt
          (hfin _ (isCompact_closedBall x (R * r)))
      rw [DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.blowup_set_integral_image N k x r E' f hr,
        DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.blowup_set_integral_image N k x r E f hr, ← mul_sub, hsplit, norm_mul,
        norm_inv, norm_pow, Real.norm_of_nonneg hr.le, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
      calc (r ^ k)⁻¹ * ‖∫ z in (E' \ E) ∩ closedBall x (R * r),
            f (blowUp x r z) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))‖
          ≤ (r ^ k)⁻¹ *
              (C * (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))).real ((E' \ E) ∩ closedBall x (R * r))) :=
            mul_le_mul_of_nonneg_left
              (norm_setIntegral_le_of_norm_le_const hfinB fun z _ => hC _) (by positivity)
        _ = C * R ^ k * ((μHE[k] : Measure (EuclideanSpace ℝ (Fin N))).real ((E' \ E) ∩ closedBall x (R * r)) /
              (R * r) ^ k) := by
            rw [mul_pow]
            field_simp
    have hlin : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun r : ℝ => R * r) (𝓝 0) (𝓝 (R * 0)) := tendsto_id.const_mul R
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hR hr
    have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hdens.comp hlin)).const_mul (C * R ^ k)
    rw [ENNReal.toReal_zero, mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with r hr using hbound r hr
  constructor
  · rintro ⟨hdim, hlim⟩
    exact ⟨hdim, fun f => by simpa using (hlim f).add (key f)⟩
  · rintro ⟨hdim, hlim⟩
    exact ⟨hdim, fun f => by simpa using (hlim f).sub (key f)⟩
theorem weightedTangent_iff_approxTangent : ∀ (N k : ℕ) (E : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ), NullMeasurableSet E (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (E ∩ K) < ∞) → (∀ x ∈ E, 0 < θ x) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → IntegrableOn θ (E ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) → ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin N))).restrict E), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)), HasWeightedApproximateTangentSpaceAt k E θ x Q ↔ DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k E x Q := by
  intro N k E θ hE hEfin hθ hθint
  obtain ⟨C, hCc, hCE, hθC, hCfin, hEC⟩ := DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.lusin_compact_pieces N k univ E θ
    isOpen_univ (subset_univ E) hE hθ fun K hK _ => hθint K hK
  have hCm : ∀ i, NullMeasurableSet (C i) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) := fun i =>
    (hCc i).isClosed.measurableSet.nullMeasurableSet
  have hS : ∀ i, NullMeasurableSet (E \ C i) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) := fun i =>
    hE.diff (hCm i)
  have hdens₁ : ∀ i, ∀ᵐ x ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))), x ∉ E \ C i →
      Tendsto (fun ρ : ℝ => (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) ((E \ C i) ∩ closedBall x ρ) /
        ENNReal.ofReal (ρ ^ k)) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have h := ae_zero_density_off_set N k (E \ C i) (fun _ => 1) (hS i)
      fun K hK => by
        simp only [setLIntegral_one]
        exact (measure_mono (inter_subset_inter_left K sdiff_subset)).trans_lt (hEfin K hK)
    simpa only [setLIntegral_one] using h
  have hdens₂ : ∀ i, ∀ᵐ x ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))), x ∉ E \ C i →
      Tendsto (fun ρ : ℝ => (∫⁻ y in (E \ C i) ∩ closedBall x ρ, ENNReal.ofReal (θ y)
        ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) / ENNReal.ofReal (ρ ^ k)) (𝓝[>] 0) (𝓝 0) := fun i =>
    ae_zero_density_off_set N k (E \ C i) (fun y => ENNReal.ofReal (θ y)) (hS i)
      fun K hK => (lintegral_mono_set (inter_subset_inter_left K sdiff_subset)).trans_lt
        (hθint K hK).lintegral_lt_top
  have hcov : ∀ᵐ x ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))), x ∈ E → x ∈ ⋃ i, C i :=
    measure_mono_null (fun x hx => not_imp.1 hx) hEC
  filter_upwards [ae_restrict_mem₀ hE, ae_restrict_of_ae (ae_all_iff.2 hdens₁),
    ae_restrict_of_ae (ae_all_iff.2 hdens₂), (ae_restrict_iff'₀ hE).2 hcov]
    with x hxE hx₁ hx₂ hxC Q
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxC
  have hxS : x ∉ E \ C i := fun h => h.2 hi
  have h₀ : Tendsto (fun ρ : ℝ => (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) ((C i \ E) ∩ closedBall x ρ) /
      ENNReal.ofReal (ρ ^ k)) (𝓝[>] 0) (𝓝 0) := by
    simp only [sdiff_eq_empty.2 (hCE i), empty_inter, measure_empty, ENNReal.zero_div]
    exact tendsto_const_nhds
  have hθ₀ : ∀ y ∈ E, 0 ≤ θ y := fun y hy => (hθ y hy).le
  have hCr : (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (C i ∩ closedBall x 1) < ∞ :=
    (measure_mono inter_subset_left).trans_lt (hCfin i)
  have hr : ∃ r : ℝ, 0 < r ∧ (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) (C i ∩ closedBall x r) < ∞ ∧
      IntegrableOn θ (E ∩ closedBall x r) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) :=
    ⟨1, one_pos, hCr, hθint _ (isCompact_closedBall x 1)⟩
  have hθx : ContinuousWithinAt θ (C i) x := (hθC i).continuousWithinAt hi
  constructor
  · intro hw
    exact DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.tangent_transfer N k E (C i) x Q hE (hCm i)
      (DifferentialGeometry.Analysis.GeometricMeasure.Currents.approxTangent_of_weightedTangent N k E (C i) θ x Q hE (hCm i) (hCE i)
        hθ₀ (hθ x hxE) hw hr hθx (hx₂ i hxS))
      ⟨1, one_pos, hCr⟩ (hx₁ i hxS) h₀
  · intro hu
    exact DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.weighted_tangent_transfer N k E (C i) θ x Q hE (hCm i) (hCE i) hi hθ₀
      (DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.tangent_transfer N k (C i) E x Q (hCm i) hE hu
        ⟨1, one_pos, hEfin _ (isCompact_closedBall x 1)⟩ h₀ (hx₁ i hxS))
      hr hθx (hx₂ i hxS)
theorem isRectifiableTriple_of_eventually_mem :
    ∀ (N k : ℕ) (M : ℕ → Set (EuclideanSpace ℝ (Fin N))) (θ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k) (M₀ : Set (EuclideanSpace ℝ (Fin N))) (θ₀ : EuclideanSpace ℝ (Fin N) → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k), (∀ j, IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin N))) k (M j) (θ j) (ξ j)) → (∀ j, ∀ x ∈ M j, 1 ≤ θ j x) → NullMeasurableSet M₀ (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) → (∀ x ∈ M₀, 1 ≤ θ₀ x) → (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → IntegrableOn θ₀ (M₀ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) → (∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin N))).restrict M₀), (∀ᶠ j in atTop, x ∈ M j) ∧ Tendsto (fun j => ξ j x) atTop (𝓝 (ξ₀ x))) → IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin N))) k M₀ θ₀ ξ₀ := by
  have hA := approxTangent_iff_of_subset
  have hB := DifferentialGeometry.Analysis.GeometricMeasure.Currents.weightedTangent_iff_approxTangent
  have hFrame := DifferentialGeometry.Analysis.GeometricMeasure.Currents.simpleNVector_orthonormal_basis_eq_abs
  intro N k M θ ξ M₀ θ₀ ξ₀ hTri hθ1 hM₀ hθ₀1 hθ₀int hpt
  set H : Measure (EuclideanSpace ℝ (Fin N)) := (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) with hH
  have hfinGen : ∀ (E : Set (EuclideanSpace ℝ (Fin N))) (ϑ : EuclideanSpace ℝ (Fin N) → ℝ), NullMeasurableSet E H →
      (∀ x ∈ E, 1 ≤ ϑ x) → ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → IntegrableOn ϑ (E ∩ K) H →
      H (E ∩ K) < ∞ := by
    intro E ϑ hE h1 K hK hint
    have hEK : NullMeasurableSet (E ∩ K) H := hE.inter hK.measurableSet.nullMeasurableSet
    calc H (E ∩ K) = ∫⁻ _x in E ∩ K, 1 ∂H := (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in E ∩ K, ‖ϑ x‖ₑ ∂H := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ hEK] with x hx
          have h := h1 x hx.1
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by linarith)]
          exact ENNReal.one_le_ofReal.mpr h
      _ < ∞ := hint.hasFiniteIntegral
  have hfin : ∀ j, ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → H (M j ∩ K) < ∞ := fun j K hK =>
    hfinGen (M j) (θ j) (hTri j).nullMeasurableSet (hθ1 j) K hK
      ((hTri j).integrableOn K hK (subset_univ K))
  have hfin₀ : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → H (M₀ ∩ K) < ∞ := fun K hK =>
    hfinGen M₀ θ₀ hM₀ hθ₀1 K hK (hθ₀int K hK)
  have hBj : ∀ j, ∀ᵐ x ∂(H.restrict (M j)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      HasWeightedApproximateTangentSpaceAt k (M j) (θ j) x Q ↔
        DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k (M j) x Q := fun j =>
    hB N k (M j) (θ j) (hTri j).nullMeasurableSet (hfin j) (hTri j).pos
      (fun K hK => (hTri j).integrableOn K hK (subset_univ K))
  have hB₀ : ∀ᵐ x ∂(H.restrict M₀), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      HasWeightedApproximateTangentSpaceAt k M₀ θ₀ x Q ↔
        DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k M₀ x Q :=
    hB N k M₀ θ₀ hM₀ hfin₀ (fun x hx => lt_of_lt_of_le one_pos (hθ₀1 x hx)) hθ₀int
  have hAj : ∀ j, ∀ᵐ x ∂(H.restrict (M j ∩ M₀)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k (M j ∩ M₀) x Q ↔
        DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k (M j) x Q := fun j =>
    hA N k (M j ∩ M₀) (M j) inter_subset_left ((hTri j).nullMeasurableSet.inter hM₀)
      (hTri j).nullMeasurableSet (hfin j)
  have hA₀ : ∀ j, ∀ᵐ x ∂(H.restrict (M j ∩ M₀)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k (M j ∩ M₀) x Q ↔
        DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.HasApproximateTangentSpaceAt k M₀ x Q := fun j =>
    hA N k (M j ∩ M₀) M₀ inter_subset_right ((hTri j).nullMeasurableSet.inter hM₀) hM₀ hfin₀
  have hTj : ∀ j, ∀ᵐ x ∂(H.restrict M₀), x ∈ M j → ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      HasWeightedApproximateTangentSpaceAt k (M j) (θ j) x Q →
        HasWeightedApproximateTangentSpaceAt k M₀ θ₀ x Q := by
    intro j
    have hjM : NullMeasurableSet (M j ∩ M₀) H := (hTri j).nullMeasurableSet.inter hM₀
    have h1 := (ae_restrict_iff'₀ (hTri j).nullMeasurableSet).1 (hBj j)
    have h2 := (ae_restrict_iff'₀ hjM).1 (hAj j)
    have h3 := (ae_restrict_iff'₀ hjM).1 (hA₀ j)
    have h4 := (ae_restrict_iff'₀ hM₀).1 hB₀
    rw [ae_restrict_iff'₀ hM₀]
    filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4 hx0 hxj Q hW
    exact (h4 hx0 Q).2 ((h3 ⟨hxj, hx0⟩ Q).1 ((h2 ⟨hxj, hx0⟩ Q).2 ((h1 hxj Q).1 hW)))
  have hOj : ∀ j, ∀ᵐ x ∂(H.restrict M₀), x ∈ M j → ∃ τ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt k (M j) (θ j) x (Submodule.span ℝ (range τ)) ∧
      (ξ j x = simpleNVector τ ∨ ξ j x = -simpleNVector τ) := fun j =>
    ae_restrict_of_ae ((ae_restrict_iff'₀ (hTri j).nullMeasurableSet).1 (hTri j).orients)
  have horients : ∀ᵐ x ∂(H.restrict M₀), ∃ τ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt k M₀ θ₀ x (Submodule.span ℝ (range τ)) ∧
      (ξ₀ x = simpleNVector τ ∨ ξ₀ x = -simpleNVector τ) := by
    have hTall := ae_all_iff.2 hTj
    have hOall := ae_all_iff.2 hOj
    have hmem : ∀ᵐ x ∂(H.restrict M₀), x ∈ M₀ := ae_restrict_mem₀ hM₀
    filter_upwards [hpt, hTall, hOall, hmem] with x hx hT hO hxM
    obtain ⟨hev, hlim⟩ := hx
    have hθx : θ₀ x ≠ 0 := (lt_of_lt_of_le one_pos (hθ₀1 x hxM)).ne'
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hev
    choose! τ hτon hτW hτξ using hO
    refine ⟨τ J, hτon J (hJ J le_rfl), hT J (hJ J le_rfl) _ (hτW J (hJ J le_rfl)), ?_⟩
    set s := simpleNVector (τ J) with hs
    have hmem' : ∀ᶠ j in atTop, ξ j x ∈ ({s, -s} : Set (NVector (EuclideanSpace ℝ (Fin N)) k)) := by
      filter_upwards [eventually_ge_atTop J] with j hj
      have hxj : x ∈ M j := hJ j hj
      have hspan : Submodule.span ℝ (range (τ J)) = Submodule.span ℝ (range (τ j)) :=
        HasWeightedApproximateTangentSpaceAt.unique hθx
          (hT J (hJ J le_rfl) _ (hτW J (hJ J le_rfl))) (hT j hxj _ (hτW j hxj))
      have hsign := hFrame N k (τ J) (τ j) (hτon J (hJ J le_rfl)) (hτon j hxj) hspan
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hτξ j hxj with h | h <;> rcases hsign with h' | h'
      · exact Or.inl (by rw [h, h'])
      · exact Or.inr (by rw [h, h'])
      · exact Or.inr (by rw [h, h'])
      · exact Or.inl (by rw [h, h']; ext α; simp [s])
    have hcl : IsClosed ({s, -s} : Set (NVector (EuclideanSpace ℝ (Fin N)) k)) := (Set.toFinite _).isClosed
    simpa using hcl.mem_of_tendsto hlim hmem'
  have hcr : CountablyRectifiable k M₀ := by
    have hZ : H (M₀ \ ⋃ j, M j) = 0 := by
      have h : ∀ᵐ x ∂(H.restrict M₀), x ∈ ⋃ j, M j := by
        filter_upwards [hpt] with x hx
        obtain ⟨j, hj⟩ := hx.1.exists
        exact mem_iUnion.2 ⟨j, hj⟩
      rw [ae_restrict_iff'₀ hM₀, ae_iff] at h
      refine measure_mono_null (fun x hx => ?_) h
      simp only [Set.mem_ofPred_eq, not_imp]
      exact ⟨hx.1, hx.2⟩
    let S : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun i => Nat.casesOn i (M₀ \ ⋃ j, M j) (fun j => M j)
    have hS : ∀ i, CountablyRectifiable k (S i) := by
      intro i
      cases i with
      | zero => exact DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.countablyRectifiable_of_measure_zero hZ
      | succ j => exact (hTri j).countablyRectifiable
    refine (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.countablyRectifiable_iUnion S hS).mono fun x hx => ?_
    by_cases h : x ∈ ⋃ j, M j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j + 1, hj⟩
    · exact mem_iUnion.2 ⟨0, ⟨hx, h⟩⟩
  have hmeas : AEStronglyMeasurable ξ₀ (H.restrict M₀) := by
    have : TopologicalSpace.PseudoMetrizableSpace (NVector (EuclideanSpace ℝ (Fin N)) k) :=
      ⟨⟨inferInstance, rfl, @EMetric.instIsCountablyGeneratedUniformity (NVector (EuclideanSpace ℝ (Fin N)) k) _⟩⟩
    have hg : ∀ j, AEStronglyMeasurable ((M j).indicator (ξ j)) (H.restrict M₀) := fun j =>
      ((aestronglyMeasurable_indicator_iff₀ (hTri j).nullMeasurableSet).2
        (hTri j).aestronglyMeasurable).restrict
    refine aestronglyMeasurable_of_tendsto_ae atTop hg ?_
    filter_upwards [hpt] with x hx
    refine hx.2.congr' ?_
    filter_upwards [hx.1] with j hj
    rw [indicator_of_mem hj]
  exact { subset := subset_univ _, nullMeasurableSet := hM₀, countablyRectifiable := hcr,
          pos := fun x hx => lt_of_lt_of_le one_pos (hθ₀1 x hx),
          integrableOn := fun K hK _ => hθ₀int K hK,
          aestronglyMeasurable := hmeas, orients := horients }
theorem exists_isRectifiableTriple_limit_of_summable_density_diff : ∀ (N k : ℕ) (M : ℕ → Set (EuclideanSpace ℝ (Fin N))) (θ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k), (∀ p, IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin N))) k (M p) (θ p) (ξ p)) → (∀ p, ∀ x ∈ M p, ∃ m : ℕ, θ p x = m) → (∑' p, ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate ((M (p + 1)).indicator (fun y => θ (p + 1) y • ξ (p + 1) y) x - (M p).indicator (fun y => θ p y • ξ p y) x) γ) ^ 2)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) ≠ ∞ → ∃ (M₀ : Set (EuclideanSpace ℝ (Fin N))) (θ₀ : EuclideanSpace ℝ (Fin N) → ℝ) (ξ₀ : EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k), IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin N))) k M₀ θ₀ ξ₀ ∧ (∀ x ∈ M₀, ∃ m : ℕ, θ₀ x = m) ∧ ∀ ω : EuclideanSpace ℝ (Fin N) → Covector (EuclideanSpace ℝ (Fin N)) k, Continuous ω → HasCompactSupport ω → Tendsto (fun p => rectifiableCurrentIntegral k (M p) (θ p) (ξ p) ω) atTop (𝓝 (rectifiableCurrentIntegral k M₀ θ₀ ξ₀ ω)) := by
  have hC2 := ae_tendsto_of_summable_lintegral
  have hOrient := DifferentialGeometry.Analysis.GeometricMeasure.Currents.isRectifiableTriple_of_eventually_mem
  have hPair := DifferentialGeometry.Analysis.GeometricMeasure.Currents.nVector_pairing_expansion
  have hTau := DifferentialGeometry.Analysis.GeometricMeasure.Currents.integrableOn_rectifiableCurrentIntegral
  intro N k M θ ξ hTri hNat hsum
  set H : Measure (EuclideanSpace ℝ (Fin N)) := (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) with hH
  have hθ1 : ∀ p, ∀ x ∈ M p, 1 ≤ θ p x := by
    intro p x hx
    obtain ⟨m, hm⟩ := hNat p x hx
    have hpos := (hTri p).pos x hx
    rw [hm] at hpos ⊢
    have : m ≠ 0 := by rintro rfl; simp at hpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set κ : ℕ → EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k :=
    fun p => (M p).indicator (fun y => θ p y • ξ p y) with hκ
  set c : NVector (EuclideanSpace ℝ (Fin N)) k → EuclideanSpace ℝ (IncreasingMultiIndex k N) :=
    fun w => WithLp.toLp 2 (fun γ => euclideanNVectorCoordinate w γ) with hc
  set f : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (IncreasingMultiIndex k N) := fun p x => c (κ p x) with hf
  have hnormc : ∀ w : NVector (EuclideanSpace ℝ (Fin N)) k,
      ‖c w‖ₑ = ENNReal.ofReal
        (Real.sqrt (∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate w γ) ^ 2)) := by
    intro w
    rw [← ofReal_norm, EuclideanSpace.norm_eq]
    simp [hc, Real.norm_eq_abs, sq_abs]
  have hcsub : ∀ w w' : NVector (EuclideanSpace ℝ (Fin N)) k, c (w - w') = c w - c w' := by
    intro w w'
    ext γ
    simp [hc, euclideanNVectorCoordinate]
  have hcoord : ∀ p (γ : IncreasingMultiIndex k N),
      AEStronglyMeasurable (fun x => euclideanNVectorCoordinate (κ p x) γ) H := by
    intro p γ
    have heq : (fun x => euclideanNVectorCoordinate (κ p x) γ) =
        (M p).indicator
          (fun x => θ p x * ξ p x (wedgeCovectors k (fun j => EuclideanSpace.proj (γ j)))) := by
      funext x
      by_cases hx : x ∈ M p
      · simp [hκ, hx, euclideanNVectorCoordinate]
      · simp [hκ, hx, euclideanNVectorCoordinate]
    rw [heq, aestronglyMeasurable_indicator_iff₀ (hTri p).nullMeasurableSet]
    have hU : (⋃ n : ℕ, M p ∩ closedBall (0 : EuclideanSpace ℝ (Fin N)) n) = M p := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨n, hx, -⟩
        exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
        exact ⟨n, hx, hn⟩
    rw [← hU, aestronglyMeasurable_iUnion_iff]
    intro n
    exact ((hTau N k univ (M p) (θ p) (ξ p) (hTri p)).1 _ _ (isCompact_closedBall 0 n)
      (subset_univ _)).aestronglyMeasurable
  have hfmeas : ∀ p, AEStronglyMeasurable (f p) H := by
    intro p
    have hpi : AEStronglyMeasurable
        (fun x => (fun γ => euclideanNVectorCoordinate (κ p x) γ : IncreasingMultiIndex k N → ℝ)) H :=
      (aemeasurable_pi_iff.2 fun γ => (hcoord p γ).aemeasurable).aestronglyMeasurable
    exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hpi
  have hsum' : (∑' p, ∫⁻ x, ‖f (p + 1) x - f p x‖ₑ ∂H) ≠ ∞ := by
    convert hsum using 4 with p x
    simp only [hf, ← hcsub, hnormc]
    rfl
  obtain ⟨g, hgmeas, hgae, hgL1⟩ :=
    hC2 (EuclideanSpace ℝ (Fin N)) H (EuclideanSpace ℝ (IncreasingMultiIndex k N)) f hfmeas hsum'
  have hunitfact : ∀ τ : Fin k → EuclideanSpace ℝ (Fin N), Orthonormal ℝ τ →
      ∑ γ : IncreasingMultiIndex k N, (euclideanNVectorCoordinate (simpleNVector τ) γ) ^ 2 = 1 := by
    intro τ hτ
    set α₀ : Covector (EuclideanSpace ℝ (Fin N)) k := wedgeCovectors k (fun i => innerSL ℝ (τ i)) with hα₀
    have h1 : simpleNVector τ α₀ = 1 := by
      rw [simpleNVector_apply, hα₀, wedgeCovectors_apply_det]
      have : (Matrix.of fun i j => (innerSL ℝ (τ i)) (τ j)) = 1 := by
        ext i j
        rw [Matrix.of_apply, innerSL_apply_apply, Matrix.one_apply]
        exact orthonormal_iff_ite.mp hτ i j
      rw [this, Matrix.det_one]
    have h2 : ∀ γ : IncreasingMultiIndex k N, euclideanCovectorCoordinate α₀ γ =
        euclideanNVectorCoordinate (simpleNVector τ) γ := by
      intro γ
      simp only [euclideanCovectorCoordinate, euclideanNVectorCoordinate, simpleNVector_apply, hα₀]
      rw [wedgeCovectors_apply_det, wedgeCovectors_apply_det, ← Matrix.det_transpose]
      congr 1
      ext i j
      simp [Matrix.transpose_apply, EuclideanSpace.inner_single_right]
    have h3 := hPair N k (simpleNVector τ) α₀
    rw [h1] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [h2, sq]
    rfl
  have hunit : ∀ p, ∀ᵐ x ∂H, ‖f p x‖ = (M p).indicator (θ p) x := by
    intro p
    have hor := (hTri p).orients
    rw [ae_restrict_iff'₀ (hTri p).nullMeasurableSet] at hor
    filter_upwards [hor] with x hx
    by_cases hxM : x ∈ M p
    · obtain ⟨τ, hτ, -, hξ⟩ := hx hxM
      rw [indicator_of_mem hxM]
      have hθpos := (hTri p).pos x hxM
      have hfx : f p x = θ p x • c (ξ p x) := by
        ext γ
        simp [hf, hc, hκ, hxM, euclideanNVectorCoordinate]
      rw [hfx, norm_smul, Real.norm_eq_abs, abs_of_pos hθpos]
      have hc1 : ‖c (ξ p x)‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hs : ∑ γ : IncreasingMultiIndex k N, ‖(c (ξ p x)) γ‖ ^ 2 = 1 := by
          rw [← hunitfact τ hτ]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rcases hξ with h | h
          · simp [hc, h, Real.norm_eq_abs, sq_abs]
          · simp [hc, h, Real.norm_eq_abs, sq_abs, euclideanNVectorCoordinate]
        rw [hs, Real.sqrt_one]
      rw [hc1, mul_one]
    · rw [indicator_of_notMem hxM]
      have : κ p x = 0 := by simp [hκ, hxM]
      simp [hf, this, hc, euclideanNVectorCoordinate]
      rfl
  have hnatlim : ∀ᵐ x ∂H, ∃ m : ℕ, ‖g x‖ = m ∧ ∀ᶠ p in atTop, (M p).indicator (θ p) x = m := by
    filter_upwards [hgae, ae_all_iff.2 hunit] with x hx hu
    have hnat : ∀ p, ∃ n : ℕ, (M p).indicator (θ p) x = n := by
      intro p
      by_cases hxM : x ∈ M p
      · rw [indicator_of_mem hxM]
        exact hNat p x hxM
      · exact ⟨0, by simp [indicator_of_notMem hxM]⟩
    choose n hn using hnat
    have hlim : Tendsto (fun p => (n p : ℝ)) atTop (𝓝 ‖g x‖) := by
      refine hx.norm.congr fun p => ?_
      rw [hu p, hn p]
    obtain ⟨P, hP⟩ := (Metric.tendsto_atTop.1 hlim) (1 / 2) (by norm_num)
    have hconst : ∀ p ≥ P, n p = n P := by
      intro p hp
      have h1 := hP p hp
      have h2 := hP P le_rfl
      rw [Real.dist_eq] at h1 h2
      have hlt : |(n p : ℝ) - n P| < 1 := by
        have := abs_sub_le (n p : ℝ) ‖g x‖ (n P)
        rw [abs_sub_comm ‖g x‖ (n P : ℝ)] at this
        linarith
      have hlt' : |((n p : ℤ) - n P : ℤ)| < 1 := by exact_mod_cast hlt
      have : ((n p : ℤ) - n P : ℤ) = 0 := Int.abs_lt_one_iff.mp hlt'
      omega
    refine ⟨n P, ?_, ?_⟩
    · refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      exact eventually_atTop.2 ⟨P, fun p hp => by
        change (n P : ℝ) = n p
        rw [hconst p hp]⟩
    · exact eventually_atTop.2 ⟨P, fun p hp => by rw [hn p, hconst p hp]⟩
  set θ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => ((Nat.floor (‖g x‖ + 1 / 2) : ℕ) : ℝ) with hθ₀
  set M₀ : Set (EuclideanSpace ℝ (Fin N)) := {x | 1 ≤ θ₀ x} with hM₀
  set e : IncreasingMultiIndex k N → NVector (EuclideanSpace ℝ (Fin N)) k :=
    fun γ => simpleNVector (fun j => EuclideanSpace.single (γ j) (1 : ℝ)) with he
  set L : EuclideanSpace ℝ (IncreasingMultiIndex k N) → NVector (EuclideanSpace ℝ (Fin N)) k :=
    fun a => ∑ γ, a γ • e γ with hL
  set ξ₀ : EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k := fun x => (θ₀ x)⁻¹ • L (g x) with hξ₀
  have hLc : ∀ w : NVector (EuclideanSpace ℝ (Fin N)) k, L (c w) = w := by
    intro w
    ext α
    have h := hPair N k w α
    rw [h]
    simp only [hL, hc, he, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, simpleNVector_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [euclideanCovectorCoordinate]
    rw [mul_comm]
    rfl
  have hθ₀g : ∀ᵐ x ∂H, θ₀ x = ‖g x‖ := by
    filter_upwards [hnatlim] with x hx
    obtain ⟨m, hm, -⟩ := hx
    simp only [hθ₀, hm]
    have : Nat.floor ((m : ℝ) + 1 / 2) = m := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> norm_num
    rw [this]
  have hfloor : Measurable (fun t : ℝ => ((Nat.floor t : ℕ) : ℝ)) := by
    have hm : Monotone (fun t : ℝ => ((Nat.floor t : ℕ) : ℝ)) := fun a b hab => by
      change ((Nat.floor a : ℕ) : ℝ) ≤ ((Nat.floor b : ℕ) : ℝ)
      exact_mod_cast Nat.floor_mono hab
    exact hm.measurable
  have hθ₀meas : AEMeasurable θ₀ H :=
    hfloor.comp_aemeasurable (hgmeas.norm.aemeasurable.add_const _)
  have hM₀meas : NullMeasurableSet M₀ H :=
    hθ₀meas.nullMeasurableSet_preimage measurableSet_Ici
  have hθ₀1 : ∀ x ∈ M₀, 1 ≤ θ₀ x := fun x hx => hx
  have hθ₀int : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → IntegrableOn θ₀ (M₀ ∩ K) H := by
    intro K hK
    obtain ⟨p, hp⟩ : ∃ p, ∫⁻ x, ‖f p x - g x‖ₑ ∂H < ∞ := by
      obtain ⟨p, hp⟩ := (hgL1.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).exists
      exact ⟨p, hp.trans ENNReal.one_lt_top⟩
    have hfpK : ∫⁻ x in K, ‖f p x‖ₑ ∂H < ∞ := by
      have hint : IntegrableOn (θ p) (M p ∩ K) H := (hTri p).integrableOn K hK (subset_univ K)
      have hae : ∀ᵐ x ∂(H.restrict K), ‖f p x‖ₑ = (M p).indicator (fun y => ‖θ p y‖ₑ) x := by
        filter_upwards [ae_restrict_of_ae (hunit p)] with x hx
        rw [← ofReal_norm, hx, ← enorm_indicator_eq_indicator_enorm, ← ofReal_norm]
        congr 1
        rw [Real.norm_eq_abs, abs_of_nonneg]
        by_cases hxM : x ∈ M p
        · rw [indicator_of_mem hxM]
          exact ((hTri p).pos x hxM).le
        · rw [indicator_of_notMem hxM]
      rw [lintegral_congr_ae hae, lintegral_indicator₀
        ((hTri p).nullMeasurableSet.mono Measure.restrict_le_self),
        Measure.restrict_restrict₀ ((hTri p).nullMeasurableSet.mono Measure.restrict_le_self)]
      exact hint.hasFiniteIntegral
    have hθ₀ae : ∀ᵐ x ∂(H.restrict (M₀ ∩ K)), ‖θ₀ x‖ₑ ≤ ‖g x‖ₑ := by
      filter_upwards [ae_restrict_of_ae hθ₀g] with x hx
      rw [hx]
      simp
    refine ⟨hθ₀meas.aestronglyMeasurable.restrict, ?_⟩
    calc ∫⁻ x in M₀ ∩ K, ‖θ₀ x‖ₑ ∂H ≤ ∫⁻ x in M₀ ∩ K, ‖g x‖ₑ ∂H := lintegral_mono_ae hθ₀ae
      _ ≤ ∫⁻ x in K, ‖g x‖ₑ ∂H := lintegral_mono_set inter_subset_right
      _ ≤ ∫⁻ x in K, (‖f p x‖ₑ + ‖f p x - g x‖ₑ) ∂H := lintegral_mono fun x => by
            calc ‖g x‖ₑ = ‖f p x - (f p x - g x)‖ₑ := by rw [sub_sub_cancel]
              _ ≤ ‖f p x‖ₑ + ‖f p x - g x‖ₑ := enorm_sub_le
      _ = ∫⁻ x in K, ‖f p x‖ₑ ∂H + ∫⁻ x in K, ‖f p x - g x‖ₑ ∂H :=
            lintegral_add_left' (hfmeas p).enorm.restrict _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hfpK, (setLIntegral_le_lintegral _ _).trans_lt hp⟩
  have hLcont : Continuous L := by
    have : ContinuousAdd (NVector (EuclideanSpace ℝ (Fin N)) k) :=
      ⟨(inferInstance : IsTopologicalAddGroup (NVector (EuclideanSpace ℝ (Fin N)) k)).continuous_add⟩
    simp only [hL]
    fun_prop
  have hpt : ∀ᵐ x ∂(H.restrict M₀), (∀ᶠ p in atTop, x ∈ M p) ∧
      Tendsto (fun p => ξ p x) atTop (𝓝 (ξ₀ x)) := by
    have hmem : ∀ᵐ x ∂(H.restrict M₀), x ∈ M₀ := ae_restrict_mem₀ hM₀meas
    filter_upwards [hmem, ae_restrict_of_ae hnatlim, ae_restrict_of_ae hgae,
      ae_restrict_of_ae hθ₀g] with x hxM₀ hnx hgx hθx
    obtain ⟨m, hm, hev⟩ := hnx
    have hθ₀m : θ₀ x = m := by rw [hθx, hm]
    have hm1 : (1 : ℝ) ≤ m := hθ₀m ▸ hxM₀
    have hev' : ∀ᶠ p in atTop, x ∈ M p ∧ θ p x = θ₀ x := by
      filter_upwards [hev] with p hp
      have hne : (M p).indicator (θ p) x ≠ 0 := by
        rw [hp]
        exact (lt_of_lt_of_le one_pos hm1).ne'
      have hxp : x ∈ M p := by
        by_contra h
        exact hne (indicator_of_notMem h _)
      exact ⟨hxp, by rw [← indicator_of_mem hxp (θ p), hp, hθ₀m]⟩
    refine ⟨hev'.mono fun p hp => hp.1, ?_⟩
    have hθ₀ne : θ₀ x ≠ 0 := by
      rw [hθ₀m]
      exact (lt_of_lt_of_le one_pos hm1).ne'
    have hconv : Tendsto (fun p => (θ₀ x)⁻¹ • L (f p x)) atTop (𝓝 ((θ₀ x)⁻¹ • L (g x))) :=
      ((hLcont.tendsto _).comp hgx).const_smul _
    refine hconv.congr' ?_
    filter_upwards [hev'] with p hp
    have hκx : κ p x = θ₀ x • ξ p x := by
      simp only [hκ, indicator_of_mem hp.1, hp.2]
    change (θ₀ x)⁻¹ • L (c (κ p x)) = ξ p x
    rw [hLc, hκx, smul_smul, inv_mul_cancel₀ hθ₀ne, one_smul]
  have hTri₀ : IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin N))) k M₀ θ₀ ξ₀ :=
    hOrient N k M θ ξ M₀ θ₀ ξ₀ hTri hθ1 hM₀meas hθ₀1 hθ₀int hpt
  refine ⟨M₀, θ₀, ξ₀, hTri₀, fun x _ => ⟨_, rfl⟩, fun ω hωc hωs => ?_⟩
  have hint : ∀ p, IntegrableOn (fun x => θ p x * ξ p x (ω x)) (M p) H := fun p =>
    (hTau N k univ (M p) (θ p) (ξ p) (hTri p)).2 ω hωc hωs (subset_univ _)
  have hint₀ : IntegrableOn (fun x => θ₀ x * ξ₀ x (ω x)) M₀ H :=
    (hTau N k univ M₀ θ₀ ξ₀ hTri₀).2 ω hωc hωs (subset_univ _)
  have hωnorm : Continuous fun x => euclideanCovectorNorm (ω x) := by
    unfold euclideanCovectorNorm
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun I _ => ?_)
    split_ifs
    · exact ((continuous_eval_const _).comp hωc).pow 2
    · exact continuous_const
  have hsupp : HasCompactSupport (fun x => euclideanCovectorNorm (ω x)) := by
    refine hωs.mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h
    apply hx
    rw [h]
    exact euclideanCovectorNorm_zero N k
  obtain ⟨C₀, hC₀⟩ := hωnorm.bddAbove_range_of_hasCompactSupport hsupp
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCb : ∀ x, euclideanCovectorNorm (ω x) ≤ C := fun x =>
    (hC₀ ⟨x, rfl⟩).trans (le_max_left _ _)
  have hκapp : ∀ p x, κ p x (ω x) = (M p).indicator (fun y => θ p y * ξ p y (ω y)) x := by
    intro p x
    by_cases hx : x ∈ M p
    · simp [hκ, hx]
    · simp [hκ, hx]
  set κ₀ : EuclideanSpace ℝ (Fin N) → NVector (EuclideanSpace ℝ (Fin N)) k := M₀.indicator (fun y => θ₀ y • ξ₀ y) with hκ₀
  have hκ₀app : ∀ x, κ₀ x (ω x) = M₀.indicator (fun y => θ₀ y * ξ₀ y (ω y)) x := by
    intro x
    by_cases hx : x ∈ M₀
    · simp [hκ₀, hx]
    · simp [hκ₀, hx]
  have htau : ∀ p, rectifiableCurrentIntegral k (M p) (θ p) (ξ p) ω = ∫ x, κ p x (ω x) ∂H := by
    intro p
    simp_rw [hκapp]
    rw [integral_indicator₀ (hTri p).nullMeasurableSet]
    rfl
  have htau₀ : rectifiableCurrentIntegral k M₀ θ₀ ξ₀ ω = ∫ x, κ₀ x (ω x) ∂H := by
    simp_rw [hκ₀app]
    rw [integral_indicator₀ hM₀meas]
    rfl
  have hintp : ∀ p, Integrable (fun x => κ p x (ω x)) H := by
    intro p
    simp_rw [hκapp]
    exact (hint p).integrable_indicator₀ (hTri p).nullMeasurableSet
  have hint₀' : Integrable (fun x => κ₀ x (ω x)) H := by
    simp_rw [hκ₀app]
    exact hint₀.integrable_indicator₀ hM₀meas
  have hκ₀L : ∀ᵐ x ∂H, κ₀ x = L (g x) := by
    filter_upwards [hθ₀g] with x hx
    by_cases hxM : x ∈ M₀
    · have hne : θ₀ x ≠ 0 := (lt_of_lt_of_le one_pos (show (1 : ℝ) ≤ θ₀ x from hxM)).ne'
      simp only [hκ₀, indicator_of_mem hxM, hξ₀, smul_smul, mul_inv_cancel₀ hne, one_smul]
    · have hlt : θ₀ x < 1 := not_le.mp hxM
      have h0 : θ₀ x = 0 := by
        have hfl : Nat.floor (‖g x‖ + 1 / 2) < 1 := by
          have : ((Nat.floor (‖g x‖ + 1 / 2) : ℕ) : ℝ) < 1 := hlt
          exact_mod_cast this
        simp only [hθ₀, Nat.lt_one_iff.mp hfl, Nat.cast_zero]
      have hg0 : g x = 0 := by
        rw [h0] at hx
        exact norm_eq_zero.mp hx.symm
      simp only [hκ₀, indicator_of_notMem hxM, hg0, hL]
      simp
  have hLsub : ∀ a b : EuclideanSpace ℝ (IncreasingMultiIndex k N), L (a - b) = L a - L b := by
    intro a b
    ext α
    simp [hL, sub_mul, Finset.sum_sub_distrib]
  have hLbound : ∀ (a : EuclideanSpace ℝ (IncreasingMultiIndex k N)) (α : Covector (EuclideanSpace ℝ (Fin N)) k),
      |L a α| ≤ (Fintype.card (IncreasingMultiIndex k N) : ℝ) * ‖a‖ * euclideanCovectorNorm α := by
    intro a α
    have hexp : L a α = ∑ γ, a γ * euclideanCovectorCoordinate α γ := by
      simp [hL, he, euclideanCovectorCoordinate]
    rw [hexp]
    calc |∑ γ, a γ * euclideanCovectorCoordinate α γ|
        ≤ ∑ γ, |a γ * euclideanCovectorCoordinate α γ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _γ : IncreasingMultiIndex k N, ‖a‖ * euclideanCovectorNorm α := by
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a γ)
            (abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm N k α γ) (abs_nonneg _) (norm_nonneg _)
      _ = (Fintype.card (IncreasingMultiIndex k N) : ℝ) * ‖a‖ * euclideanCovectorNorm α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  set m : ℝ := (Fintype.card (IncreasingMultiIndex k N) : ℝ) with hm
  have hL1 : Tendsto (fun p => ∫⁻ x, ‖κ p x (ω x) - κ₀ x (ω x)‖ₑ ∂H) atTop (𝓝 0) := by
    have hb : ∀ p, ∫⁻ x, ‖κ p x (ω x) - κ₀ x (ω x)‖ₑ ∂H ≤
        ENNReal.ofReal (m * C) * ∫⁻ x, ‖f p x - g x‖ₑ ∂H := by
      intro p
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hκ₀L] with x hx
      have hdiff : κ p x (ω x) - κ₀ x (ω x) = L (f p x - g x) (ω x) := by
        rw [hx, hLsub]
        change κ p x (ω x) - L (g x) (ω x) = (L (c (κ p x)) - L (g x)) (ω x)
        rw [hLc]
        rfl
      rw [hdiff, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs]
      calc |L (f p x - g x) (ω x)| ≤ m * ‖f p x - g x‖ * euclideanCovectorNorm (ω x) :=
            hLbound _ _
        _ ≤ m * ‖f p x - g x‖ * C := by
            gcongr
            exact hCb x
        _ = m * C * ‖f p x - g x‖ := by ring
    have hlim : Tendsto (fun p => ENNReal.ofReal (m * C) * ∫⁻ x, ‖f p x - g x‖ₑ ∂H) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hgL1 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun p => bot_le) hb
  rw [htau₀]
  simp_rw [htau]
  exact tendsto_integral_of_L1 _ hint₀'.aestronglyMeasurable (Eventually.of_forall hintp) hL1
theorem isIntegerMultiplicity_of_tendsto_mass : ∀ (N k : ℕ) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k) (Tj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ ε : ℝ≥0∞, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j → ∀ D : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k, (∀ ω, D ω = T ω - Tj j ω) → D.mass < ε) → IsIntegerMultiplicity T := by
  intro N k T Tj hIM hconv
  choose M θ ξ hMθξ hnat hTj using hIM
  let sub : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k →
      CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k :=
    fun A B => ⟨A.toAlgebraicCurrent - B.toAlgebraicCurrent, fun ωs h => by
      simpa using (A.continuous' ωs h).sub (B.continuous' ωs h)⟩
  have hneg : ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin N))) k,
      ω ∈ massAdmissibleOn univ k univ → -ω ∈ massAdmissibleOn univ k univ := fun ω hω =>
    ⟨subset_univ _, fun x => by simpa using hω.2 x⟩
  have hmass : ∀ D E₁ E₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k,
      (∀ ω, D ω = E₁ ω - E₂ ω) → D.mass ≤ E₁.mass + E₂.mass := by
    intro D E₁ E₂ hD
    refine sSup_le ?_
    rintro _ ⟨ω, hω, rfl⟩
    calc ENNReal.ofReal (D ω) = ENNReal.ofReal (E₁ ω + E₂ (-ω)) := by
          rw [hD, sub_eq_add_neg, map_neg E₂.toAlgebraicCurrent ω]
      _ ≤ ENNReal.ofReal (E₁ ω) + ENNReal.ofReal (E₂ (-ω)) := ENNReal.ofReal_add_le
      _ ≤ E₁.mass + E₂.mass := add_le_add (E₁.le_massOn hω) (E₂.le_massOn (hneg ω hω))
  obtain ⟨φ, hφ, hφm⟩ := extraction_forall_of_eventually fun p : ℕ =>
    (show ∀ᶠ j in atTop, ∀ D : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin N))) k,
        (∀ ω, D ω = T ω - Tj j ω) → D.mass < (2⁻¹ : ℝ≥0∞) ^ p from
      eventually_atTop.2 (hconv _ (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) p)))
  have hD : ∀ p, (sub (Tj (φ (p + 1))) (Tj (φ p))).mass ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ p := by
    intro p
    calc (sub (Tj (φ (p + 1))) (Tj (φ p))).mass
        ≤ (sub T (Tj (φ p))).mass + (sub T (Tj (φ (p + 1)))).mass :=
          hmass _ _ _ fun ω => by
            change Tj (φ (p + 1)) ω - Tj (φ p) ω = (T ω - Tj (φ p) ω) - (T ω - Tj (φ (p + 1)) ω)
            ring
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ p + (2⁻¹ : ℝ≥0∞) ^ p :=
          add_le_add (hφm p (sub T (Tj (φ p))) fun _ => rfl).le
            ((hφm (p + 1) (sub T (Tj (φ (p + 1)))) fun _ => rfl).le.trans
              (pow_le_pow_right_of_le_one' (by norm_num) p.le_succ))
      _ = 2 * (2⁻¹ : ℝ≥0∞) ^ p := (two_mul _).symm
  have hrep : ∀ j (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin N))) k),
      Integrable (fun x => (M j).indicator (fun y => θ j y • ξ j y) x
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin N)) k) x)) (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) ∧
      Tj j ω = ∫ x, (M j).indicator (fun y => θ j y • ξ j y) x
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin N)) k) x) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) := by
    intro j ω
    have hκ : (fun x => (M j).indicator (fun y => θ j y • ξ j y) x
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin N)) k) x)) =
        (M j).indicator (fun x => θ j x * ξ j x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin N)) k) x)) := by
      funext x
      by_cases hx : x ∈ M j <;> simp [hx]
    rw [hκ, integral_indicator₀ (hMθξ j).nullMeasurableSet, hTj j ω]
    exact ⟨((DifferentialGeometry.Analysis.GeometricMeasure.Currents.integrableOn_rectifiableCurrentIntegral N k univ (M j) (θ j) (ξ j) (hMθξ j)).2 _
      (ContDiff.continuous ω.2.1.1) ω.2.1.2 (subset_univ _)).integrable_indicator₀
        (hMθξ j).nullMeasurableSet, rfl⟩
  have hrepD : ∀ p, IsMeasureRepresentation (sub (Tj (φ (p + 1))) (Tj (φ p)))
      (μHE[k] : Measure (EuclideanSpace ℝ (Fin N))) fun x =>
        (M (φ (p + 1))).indicator (fun y => θ (φ (p + 1)) y • ξ (φ (p + 1)) y) x -
          (M (φ p)).indicator (fun y => θ (φ p) y • ξ (φ p) y) x := by
    intro p ω
    obtain ⟨h₁, e₁⟩ := hrep (φ (p + 1)) ω
    obtain ⟨h₂, e₂⟩ := hrep (φ p) ω
    exact ⟨h₁.sub h₂, (congrArg₂ (· - ·) e₁ e₂).trans (integral_sub h₁ h₂).symm⟩
  have hsum : (∑' p, ∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ γ : IncreasingMultiIndex k N,
      (euclideanNVectorCoordinate ((M (φ (p + 1))).indicator
        (fun y => θ (φ (p + 1)) y • ξ (φ (p + 1)) y) x -
          (M (φ p)).indicator (fun y => θ (φ p) y • ξ (φ p) y) x) γ) ^ 2))
      ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin N)))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun p =>
      (lintegral_coordNorm_le_mass N k _ _ _ (hrepD p)).trans (hD p))
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    norm_num
  obtain ⟨M₀, θ₀, ξ₀, hT₀, hnat₀, hlim⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isRectifiableTriple_limit_of_summable_density_diff N k
    (fun p => M (φ p)) (fun p => θ (φ p)) (fun p => ξ (φ p)) (fun p => hMθξ (φ p))
    (fun p => hnat (φ p)) hsum
  have hsmul : ∀ (a : ℝ) (α : Covector (EuclideanSpace ℝ (Fin N)) k),
      euclideanCovectorNorm (a • α) = |a| * euclideanCovectorNorm α := by
    intro a α
    simp only [euclideanCovectorNorm]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg a), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> simp [mul_pow]
  have hweak : ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin N))) k,
      Tendsto (fun j => Tj j ω) atTop (𝓝 (T ω)) := by
    intro ω
    have hcont : Continuous fun x =>
        euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin N)) k) x) := by
      simp only [euclideanCovectorNorm]
      refine (continuous_finsetSum _ fun I _ => ?_).sqrt
      by_cases hI : StrictMono I <;> simp only [hI, ↓reduceIte]
      · exact ((continuous_eval_const _).comp (ContDiff.continuous ω.2.1.1)).pow 2
      · exact continuous_const
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support
      (ω.2.1.2.mono fun x hx h0 => hx (by simp [h0]))
    have hc : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
    have hadm : (max C 1)⁻¹ • ω ∈ massAdmissibleOn univ k univ := by
      refine ⟨subset_univ _, fun x => ?_⟩
      change euclideanCovectorNorm ((max C 1)⁻¹ • (ω : EuclideanForm (EuclideanSpace ℝ (Fin N)) k) x) ≤ 1
      rw [hsmul, abs_of_pos (inv_pos.2 hc), inv_mul_le_one₀ hc]
      exact (Real.le_norm_self _).trans ((hC x).trans (le_max_left C 1))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := hconv (ENNReal.ofReal ((max C 1)⁻¹ * ε))
      (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hc) hε))
    refine ⟨J, fun j hj => ?_⟩
    have hm := hJ j hj (sub T (Tj j)) fun _ => rfl
    have h₁ := ((sub T (Tj j)).le_massOn hadm).trans_lt hm
    have h₂ := ((sub T (Tj j)).le_massOn (hneg _ hadm)).trans_lt hm
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 hc) hε)] at h₁ h₂
    change T ((max C 1)⁻¹ • ω) - Tj j ((max C 1)⁻¹ • ω) < _ at h₁
    change T (-((max C 1)⁻¹ • ω)) - Tj j (-((max C 1)⁻¹ • ω)) < _ at h₂
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub] at h₁
    rw [map_neg T.toAlgebraicCurrent, map_neg (Tj j).toAlgebraicCurrent, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, neg_sub_neg, ← mul_sub] at h₂
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨lt_of_mul_lt_mul_left h₂ (inv_nonneg.2 hc.le),
      lt_of_mul_lt_mul_left h₁ (inv_nonneg.2 hc.le)⟩
  refine ⟨M₀, θ₀, ξ₀, hT₀, hnat₀, fun ω => tendsto_nhds_unique
    ((hweak ω).comp hφ.tendsto_atTop) ?_⟩
  exact (hlim _ (ContDiff.continuous ω.2.1.1) ω.2.1.2).congr fun p => (hTj (φ p) ω).symm

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
