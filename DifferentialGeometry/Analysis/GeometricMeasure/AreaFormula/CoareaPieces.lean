/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Regular
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Critical
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Domain
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Gram
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic

@[expose] public section

open Filter Function MeasureTheory Module Set Metric
open scoped CompactlySupported ENNReal NNReal Topology
open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

theorem ae_zero_density_off_set
    (Q n : ℕ) (W S : Set (EuclideanSpace ℝ (Fin Q))) (g : EuclideanSpace ℝ (Fin Q) → ℝ≥0∞)
    (hW : IsOpen W) (hS : NullMeasurableSet S (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hfin : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ W →
      ∫⁻ x in S ∩ K, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) < ∞) :
    ∀ᵐ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))), y ∈ W → y ∉ S →
      Tendsto (fun rho : ℝ ↦
        (∫⁻ x in S ∩ closedBall y rho, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) /
          ENNReal.ofReal (rho ^ n)) (𝓝[>] 0) (nhds 0) := by
  set mu : Measure (EuclideanSpace ℝ (Fin Q)) := μHE[n] with hmu
  set nu : Measure (EuclideanSpace ℝ (Fin Q)) := (mu.restrict S).withDensity g with hnu
  have hnuB : ∀ B : Set (EuclideanSpace ℝ (Fin Q)), MeasurableSet B →
      nu B = ∫⁻ x in S ∩ B, g x ∂mu := by
    intro B hB
    rw [hnu, withDensity_apply _ hB, Measure.restrict_restrict hB, inter_comm B S]
  set A : Set (EuclideanSpace ℝ (Fin Q)) := toMeasurable mu S
  have hAm : MeasurableSet A := measurableSet_toMeasurable mu S
  have hnuA : nu Aᶜ = 0 := by
    rw [hnuB _ hAm.compl,
      (disjoint_compl_right_iff_subset.mpr (subset_toMeasurable mu S)).inter_eq,
      Measure.restrict_empty, lintegral_zero_measure]
  have hdiam : ∀ (c : EuclideanSpace ℝ (Fin Q)) (s : ℝ),
      ediam (closedBall c s) ≤ ENNReal.ofReal (2 * s) :=
    fun c s ↦ ediam_le_of_forall_dist_le fun y hy z hz ↦ by
      have := dist_triangle_right y z c
      rw [mem_closedBall] at hy hz
      linarith
  have hcore : ∀ m : Measure (EuclideanSpace ℝ (Fin Q)), m univ ≠ ∞ → m Aᶜ = 0 →
      ∀ eps : ℝ≥0∞, eps ≠ 0 → eps ≠ ∞ →
      μH[n] {y | y ∉ A ∧ ∀ delta > 0, ∃ rho ∈ Ioo 0 delta,
        eps * ENNReal.ofReal rho ^ n < m (closedBall y rho)} = 0 := by
    intro m hm hmA eps heps0 hepstop
    set Z := {y | y ∉ A ∧ ∀ delta > 0, ∃ rho ∈ Ioo 0 delta,
      eps * ENNReal.ofReal rho ^ n < m (closedBall y rho)}
    have : IsFiniteMeasure m := ⟨lt_top_iff_ne_top.mpr hm⟩
    have hstep : ∀ k : ℕ, ∃ u : Set (EuclideanSpace ℝ (Fin Q) × ℝ), u.Countable ∧
        (∀ b ∈ u, b.2 ∈ Ioo 0 (1 / ((k : ℝ) + 1))) ∧
        Z ⊆ ⋃ b ∈ u, closedBall b.1 (5 * b.2) ∧
        eps * ∑' b : u, ENNReal.ofReal b.1.2 ^ n ≤ (k : ℝ≥0∞)⁻¹ := by
      intro k
      obtain ⟨C, hCA, hCc, hCm⟩ := hAm.exists_isClosed_sdiff_lt (μ := m) (measure_ne_top m A)
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k))
      let t : Set (EuclideanSpace ℝ (Fin Q) × ℝ) :=
        {b | b.1 ∈ Z ∧ b.2 ∈ Ioo 0 (1 / ((k : ℝ) + 1)) ∧
          closedBall b.1 b.2 ⊆ Cᶜ ∧ eps * ENNReal.ofReal b.2 ^ n < m (closedBall b.1 b.2)}
      obtain ⟨u, hut, hudisj, hucov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall t Prod.fst Prod.snd
          (1 / ((k : ℝ) + 1)) (fun b hb ↦ hb.2.1.2.le) 5 (by norm_num)
      have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun b hb ↦
        (nonempty_ball.mpr (hut hb).2.1.1).mono ball_subset_interior_closedBall
      refine ⟨u, hucount, fun b hb ↦ (hut hb).2.1, ?_, ?_⟩
      · intro y hy
        obtain ⟨delta0, hdelta0, hdelta0C⟩ :=
          Metric.isOpen_iff.mp hCc.isOpen_compl y fun h ↦ hy.1 (hCA h)
        obtain ⟨rho, hrho, hrhom⟩ := hy.2 (min delta0 (1 / ((k : ℝ) + 1))) (by positivity)
        have hrhoC : closedBall y rho ⊆ Cᶜ :=
          (closedBall_subset_ball (hrho.2.trans_le (min_le_left _ _))).trans hdelta0C
        obtain ⟨b, hbu, hb⟩ :=
          hucov (y, rho) ⟨hy, ⟨hrho.1, hrho.2.trans_le (min_le_right _ _)⟩, hrhoC, hrhom⟩
        exact mem_iUnion₂.mpr ⟨b, hbu, hb (mem_closedBall_self hrho.1.le)⟩
      · have := hucount.to_subtype
        calc eps * ∑' b : u, ENNReal.ofReal b.1.2 ^ n
            = ∑' b : u, eps * ENNReal.ofReal b.1.2 ^ n := ENNReal.tsum_mul_left.symm
          _ ≤ ∑' b : u, m (closedBall b.1.1 b.1.2 ∩ Cᶜ) := ENNReal.tsum_le_tsum fun b ↦ by
              rw [inter_eq_left.mpr (hut b.2).2.2.1]
              exact (hut b.2).2.2.2.le
          _ = m (⋃ b : u, closedBall b.1.1 b.1.2 ∩ Cᶜ) := (measure_iUnion
              (fun i j hij ↦ (hudisj i.2 j.2 (Subtype.coe_ne_coe.mpr hij)).mono
                inter_subset_left inter_subset_left)
              (fun _ ↦ measurableSet_closedBall.inter hCc.isOpen_compl.measurableSet)).symm
          _ ≤ m Cᶜ := measure_mono (iUnion_subset fun _ ↦ inter_subset_right)
          _ ≤ m ((A \ C) ∪ Aᶜ) := measure_mono fun x hx ↦ by
              by_cases h : x ∈ A
              exacts [Or.inl ⟨h, hx⟩, Or.inr h]
          _ ≤ m (A \ C) + m Aᶜ := measure_union_le _ _
          _ ≤ (k : ℝ≥0∞)⁻¹ := by
              rw [hmA, add_zero]
              exact hCm.le
    choose u hucount hurad hucov husum using hstep
    have : ∀ k, Countable (u k) := fun k ↦ (hucount k).to_subtype
    refine le_antisymm ?_ bot_le
    calc μH[n] Z ≤ liminf (fun k ↦ ∑' b : u k, ediam (closedBall b.1.1 (5 * b.1.2)) ^ (n : ℝ))
          atTop := by
          refine Measure.hausdorffMeasure_le_liminf_tsum (n : ℝ) Z
            (fun k : ℕ ↦ ENNReal.ofReal (10 * (1 / ((k : ℝ) + 1)))) ?_
            (fun k (b : u k) ↦ closedBall b.1.1 (5 * b.1.2)) ?_ ?_
          · simpa using ENNReal.tendsto_ofReal
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10)
          · refine Eventually.of_forall fun k b ↦ (hdiam _ _).trans (ENNReal.ofReal_le_ofReal ?_)
            have := (hurad k b.1 b.2).2
            linarith
          · refine Eventually.of_forall fun k y hy ↦ ?_
            obtain ⟨b, hbu, hb⟩ := mem_iUnion₂.mp (hucov k hy)
            exact mem_iUnion.mpr ⟨⟨b, hbu⟩, hb⟩
      _ ≤ liminf (fun k : ℕ ↦ 10 ^ n * ((k : ℝ≥0∞)⁻¹ / eps)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
          calc ∑' b : u k, ediam (closedBall b.1.1 (5 * b.1.2)) ^ (n : ℝ)
              ≤ ∑' b : u k, 10 ^ n * ENNReal.ofReal b.1.2 ^ n :=
                ENNReal.tsum_le_tsum fun b ↦ by
                  rw [ENNReal.rpow_natCast, ← mul_pow]
                  gcongr
                  refine (hdiam _ _).trans ?_
                  rw [← ENNReal.ofReal_ofNat 10, ← ENNReal.ofReal_mul (by norm_num)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)
            _ = 10 ^ n * ∑' b : u k, ENNReal.ofReal b.1.2 ^ n := ENNReal.tsum_mul_left
            _ ≤ 10 ^ n * ((k : ℝ≥0∞)⁻¹ / eps) := by
                gcongr
                rw [ENNReal.le_div_iff_mul_le (Or.inl heps0) (Or.inl hepstop), mul_comm]
                exact husum k
      _ = 0 := by
          refine Tendsto.liminf_eq ?_
          simpa using ENNReal.Tendsto.const_mul
            (ENNReal.Tendsto.div_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr heps0))
            (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  have hmain : ∀ᵐ y ∂mu, y ∈ W → y ∉ A →
      Tendsto (fun rho : ℝ ↦ nu (closedBall y rho) / ENNReal.ofReal (rho ^ n)) (𝓝[>] 0) (nhds 0) := by
    rw [ae_iff]
    apply measure_null_of_locally_null
    intro x hx
    simp only [mem_ofPred_eq, not_imp] at hx
    obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.mp hW x hx.1
    have hr : 0 < R / 3 := by positivity
    have hKW : closedBall x (2 * (R / 3)) ⊆ W := (closedBall_subset_ball (by linarith)).trans hRW
    set m := nu.restrict (closedBall x (2 * (R / 3))) with hm_def
    have hm : m univ ≠ ∞ := by
      rw [hm_def, Measure.restrict_apply_univ, hnuB _ measurableSet_closedBall]
      exact (hfin _ (isCompact_closedBall x _) hKW).ne
    have hmA : m Aᶜ = 0 := by
      rw [hm_def, Measure.restrict_apply hAm.compl]
      exact measure_mono_null inter_subset_left hnuA
    refine ⟨_ ∩ ball x (R / 3), inter_mem_nhdsWithin _ (ball_mem_nhds x hr), ?_⟩
    rw [hmu, Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    refine (congrArg _ (measure_mono_null ?_ (measure_iUnion_null fun k : ℕ ↦
      hcore m hm hmA ((k : ℝ≥0∞) + 1)⁻¹ (by simp) (by simp)))).trans (smul_zero _)
    rintro y ⟨hy, hyx⟩
    simp only [mem_ofPred_eq, not_imp] at hy
    obtain ⟨-, hyA, hyT⟩ := hy
    rw [ENNReal.tendsto_nhds_zero] at hyT
    push Not at hyT
    obtain ⟨eps, heps, hfreq⟩ := hyT
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt heps.ne'
    refine mem_iUnion.mpr ⟨k, hyA, fun delta hdelta ↦ ?_⟩
    obtain ⟨rho, hrhof, hrho⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_min hdelta hr))).exists
    refine ⟨rho, ⟨hrho.1, hrho.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have hsub : closedBall y rho ⊆ closedBall x (2 * (R / 3)) := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hyx
      linarith [dist_triangle z y x, hrho.2.trans_le (min_le_right delta (R / 3))]
    rw [hm_def, Measure.restrict_apply measurableSet_closedBall, inter_eq_left.mpr hsub,
      ← ENNReal.ofReal_pow hrho.1.le]
    refine ENNReal.mul_lt_of_lt_div (lt_of_le_of_lt ?_ hrhof)
    exact (ENNReal.inv_le_inv.mpr (by simp)).trans hk.le
  filter_upwards [hmain, hS.toMeasurable_ae_eq] with y hy hyA hyW hyS
  refine (hy hyW fun h ↦ hyS (hyA ▸ h)).congr fun rho ↦ ?_
  rw [hnuB _ measurableSet_closedBall]

theorem chart_fderiv_lower_bound
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (hOmega : IsOpen Omega) (hw : w ∈ Omega) (hdiff : DifferentiableAt ℝ Phi w)
    (hanti : ∀ v ∈ Omega, ∀ v' ∈ Omega, c * ‖v - v'‖ ≤ ‖Phi v - Phi v'‖)
    (s : EuclideanSpace ℝ (Fin n)) :
    c * ‖s‖ ≤ ‖fderiv ℝ Phi w s‖ := by
  have hline : HasDerivAt (fun t : ℝ ↦ w + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
  have hgamma : HasDerivAt (fun t : ℝ ↦ Phi (w + t • s)) (fderiv ℝ Phi w s) 0 := by
    have h0 : w + (0 : ℝ) • s = w := by simp
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0.symm
  have hnorm : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (Phi (w + (0 + t) • s) - Phi (w + (0 : ℝ) • s))‖)
      (𝓝[>] 0) (nhds ‖fderiv ℝ Phi w s‖) := hgamma.tendsto_slope_zero_right.norm
  have hcont : Continuous (fun t : ℝ ↦ w + t • s) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t in nhds (0 : ℝ), w + t • s ∈ Omega := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hOmega.mem_nhds hw
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * ‖s‖ ≤ ‖t⁻¹ • (Phi (w + (0 + t) • s) - Phi (w + (0 : ℝ) • s))‖ := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htpos
    have htpos : (0 : ℝ) < t := htpos
    have h1 := hanti (w + t • s) ht w hw
    simp only [zero_add, zero_smul, add_zero]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le] at h1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), le_inv_mul_iff₀ htpos]
    linarith [h1]
  exact ge_of_tendsto hnorm hev

private theorem lpf_c1r_lusin_closed
    (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hS : MeasurableSet S) (hf : Measurable f) (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsClosed C ∧ C ⊆ S ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (S \ C) < eps ∧ ContinuousOn f C := by
  have hreg : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ∀ delta : ℝ≥0∞, delta ≠ 0 →
      ∃ F ⊆ A, IsClosed F ∧ (volume : Measure (EuclideanSpace ℝ (Fin n))) (A \ F) < delta := by
    intro A hA delta hdelta
    obtain ⟨eta, heta0, hetadelta⟩ := ENNReal.exists_pos_sum_of_countable hdelta ℕ
    set K : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ⁻¹' Icc (j : ℝ) (j + 1)
    have hKc : ∀ j, IsClosed (K j) := fun j ↦ isClosed_Icc.preimage continuous_norm
    have hKb : ∀ j, K j ⊆ closedBall 0 (j + 1) := by
      intro j x hx
      rw [mem_closedBall, dist_zero_right]
      exact hx.2
    have hKcov : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ K ⌊‖x‖⌋₊ := fun x ↦
      ⟨Nat.floor_le (norm_nonneg x), (Nat.lt_floor_add_one _).le⟩
    have hKlf : LocallyFinite K := by
      intro x
      refine ⟨ball x 1, ball_mem_nhds x one_pos, (Set.finite_lt_nat (⌊‖x‖⌋₊ + 2)).subset ?_⟩
      rintro j ⟨y, hyK, hyx⟩
      have h1 : (j : ℝ) ≤ ‖y‖ := hyK.1
      have h2 : ‖y‖ < ‖x‖ + 1 := by
        have hd : ‖y - x‖ < 1 := by rw [← dist_eq_norm]; exact mem_ball.1 hyx
        have := norm_le_norm_add_norm_sub' y x
        linarith [norm_sub_rev y x]
      have h3 : ‖x‖ < ⌊‖x‖⌋₊ + 1 := Nat.lt_floor_add_one _
      have h4 : (j : ℝ) < ((⌊‖x‖⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h4
    have hfin : ∀ j, (volume : Measure (EuclideanSpace ℝ (Fin n))) (A ∩ K j) ≠ ⊤ := fun j ↦
      ((measure_mono (inter_subset_right.trans (hKb j))).trans_lt measure_closedBall_lt_top).ne
    choose F hFA hFc hFlt using fun j ↦
      (hA.inter (hKc j).measurableSet).exists_isClosed_sdiff_lt (hfin j)
        (ENNReal.coe_ne_zero.2 (heta0 j).ne')
    refine ⟨⋃ j, F j, iUnion_subset fun j ↦ (hFA j).trans inter_subset_left,
      (hKlf.subset fun j ↦ (hFA j).trans inter_subset_right).isClosed_iUnion hFc, ?_⟩
    calc (volume : Measure (EuclideanSpace ℝ (Fin n))) (A \ ⋃ j, F j)
        ≤ volume (⋃ j, (A ∩ K j) \ F j) := by
          refine measure_mono fun x hx ↦ mem_iUnion.2 ⟨⌊‖x‖⌋₊, ⟨hx.1, hKcov x⟩, fun hxF ↦ ?_⟩
          exact hx.2 (mem_iUnion.2 ⟨_, hxF⟩)
      _ ≤ ∑' j, volume ((A ∩ K j) \ F j) := measure_iUnion_le _
      _ ≤ ∑' j, (eta j : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j ↦ (hFlt j).le
      _ < delta := hetadelta
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hbo : ∀ k, IsOpen (b k) := fun k ↦ hb.isOpen (mem_range_self k)
  obtain ⟨eta, heta0, hetaeps⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos heps.ne').ne' ℕ
  have heta : ∀ k, ((eta k : ℝ≥0) : ℝ≥0∞) ≠ 0 := fun k ↦ ENNReal.coe_ne_zero.2 (heta0 k).ne'
  choose F hFE hFc hFlt using fun k ↦
    hreg _ (hS.inter (hf (hbo k).measurableSet)) (eta k) (heta k)
  choose G hGE hGc hGlt using fun k ↦
    hreg _ (hS.diff (hf (hbo k).measurableSet)) (eta k) (heta k)
  refine ⟨⋂ k, (F k ∪ G k), isClosed_iInter fun k ↦ (hFc k).union (hGc k), ?_, ?_, ?_⟩
  · exact (iInter_subset _ 0).trans
      (union_subset ((hFE 0).trans inter_subset_left) ((hGE 0).trans Set.sdiff_subset))
  · calc (volume : Measure (EuclideanSpace ℝ (Fin n))) (S \ ⋂ k, (F k ∪ G k))
        ≤ volume (⋃ k, ((S ∩ f ⁻¹' b k) \ F k ∪ (S \ f ⁻¹' b k) \ G k)) := by
          refine measure_mono fun x hx ↦ ?_
          obtain ⟨k, hk⟩ : ∃ k, x ∉ F k ∪ G k := by
            by_contra! h
            exact hx.2 (mem_iInter.2 h)
          refine mem_iUnion.2 ⟨k, ?_⟩
          by_cases hxb : f x ∈ b k
          · exact Or.inl ⟨⟨hx.1, hxb⟩, fun h ↦ hk (Or.inl h)⟩
          · exact Or.inr ⟨⟨hx.1, hxb⟩, fun h ↦ hk (Or.inr h)⟩
      _ ≤ ∑' k, volume ((S ∩ f ⁻¹' b k) \ F k ∪ (S \ f ⁻¹' b k) \ G k) := measure_iUnion_le _
      _ ≤ ∑' k, ((eta k : ℝ≥0∞) + eta k) := ENNReal.tsum_le_tsum fun k ↦
          (measure_union_le _ _).trans (add_le_add (hFlt k).le (hGlt k).le)
      _ = ∑' k, (eta k : ℝ≥0∞) + ∑' k, (eta k : ℝ≥0∞) := ENNReal.tsum_add
      _ < eps / 2 + eps / 2 := ENNReal.add_lt_add hetaeps hetaeps
      _ = eps := ENNReal.add_halves eps
  · rw [hb.continuousOn_iff]
    rintro t ⟨k, rfl⟩
    refine ⟨(G k)ᶜ, (hGc k).isOpen_compl, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff]
    constructor
    · rintro ⟨hxb, hxC⟩
      exact ⟨fun hxG ↦ ((hGE k) hxG).2 hxb, hxC⟩
    · rintro ⟨hxG, hxC⟩
      refine ⟨?_, hxC⟩
      rcases mem_iInter.1 hxC k with hxF | hxG'
      · exact ((hFE k) hxF).2
      · exact absurd hxG' hxG

private theorem lpf_c1r_egoroff_closed
    (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hC : MeasurableSet C)
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hfg : ∀ x ∈ C, Tendsto (fun k ↦ f k x) atTop (nhds (g x)))
    (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A ∧ A ⊆ C ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (C \ A) < eps ∧
      ∀ R : ℝ, TendstoUniformlyOn f g atTop (A ∩ closedBall 0 R) := by
  obtain ⟨delta, hdeltapos, hdeltasum⟩ := ENNReal.exists_pos_sum_of_countable heps.ne' ℕ
  set S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ ball 0 ((j : ℝ) + 1) \ ball 0 j
  have hSle : ∀ j, ∀ x ∈ S j, (j : ℝ) ≤ ‖x‖ := fun j x hx ↦ by
    simpa [mem_ball_zero_iff] using hx.2
  have hScov : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ S ⌊‖x‖⌋₊ := fun x ↦ by
    simp only [S, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
    exact ⟨Nat.lt_floor_add_one _, Nat.floor_le (norm_nonneg x)⟩
  have key : ∀ j, ∃ F : Set (EuclideanSpace ℝ (Fin n)), F ⊆ C ∩ S j ∧ IsClosed F ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ((C ∩ S j) \ F) < delta j ∧
      TendstoUniformlyOn f g atTop F := by
    intro j
    have hm : MeasurableSet (C ∩ S j) := hC.inter (measurableSet_ball.diff measurableSet_ball)
    have hfin : (volume : Measure (EuclideanSpace ℝ (Fin n))) (C ∩ S j) ≠ ∞ :=
      ((measure_mono (inter_subset_right.trans sdiff_subset)).trans_lt measure_ball_lt_top).ne
    have hdelta2 : (0 : ℝ≥0∞) < (delta j : ℝ≥0∞) / 2 :=
      ENNReal.half_pos (ENNReal.coe_ne_zero.2 (hdeltapos j).ne')
    obtain ⟨t, -, htm, htmu, htu⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
      (fun k ↦ (hf k).stronglyMeasurable) hg.stronglyMeasurable hm hfin
      (Eventually.of_forall fun x hx ↦ hfg x hx.1) hdelta2
    obtain ⟨F, hF, hFc, hFmu⟩ := (hm.diff htm).exists_isClosed_sdiff_lt (μ := volume)
      (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)) hdelta2.ne'
    refine ⟨F, hF.trans sdiff_subset, hFc, ?_, htu.mono hF⟩
    calc (volume : Measure (EuclideanSpace ℝ (Fin n))) ((C ∩ S j) \ F)
        ≤ volume (t ∪ ((C ∩ S j) \ t) \ F) := measure_mono fun x hx ↦ by
          by_cases hxt : x ∈ t
          · exact Or.inl hxt
          · exact Or.inr ⟨⟨hx.1, hxt⟩, hx.2⟩
      _ ≤ volume t + volume (((C ∩ S j) \ t) \ F) := measure_union_le _ _
      _ < (delta j : ℝ≥0∞) / 2 + (delta j : ℝ≥0∞) / 2 :=
          (add_le_add htmu le_rfl).trans_lt (ENNReal.add_lt_add_left
            (ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero) hFmu)
      _ = delta j := ENNReal.add_halves _
  choose F hFsub hFc hFmu hFu using key
  refine ⟨⋃ j, F j, ?_, iUnion_subset fun j ↦ (hFsub j).trans inter_subset_left, ?_, ?_⟩
  · refine LocallyFinite.isClosed_iUnion (fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩) hFc
    refine (finite_Iio ⌈‖x‖ + 1⌉₊).subset fun j ⟨y, hyF, hyx⟩ ↦ ?_
    have h1 := hSle j y (hFsub j hyF).2
    have h2 := norm_sub_norm_le y x
    have h3 := mem_ball_iff_norm.1 hyx
    exact Nat.lt_ceil.2 (by linarith)
  · calc (volume : Measure (EuclideanSpace ℝ (Fin n))) (C \ ⋃ j, F j)
        ≤ volume (⋃ j, (C ∩ S j) \ F j) := measure_mono fun x hx ↦
          mem_iUnion.2 ⟨⌊‖x‖⌋₊, ⟨hx.1, hScov x⟩, fun h ↦ hx.2 (mem_iUnion.2 ⟨_, h⟩)⟩
      _ ≤ ∑' j, volume ((C ∩ S j) \ F j) := measure_iUnion_le _
      _ ≤ ∑' j, (delta j : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j ↦ (hFmu j).le
      _ < eps := hdeltasum
  · intro R u hu
    filter_upwards [(Finset.range (⌈R⌉₊ + 1)).eventually_all.2 fun j _ ↦ hFu j u hu]
      with k hk x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1
    refine hk j (Finset.mem_range.2 (Nat.lt_succ_of_le ?_)) x hj
    have h1 := hSle j x (hFsub j hj).2
    have h2 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx.2
    exact_mod_cast (h1.trans h2).trans (Nat.le_ceil R)

private theorem lpf_c1r_uniform_remainder
    (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g)
    (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsClosed C)
    (_hdiff : ∀ x ∈ C, DifferentiableAt ℝ g x) (hDg : ContinuousOn (fderiv ℝ g) C)
    (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ A : Set (EuclideanSpace ℝ (Fin n)), IsClosed A ∧ A ⊆ C ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (C \ A) < eps ∧
      ∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ A → ∀ delta : ℝ, 0 < delta →
        ∃ rho : ℝ, 0 < rho ∧ ∀ x ∈ L, ∀ y ∈ A, dist x y < rho →
          ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ delta * ‖y - x‖ := by
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ x y, q x y = ‖g y - g x - fderiv ℝ g x (y - x)‖ / ‖y - x‖ := ⟨_, fun _ _ ↦ rfl⟩
  have hq_le : ∀ x y, q x y ≤ 2 * K := by
    intro x y
    have h1 : ‖g y - g x‖ ≤ K * ‖y - x‖ := by simpa only [dist_eq_norm] using hg.dist_le_mul y x
    have h2 : ‖fderiv ℝ g x (y - x)‖ ≤ K * ‖y - x‖ :=
      ((fderiv ℝ g x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg _))
    rw [hq]
    refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
    calc ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ ‖g y - g x‖ + ‖fderiv ℝ g x (y - x)‖ :=
          norm_sub_le _ _
      _ ≤ K * ‖y - x‖ + K * ‖y - x‖ := add_le_add h1 h2
      _ = 2 * K * ‖y - x‖ := by ring
  obtain ⟨sigma, hsigma⟩ : ∃ sigma : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, ∀ r x,
      sigma r x = sSup (insert 0 (q x '' {y | y ∈ C ∧ 0 < ‖y - x‖ ∧ ‖y - x‖ < r})) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hbdd : ∀ r x,
      BddAbove (insert (0 : ℝ) (q x '' {y | y ∈ C ∧ 0 < ‖y - x‖ ∧ ‖y - x‖ < r})) := by
    refine fun r x ↦ ⟨2 * (K : ℝ), ?_⟩
    rintro a (rfl | ⟨y, -, rfl⟩)
    · positivity
    · exact hq_le x y
  have hsigma_nonneg : ∀ r x, 0 ≤ sigma r x := by
    intro r x
    rw [hsigma]
    exact le_csSup (hbdd r x) (Set.mem_insert _ _)
  have hsigma_ge : ∀ r x y, y ∈ C → 0 < ‖y - x‖ → ‖y - x‖ < r → q x y ≤ sigma r x := by
    intro r x y hy h0 hr
    rw [hsigma]
    exact le_csSup (hbdd r x) (Or.inr ⟨y, ⟨hy, h0, hr⟩, rfl⟩)
  have hsigma_le : ∀ r x c, 0 ≤ c → (∀ y, y ∈ C → 0 < ‖y - x‖ → ‖y - x‖ < r → q x y ≤ c) →
      sigma r x ≤ c := by
    intro r x c hc h
    rw [hsigma]
    refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
    rintro a (rfl | ⟨y, ⟨hy, h0, hr⟩, rfl⟩)
    · exact hc
    · exact h y hy h0 hr
  have hsigma_lt : ∀ r x t, 0 ≤ t → t < sigma r x →
      ∃ y, y ∈ C ∧ 0 < ‖y - x‖ ∧ ‖y - x‖ < r ∧ t < q x y := by
    intro r x t ht h
    rw [hsigma] at h
    obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup ⟨0, Set.mem_insert _ _⟩ h
    rcases ha with rfl | ⟨y, ⟨hy, h0, hr⟩, rfl⟩
    · exact absurd hta (not_lt.mpr ht)
    · exact ⟨y, hy, h0, hr, hta⟩
  have htend : ∀ x ∈ C, Tendsto (fun k : ℕ ↦ sigma (1 / ((k : ℝ) + 1)) x) atTop (nhds 0) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro gamma hgamma
    obtain ⟨rho, hrho, hball⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (_hdiff x hx).hasFDerivAt.isLittleO (half_pos hgamma))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrho
    refine ⟨N, fun k hk ↦ ?_⟩
    have hkN : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hle : sigma (1 / ((k : ℝ) + 1)) x ≤ gamma / 2 := by
      refine hsigma_le _ x _ (half_pos hgamma).le fun y _ _ hr ↦ ?_
      rw [hq]
      exact div_le_of_le_mul₀ (norm_nonneg _) (half_pos hgamma).le
        (hball (by rw [dist_eq_norm]; linarith))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsigma_nonneg _ x)]
    linarith
  have hmeas : ∀ r, Measurable (C.indicator (sigma r)) := by
    intro r
    let U : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun y ↦ {x | 0 < ‖y - x‖ ∧ ‖y - x‖ < r}
    have hU : ∀ y, IsOpen (U y) := fun y ↦
      (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).inter
        (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)
    have hcont : ∀ y, ContinuousOn (fun x ↦ q x y) (C ∩ U y) := by
      intro y
      simp only [hq]
      refine ContinuousOn.div ?_ (continuous_const.sub continuous_id).norm.continuousOn
        fun x hx ↦ hx.2.1.ne'
      exact ((continuous_const.sub hg.continuous).continuousOn.sub
        ((hDg.mono Set.inter_subset_left).clm_apply
          (continuous_const.sub continuous_id).continuousOn)).norm
    refine measurable_of_Ioi fun t ↦ ?_
    rcases lt_or_ge t 0 with ht | ht
    · have huniv : C.indicator (sigma r) ⁻¹' Ioi t = univ := Set.eq_univ_of_forall fun x ↦
        ht.trans_le (Set.indicator_nonneg (fun x _ ↦ hsigma_nonneg r x) x)
      rw [huniv]
      exact MeasurableSet.univ
    · choose O hOo hOeq using fun y ↦ _root_.continuousOn_iff'.mp (hcont y) (Ioi t) isOpen_Ioi
      have hset : C.indicator (sigma r) ⁻¹' Ioi t = C ∩ ⋃ y ∈ C, (U y ∩ O y) := by
        ext x
        constructor
        · intro hx
          by_cases hxC : x ∈ C
          · rw [Set.mem_preimage, Set.indicator_of_mem hxC, Set.mem_Ioi] at hx
            obtain ⟨y, hyC, h0, hr, hty⟩ := hsigma_lt r x t ht hx
            have hxO : x ∈ (fun x ↦ q x y) ⁻¹' Ioi t ∩ (C ∩ U y) := ⟨hty, hxC, h0, hr⟩
            rw [hOeq y] at hxO
            exact ⟨hxC, Set.mem_biUnion hyC ⟨⟨h0, hr⟩, hxO.1⟩⟩
          · rw [Set.mem_preimage, Set.indicator_of_notMem hxC, Set.mem_Ioi] at hx
            exact absurd hx (not_lt.mpr ht)
        · rintro ⟨hxC, hx⟩
          obtain ⟨y, hyC, hxU, hxO⟩ := Set.mem_iUnion₂.mp hx
          have hxO' : x ∈ O y ∩ (C ∩ U y) := ⟨hxO, hxC, hxU⟩
          rw [← hOeq y] at hxO'
          rw [Set.mem_preimage, Set.indicator_of_mem hxC, Set.mem_Ioi]
          exact hxO'.1.trans_le (hsigma_ge r x y hyC hxU.1 hxU.2)
      rw [hset]
      exact hC.measurableSet.inter (isOpen_biUnion fun y _ ↦ (hU y).inter (hOo y)).measurableSet
  obtain ⟨eta, heta⟩ : ∃ eta : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ k, eta k = C.indicator (sigma (1 / ((k : ℝ) + 1))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A, hAc, hAC, hCA, hunif⟩ := lpf_c1r_egoroff_closed n C eta 0
    hC.measurableSet (fun k ↦ by rw [heta]; exact hmeas _) measurable_const
    (fun x hx ↦ (htend x hx).congr fun k ↦ by rw [heta, Set.indicator_of_mem hx]) eps heps
  refine ⟨A, hAc, hAC, hCA, fun L hL hLA delta hdelta ↦ ?_⟩
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp
    ((hunif R).mono (fun x hx ↦ ⟨hLA hx, hR hx⟩ : L ⊆ A ∩ closedBall 0 R)) delta hdelta).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun x hxL y hyA hxy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hxC : x ∈ C := hAC (hLA hxL)
  have h0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hr : ‖y - x‖ < 1 / ((k : ℝ) + 1) := by rwa [← dist_eq_norm, dist_comm]
  have hsigmadelta : sigma (1 / ((k : ℝ) + 1)) x < delta := by
    have hkx := hk x hxL
    rw [Pi.zero_apply, heta, Set.indicator_of_mem hxC, dist_zero_left, Real.norm_eq_abs] at hkx
    exact (le_abs_self _).trans_lt hkx
  have hqdelta := (hsigma_ge _ x y (hAC hyA) h0 hr).trans_lt hsigmadelta
  rw [hq, div_lt_iff₀ h0] at hqdelta
  exact hqdelta.le

private theorem lpf_c1r_whitney_extension
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (tau : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hA : IsClosed A) (_hf : ContinuousOn f A) (htau : ContinuousOn tau A)
    (hrem : ∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ A → ∀ delta : ℝ, 0 < delta →
      ∃ rho : ℝ, 0 < rho ∧ ∀ x ∈ L, ∀ y ∈ A, dist x y < rho →
        ‖f y - f x - tau x (y - x)‖ ≤ delta * ‖y - x‖) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 h ∧
      ∀ a ∈ A, h a = f a ∧ HasFDerivAt h (tau a) a := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, contDiff_const, fun a ha ↦ absurd ha (notMem_empty a)⟩
  have hloc : ∀ a ∈ A, ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
      (∀ b ∈ A, dist b a < delta → ‖tau b - tau a‖ ≤ eps) ∧
      ∀ b ∈ A, dist b a < delta → ∀ c ∈ A, dist c a < delta →
        ‖f c - f b - tau b (c - b)‖ ≤ eps * ‖c - b‖ := by
    intro a ha eps heps
    obtain ⟨rho, hrho, hrhorem⟩ := hrem (A ∩ closedBall a 1)
      ((isCompact_closedBall a 1).inter_left hA) inter_subset_left eps heps
    obtain ⟨eta, heta, hD⟩ := Metric.continuousWithinAt_iff.mp (htau a ha) eps heps
    have hdelta1 : min 1 (min eta (rho / 3)) ≤ 1 := min_le_left _ _
    have hdeltaeta : min 1 (min eta (rho / 3)) ≤ eta := (min_le_right _ _).trans (min_le_left _ _)
    have hdeltarho : min 1 (min eta (rho / 3)) ≤ rho / 3 :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min 1 (min eta (rho / 3)), lt_min one_pos (lt_min heta (by positivity)), hdelta1, ?_, ?_⟩
    · intro b hb hba
      have h1 := hD hb (hba.trans_le hdeltaeta)
      rw [dist_eq_norm] at h1
      exact h1.le
    · intro b hb hba c hc hca
      refine hrhorem b ⟨hb, mem_closedBall.mpr (hba.le.trans hdelta1)⟩ c hc ?_
      have htri := dist_triangle b a c
      rw [dist_comm a c] at htri
      linarith
  obtain ⟨P, hPdef⟩ : ∃ P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ b y, P b y = f b + tau b (y - b) := ⟨fun b y ↦ f b + tau b (y - b), fun _ _ ↦ rfl⟩
  have P_sub : ∀ a b y, ‖P b y - P a y‖ ≤
      ‖f b - f a - tau a (b - a)‖ + ‖tau b - tau a‖ * ‖y - b‖ := by
    intro a b y
    have hid : P b y - P a y = (f b - f a - tau a (b - a)) + (tau b - tau a) (y - b) := by
      have hy : y - a = (y - b) + (b - a) := by abel
      simp only [hPdef, hy, map_add, sub_apply]
      ring
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((tau b - tau a).le_opNorm (y - b)))
  have P_deriv : ∀ b y, HasFDerivAt (P b) (tau b) y := by
    intro b y
    have e : P b = fun y ↦ f b + (tau b y - tau b b) := by
      funext y
      rw [hPdef, map_sub]
    rw [e]
    exact ((tau b).hasFDerivAt.sub_const (tau b b)).const_add (f b)
  have P_cd : ∀ b, ContDiff ℝ 1 (P b) := by
    intro b
    have e : P b = fun y ↦ f b + tau b (y - b) := funext (hPdef b)
    rw [e]
    exact contDiff_const.add ((tau b).contDiff.comp (contDiff_id.sub contDiff_const))
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, r x = min 1 (infDist x A) / 100 :=
    ⟨fun x ↦ min 1 (infDist x A) / 100, fun _ ↦ rfl⟩
  have r_nonneg : ∀ x, 0 ≤ r x := by
    intro x
    rw [hr]
    exact div_nonneg (le_min zero_le_one infDist_nonneg) (by norm_num)
  have r_le : ∀ x, r x ≤ 1 / 100 := by
    intro x
    rw [hr]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have r_le_inf : ∀ x, 100 * r x ≤ infDist x A := by
    intro x
    rw [hr]
    linarith [min_le_right (1 : ℝ) (infDist x A)]
  have r_pos : ∀ x, x ∉ A → 0 < r x := by
    intro x hx
    rw [hr]
    exact div_pos (lt_min one_pos ((hA.notMem_iff_infDist_pos hne).mp hx)) (by norm_num)
  have r_le_add : ∀ x y, r x ≤ r y + dist x y / 100 := by
    intro x y
    have h := ((lipschitz_infDist_pt A).const_min 1).dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have h' := (abs_sub_le_iff.mp h).1
    rw [hr, hr]
    linarith
  have r_near : ∀ x c, dist x c ≤ r x + 10 * r c →
      r x / 2 ≤ r c ∧ r c ≤ 2 * r x ∧ dist x c ≤ 21 * r x := by
    intro x c hxc
    have h1 := r_le_add x c
    have h2 := r_le_add c x
    rw [dist_comm c x] at h2
    have hx := r_nonneg x
    have hc := r_nonneg c
    exact ⟨by linarith, by linarith, by linarith⟩
  have r_scale : ∀ x, infDist x A ≤ 1 → infDist x A = 100 * r x := by
    intro x hx
    rw [hr, min_eq_right hx]
    ring
  have notMem_of_near : ∀ x, x ∉ A → ∀ y, dist y x < r x → y ∉ A := by
    intro x hx y hy hyA
    have hi := infDist_le_dist_of_mem (x := x) hyA
    rw [dist_comm x y] at hi
    linarith [r_le_inf x, r_nonneg x]
  obtain ⟨Z, hZA, hZd, hZc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    Aᶜ (fun x : EuclideanSpace ℝ (Fin n) ↦ x) r (1 / 100) (fun x _ ↦ r_le x) 4 (by norm_num)
  have Z_cov : ∀ x, x ∉ A → ∃ c ∈ Z, dist x c < 4 * r c := by
    intro x hx
    obtain ⟨c, hcZ, hxc⟩ := hZc x hx
    exact ⟨c, hcZ, hxc (mem_ball_self (r_pos x hx))⟩
  have Z_sep : ∀ c ∈ Z, ∀ d ∈ Z, c ≠ d → r c ≤ dist c d := by
    intro c hc d hd hcd
    by_contra hlt
    have hdc : d ∈ ball c (r c) := by
      rw [mem_ball, dist_comm]
      exact lt_of_not_ge hlt
    have hdd : d ∈ ball d (r d) := mem_ball_self (r_pos d (hZA hd))
    exact Set.disjoint_left.mp (hZd hc hd hcd) hdc hdd
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s : Set (EuclideanSpace ℝ (Fin n)), s ⊆ closedBall 0 21 →
      s.Pairwise (fun x y ↦ 1 / 2 ≤ dist x y) → s.Finite ∧ s.ncard ≤ N := by
    obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 21).totallyBounded (1 / 4) (by norm_num)
    refine ⟨t.ncard, fun s hs hsep ↦ ?_⟩
    have hc : ∀ x : s, ∃ y : t, dist (x : EuclideanSpace ℝ (Fin n)) y < 1 / 4 := by
      intro x
      have hx := hcover (hs x.property)
      simp only [mem_iUnion, mem_ball, exists_prop] at hx
      obtain ⟨y, hyt, hxy⟩ := hx
      exact ⟨⟨y, hyt⟩, hxy⟩
    choose c hc using hc
    have hi : Function.Injective c := by
      intro x y hxy
      by_contra hxy'
      have hne' : (x : EuclideanSpace ℝ (Fin n)) ≠ (y : EuclideanSpace ℝ (Fin n)) :=
        fun h ↦ hxy' (Subtype.ext h)
      have hd := hsep x.property y.property hne'
      have htri := dist_triangle (x : EuclideanSpace ℝ (Fin n)) (c x : EuclideanSpace ℝ (Fin n))
        (y : EuclideanSpace ℝ (Fin n))
      have hxc := hc x
      have hyc := hc y
      rw [← hxy, dist_comm (y : EuclideanSpace ℝ (Fin n)) (c x : EuclideanSpace ℝ (Fin n))] at hyc
      linarith
    have : Finite t := ht.to_subtype
    have : Finite s := Finite.of_injective c hi
    exact ⟨Set.toFinite s, Nat.card_le_card_of_injective c hi⟩
  have hover : ∀ x, x ∉ A →
      {c | c ∈ Z ∧ dist x c ≤ r x + 10 * r c}.Finite ∧
        {c | c ∈ Z ∧ dist x c ≤ r x + 10 * r c}.ncard ≤ N := by
    intro x hx
    have hrx : 0 < r x := r_pos x hx
    let sc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun c ↦ (r x)⁻¹ • (c - x)
    have hsc : Function.Injective sc := by
      intro c d hcd
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ r x • z) hcd
      simpa [sc, smul_smul, hrx.ne'] using h
    have hnorm : ∀ c ∈ {c | c ∈ Z ∧ dist x c ≤ r x + 10 * r c}, ‖sc c‖ ≤ 21 := by
      intro c hc
      have hd := (r_near x c hc.2).2.2
      rw [dist_comm, dist_eq_norm] at hd
      dsimp [sc]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrx.le)]
      calc (r x)⁻¹ * ‖c - x‖ ≤ (r x)⁻¹ * (21 * r x) :=
            mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hrx.le)
        _ = 21 := by field_simp
    have hsep : (sc '' {c | c ∈ Z ∧ dist x c ≤ r x + 10 * r c}).Pairwise
        (fun y z ↦ 1 / 2 ≤ dist y z) := by
      rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      have hcd' : c ≠ d := fun h ↦ hcd (congrArg sc h)
      have hdist := Z_sep c hc.1 d hd.1 hcd'
      have hrad := (r_near x c hc.2).1
      have hlow : r x / 2 ≤ ‖c - d‖ := by
        rw [← dist_eq_norm]
        exact hrad.trans hdist
      have hid : (c - x) - (d - x) = c - d := by abel
      dsimp [sc]
      rw [dist_eq_norm, ← smul_sub, hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrx.le)]
      calc (1 : ℝ) / 2 = (r x)⁻¹ * (r x / 2) := by field_simp
        _ ≤ (r x)⁻¹ * ‖c - d‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hrx.le)
    have hsub : sc '' {c | c ∈ Z ∧ dist x c ≤ r x + 10 * r c} ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 21 := by
      rintro _ ⟨c, hc, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact hnorm c hc
    obtain ⟨hfin, hcard⟩ := hN _ hsub hsep
    exact ⟨hfin.of_finite_image hsc.injOn, by rwa [Set.ncard_image_of_injective _ hsc] at hcard⟩
  have hSex : ∀ x : EuclideanSpace ℝ (Fin n), ∃ s : Finset Z, x ∉ A →
      (∀ c : Z, c ∈ s ↔ dist x c ≤ r x + 10 * r c) ∧ s.card ≤ N := by
    intro x
    by_cases hx : x ∈ A
    · exact ⟨∅, fun h ↦ absurd hx h⟩
    · obtain ⟨hT, hTN⟩ := hover x hx
      have hU : {c : Z | dist x c ≤ r x + 10 * r c}.Finite :=
        (hT.preimage Subtype.val_injective.injOn).subset (fun c hc ↦ ⟨c.2, hc⟩)
      refine ⟨hU.toFinset, fun _ ↦ ⟨fun c ↦ by simp, ?_⟩⟩
      rw [← Set.ncard_eq_toFinset_card _ hU,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine le_trans (Set.ncard_le_ncard ?_ hT) hTN
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨c.2, hc⟩
  choose S hS using hSex
  obtain ⟨b0, hb0in, hb0out⟩ : ∃ b0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)),
      b0.rIn = 4 ∧ b0.rOut = 8 := ⟨⟨4, 8, by norm_num, by norm_num⟩, rfl, rfl⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b0.hasCompactSupport
    (b0.contDiff (n := 1)) (by simp)
  obtain ⟨bp, hbp⟩ : ∃ bp : Z → EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ c y, bp c y = b0 ((r c)⁻¹ • (y - c)) := ⟨fun c y ↦ b0 ((r c)⁻¹ • (y - c)), fun _ _ ↦ rfl⟩
  have bp_cd : ∀ c, ContDiff ℝ 1 (bp c) := by
    intro c
    have e : bp c = fun y ↦ b0 ((r c)⁻¹ • (y - c)) := funext (hbp c)
    rw [e]
    exact (b0.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).const_smul _)
  have bp_nonneg : ∀ c y, 0 ≤ bp c y := by
    intro c y
    rw [hbp]
    exact b0.nonneg
  have bp_le_one : ∀ c y, bp c y ≤ 1 := by
    intro c y
    rw [hbp]
    exact b0.le_one
  have bp_one : ∀ (c : Z) (y : EuclideanSpace ℝ (Fin n)), dist y c ≤ 4 * r c → bp c y = 1 := by
    intro c y hy
    have hc : 0 < r c := r_pos c (hZA c.2)
    rw [hbp]
    apply b0.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      hb0in]
    rw [dist_eq_norm] at hy
    calc (r c)⁻¹ * ‖y - c‖ ≤ (r c)⁻¹ * (4 * r c) :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc.le)
      _ = 4 := by field_simp
  have bp_zero : ∀ (c : Z) (y : EuclideanSpace ℝ (Fin n)), 8 * r c ≤ dist y c → bp c y = 0 := by
    intro c y hy
    have hc : 0 < r c := r_pos c (hZA c.2)
    rw [hbp]
    apply Function.notMem_support.mp
    rw [b0.support_eq, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le), hb0out, not_lt]
    rw [dist_eq_norm] at hy
    calc (8 : ℝ) = (r c)⁻¹ * (8 * r c) := by field_simp
      _ ≤ (r c)⁻¹ * ‖y - c‖ := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc.le)
  obtain ⟨B, hB, bp_der⟩ : ∃ B : ℝ, 0 < B ∧
      ∀ (c : Z) (y : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ (bp c) y‖ ≤ B / r c := by
    refine ⟨(L : ℝ) + 1, by positivity, fun c y ↦ ?_⟩
    have hc : 0 < r c := r_pos c (hZA c.2)
    let rho : ℝ≥0 := ⟨r c, hc.le⟩
    have hf : LipschitzWith rho⁻¹ (fun y : EuclideanSpace ℝ (Fin n) ↦ (r c)⁻¹ • (y - c)) := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      have hid : (y - c) - (z - c) = y - z := by abel
      simp only [dist_eq_norm, ← smul_sub, hid, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le), NNReal.coe_inv]
      exact le_rfl
    have hg : LipschitzWith (L * rho⁻¹) (bp c) := by
      have e : bp c = b0 ∘ (fun y : EuclideanSpace ℝ (Fin n) ↦ (r c)⁻¹ • (y - c)) := funext (hbp c)
      rw [e]
      exact hL.comp hf
    have hb := norm_fderiv_le_of_lipschitz ℝ hg (x₀ := y)
    simp only [NNReal.coe_mul, NNReal.coe_inv] at hb
    change ‖fderiv ℝ (bp c) y‖ ≤ (L : ℝ) * (r c)⁻¹ at hb
    refine hb.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hc.le)
  have bp_far : ∀ x, x ∉ A → ∀ y, dist y x < r x → ∀ c : Z, c ∉ S x → bp c y = 0 := by
    intro x hx y hy c hc
    apply bp_zero c y
    have hnot : ¬ dist x c ≤ r x + 10 * r c := fun h ↦ hc (((hS x hx).1 c).mpr h)
    have ht := dist_triangle x y (c : EuclideanSpace ℝ (Fin n))
    rw [dist_comm x y] at ht
    have := r_nonneg c
    linarith
  obtain ⟨sm, hsm⟩ : ∃ sm : EuclideanSpace ℝ (Fin n) → ℝ, ∀ y, sm y = ∑ᶠ c : Z, bp c y :=
    ⟨fun y ↦ ∑ᶠ c : Z, bp c y, fun _ ↦ rfl⟩
  have sm_eq : ∀ x, x ∉ A → ∀ y, dist y x < r x → sm y = ∑ c ∈ S x, bp c y := by
    intro x hx y hy
    rw [hsm]
    apply finsum_eq_sum_of_support_subset
    intro c hc
    by_contra h
    exact hc (bp_far x hx y hy c h)
  have sm_ge : ∀ x, x ∉ A → 1 ≤ sm x := by
    intro x hx
    have hrx := r_pos x hx
    rw [sm_eq x hx x (by rw [dist_self]; exact hrx)]
    obtain ⟨c, hcZ, hxc⟩ := Z_cov x hx
    have hi : (⟨c, hcZ⟩ : Z) ∈ S x := by
      rw [(hS x hx).1]
      have := r_nonneg c
      change dist x c ≤ r x + 10 * r c
      linarith
    calc (1 : ℝ) = bp ⟨c, hcZ⟩ x := (bp_one ⟨c, hcZ⟩ x hxc.le).symm
      _ ≤ ∑ c ∈ S x, bp c x :=
          Finset.single_le_sum (f := fun c : Z ↦ bp c x) (fun c _ ↦ bp_nonneg c x) hi
  have sm_cd : ∀ x, x ∉ A → ContDiffAt ℝ 1 sm x := by
    intro x hx
    have hs : ContDiff ℝ 1 (fun y ↦ ∑ c ∈ S x, bp c y) := ContDiff.sum (fun c _ ↦ bp_cd c)
    apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x (r_pos x hx)] with y hy
    exact sm_eq x hx y hy
  have sm_fderiv : ∀ x, x ∉ A → fderiv ℝ sm x = ∑ c ∈ S x, fderiv ℝ (bp c) x := by
    intro x hx
    have heq : sm =ᶠ[nhds x] (fun y ↦ ∑ c ∈ S x, bp c y) := by
      filter_upwards [ball_mem_nhds x (r_pos x hx)] with y hy
      exact sm_eq x hx y hy
    rw [heq.fderiv_eq]
    exact fderiv_fun_sum (fun c _ ↦ (bp_cd c).differentiable one_ne_zero x)
  obtain ⟨w, hw⟩ : ∃ w : Z → EuclideanSpace ℝ (Fin n) → ℝ, ∀ c y, w c y = bp c y / sm y :=
    ⟨fun c y ↦ bp c y / sm y, fun _ _ ↦ rfl⟩
  have w_cd : ∀ c x, x ∉ A → ContDiffAt ℝ 1 (w c) x := by
    intro c x hx
    have e : w c = bp c / sm := funext (hw c)
    rw [e]
    exact (bp_cd c).contDiffAt.div (sm_cd x hx) (ne_of_gt (lt_of_lt_of_le one_pos (sm_ge x hx)))
  have w_nonneg : ∀ c x, x ∉ A → 0 ≤ w c x := by
    intro c x hx
    rw [hw]
    exact div_nonneg (bp_nonneg c x) (zero_le_one.trans (sm_ge x hx))
  have w_zero : ∀ x, x ∉ A → ∀ y, dist y x < r x → ∀ c : Z, c ∉ S x → w c y = 0 := by
    intro x hx y hy c hc
    rw [hw, bp_far x hx y hy c hc, zero_div]
  have w_sum : ∀ x, x ∉ A → ∀ y, dist y x < r x → ∑ c ∈ S x, w c y = 1 := by
    intro x hx y hy
    have hyA := notMem_of_near x hx y hy
    simp only [hw, ← Finset.sum_div, ← sm_eq x hx y hy]
    exact div_self (ne_of_gt (lt_of_lt_of_le one_pos (sm_ge y hyA)))
  have w_dsum : ∀ x, x ∉ A → ∑ c ∈ S x, fderiv ℝ (w c) x = 0 := by
    intro x hx
    have heq : (fun y ↦ ∑ c ∈ S x, w c y) =ᶠ[nhds x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ball_mem_nhds x (r_pos x hx)] with y hy
      exact w_sum x hx y hy
    have hh := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_const] at hh
    rw [fderiv_fun_sum (fun c _ ↦ (w_cd c x hx).differentiableAt one_ne_zero)] at hh
    exact hh
  have w_der : ∀ c x, x ∉ A →
      ‖fderiv ℝ (w c) x‖ ≤ ‖fderiv ℝ (bp c) x‖ + ‖fderiv ℝ sm x‖ := by
    intro c x hx
    have hS1 : 1 ≤ sm x := sm_ge x hx
    have hSpos : 0 < sm x := lt_of_lt_of_le one_pos hS1
    have hSi : (sm x)⁻¹ ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hS1
    have hSi2 : (sm x ^ 2)⁻¹ ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (show 1 ≤ sm x ^ 2 by nlinarith)
    have hb := ((bp_cd c).differentiable one_ne_zero x).hasFDerivAt
    have hd := ((sm_cd x hx).differentiableAt one_ne_zero).hasFDerivAt
    have hi := (hasDerivAt_inv hSpos.ne').comp_hasFDerivAt x hd
    have hprod := hb.fun_mul hi
    have hder : fderiv ℝ (w c) x =
        bp c x • (-(sm x ^ 2)⁻¹ • fderiv ℝ sm x) + (sm x)⁻¹ • fderiv ℝ (bp c) x := by
      have e : w c = fun y ↦ bp c y * ((fun t : ℝ ↦ t⁻¹) ∘ sm) y := by
        funext y
        rw [hw, div_eq_mul_inv]
        rfl
      rw [e]
      exact hprod.fderiv
    rw [hder]
    have hb0 := bp_nonneg c x
    have hb1 := bp_le_one c x
    calc ‖bp c x • (-(sm x ^ 2)⁻¹ • fderiv ℝ sm x) + (sm x)⁻¹ • fderiv ℝ (bp c) x‖
        ≤ ‖bp c x • (-(sm x ^ 2)⁻¹ • fderiv ℝ sm x)‖ + ‖(sm x)⁻¹ • fderiv ℝ (bp c) x‖ :=
          norm_add_le _ _
      _ = bp c x * ((sm x ^ 2)⁻¹ * ‖fderiv ℝ sm x‖) + (sm x)⁻¹ * ‖fderiv ℝ (bp c) x‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hb0, norm_neg,
            Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg (sm x))),
            Real.norm_of_nonneg (inv_nonneg.mpr hSpos.le)]
      _ ≤ ‖fderiv ℝ (bp c) x‖ + ‖fderiv ℝ sm x‖ := by
          have h1 := mul_le_mul_of_nonneg_right hSi (norm_nonneg (fderiv ℝ (bp c) x))
          have h2 := mul_le_mul_of_nonneg_right hSi2 (norm_nonneg (fderiv ℝ sm x))
          have h3 := mul_le_mul_of_nonneg_right hb1
            (mul_nonneg (inv_nonneg.mpr (sq_nonneg (sm x))) (norm_nonneg (fderiv ℝ sm x)))
          linarith
  obtain ⟨M, hM, w_dbound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x, x ∉ A →
      ∑ c ∈ S x, ‖fderiv ℝ (w c) x‖ ≤ M / r x := by
    refine ⟨2 * B * ((N : ℝ) + 1) ^ 2, by positivity, fun x hx ↦ ?_⟩
    have hrx := r_pos x hx
    have hT : 0 ≤ 2 * B / r x := by positivity
    have hb' : ∀ c ∈ S x, ‖fderiv ℝ (bp c) x‖ ≤ 2 * B / r x := by
      intro c hc
      have hlow := (r_near x c (((hS x hx).1 c).mp hc)).1
      refine (bp_der c x).trans ?_
      calc B / r c ≤ B / (r x / 2) := div_le_div_of_nonneg_left hB.le (half_pos hrx) hlow
        _ = 2 * B / r x := by ring
    have hcard : ((S x).card : ℝ) ≤ N := by exact_mod_cast (hS x hx).2
    have hsum : ‖fderiv ℝ sm x‖ ≤ (N : ℝ) * (2 * B / r x) := by
      rw [sm_fderiv x hx]
      calc ‖∑ c ∈ S x, fderiv ℝ (bp c) x‖ ≤ ∑ c ∈ S x, ‖fderiv ℝ (bp c) x‖ := norm_sum_le _ _
        _ ≤ ∑ _c ∈ S x, 2 * B / r x := Finset.sum_le_sum hb'
        _ = ((S x).card : ℝ) * (2 * B / r x) := by simp
        _ ≤ (N : ℝ) * (2 * B / r x) := mul_le_mul_of_nonneg_right hcard hT
    have hw' : ∀ c ∈ S x, ‖fderiv ℝ (w c) x‖ ≤ 2 * B / r x + (N : ℝ) * (2 * B / r x) :=
      fun c hc ↦ (w_der c x hx).trans (add_le_add (hb' c hc) hsum)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc ∑ c ∈ S x, ‖fderiv ℝ (w c) x‖
        ≤ ∑ _c ∈ S x, (2 * B / r x + (N : ℝ) * (2 * B / r x)) := Finset.sum_le_sum hw'
      _ = ((S x).card : ℝ) * (2 * B / r x + (N : ℝ) * (2 * B / r x)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * B / r x + (N : ℝ) * (2 * B / r x)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ((N : ℝ) + 1) ^ 2 * (2 * B / r x) := by
          nlinarith [mul_nonneg (add_nonneg hN0 zero_le_one) hT]
      _ = 2 * B * ((N : ℝ) + 1) ^ 2 / r x := by ring
  choose q hqA hqd using fun x ↦ hA.exists_infDist_eq_dist hne x
  have q_le : ∀ x a, a ∈ A → dist x (q x) ≤ dist x a := by
    intro x a ha
    rw [← hqd]
    exact infDist_le_dist_of_mem ha
  have q_pt : ∀ x a, a ∈ A → dist (q x) a ≤ 2 * dist x a := by
    intro x a ha
    have h1 := dist_triangle (q x) x a
    rw [dist_comm (q x) x] at h1
    linarith [q_le x a ha]
  have anchor1 : ∀ x, x ∉ A → ∀ c ∈ S x, dist x (q c) ≤ 2 * infDist x A := by
    intro x hx c hc
    have hc' := ((hS x hx).1 c).mp hc
    have hd := (r_near x c hc').2.2
    have hr' := r_le_inf x
    have hi := infDist_le_infDist_add_dist (s := A) (x := (c : EuclideanSpace ℝ (Fin n))) (y := x)
    have ht := dist_triangle x (c : EuclideanSpace ℝ (Fin n)) (q c)
    rw [dist_comm (c : EuclideanSpace ℝ (Fin n)) x] at hi
    rw [← hqd (c : EuclideanSpace ℝ (Fin n))] at ht
    linarith [infDist_nonneg (x := x) (s := A)]
  have anchor2 : ∀ x, x ∉ A → ∀ a ∈ A, ∀ c ∈ S x, dist (q c) a ≤ 3 * dist x a := by
    intro x hx a ha c hc
    have hd := anchor1 x hx c hc
    have hi := infDist_le_dist_of_mem (x := x) ha
    have ht := dist_triangle (q c) x a
    rw [dist_comm (q c) x] at ht
    linarith
  have convex_le : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset Z)
      (u : Z → ℝ) (v : Z → F) (b : ℝ), (∀ i ∈ s, 0 ≤ u i) → ∑ i ∈ s, u i = 1 →
      (∀ i ∈ s, ‖v i‖ ≤ b) → ‖∑ i ∈ s, u i • v i‖ ≤ b := by
    intro F _ _ s u v b hu hs hv
    calc ‖∑ i ∈ s, u i • v i‖ ≤ ∑ i ∈ s, ‖u i • v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, u i * ‖v i‖ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [norm_smul, Real.norm_of_nonneg (hu i hi)]
      _ ≤ ∑ i ∈ s, u i * b :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hv i hi) (hu i hi)
      _ = b := by rw [← Finset.sum_mul, hs, one_mul]
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ y, g y = if y ∈ A then f y else ∑ᶠ c : Z, w c y * P (q c) y :=
    ⟨fun y ↦ if y ∈ A then f y else ∑ᶠ c : Z, w c y * P (q c) y, fun _ ↦ rfl⟩
  have g_on : ∀ a ∈ A, g a = f a := by
    intro a ha
    rw [hg, ite_eq_left ha]
  have g_near : ∀ x, x ∉ A → ∀ y, dist y x < r x → g y = ∑ c ∈ S x, w c y * P (q c) y := by
    intro x hx y hy
    rw [hg, ite_eq_right (notMem_of_near x hx y hy)]
    apply finsum_eq_sum_of_support_subset
    intro c hc
    by_contra hc'
    apply hc
    change w c y * P (q c) y = 0
    rw [w_zero x hx y hy c hc', zero_mul]
  have g_ev : ∀ x, x ∉ A → g =ᶠ[nhds x] (fun y ↦ ∑ c ∈ S x, w c y * P (q c) y) := by
    intro x hx
    filter_upwards [ball_mem_nhds x (r_pos x hx)] with y hy
    exact g_near x hx y hy
  have g_cd : ∀ x, x ∉ A → ContDiffAt ℝ 1 g x := by
    intro x hx
    have hs : ContDiffAt ℝ 1 (fun y ↦ ∑ c ∈ S x, w c y * P (q c) y) x :=
      ContDiffAt.sum (fun c _ ↦ (w_cd c x hx).mul (P_cd _).contDiffAt)
    exact hs.congr_of_eventuallyEq (g_ev x hx)
  have g_fderiv : ∀ x, x ∉ A → fderiv ℝ g x =
      ∑ c ∈ S x, (w c x • tau (q c) + P (q c) x • fderiv ℝ (w c) x) := by
    intro x hx
    rw [(g_ev x hx).fderiv_eq]
    apply HasFDerivAt.fderiv
    apply HasFDerivAt.fun_sum
    intro c _
    exact ((w_cd c x hx).differentiableAt one_ne_zero).hasFDerivAt.fun_mul (P_deriv _ x)
  have g_sub : ∀ a x, x ∉ A → g x - P a x = ∑ c ∈ S x, w c x * (P (q c) x - P a x) := by
    intro a x hx
    have hx' : dist x x < r x := by
      rw [dist_self]
      exact r_pos x hx
    rw [g_near x hx x hx']
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w_sum x hx x hx', one_mul]
  have g_deriv : ∀ a ∈ A, HasFDerivAt g (tau a) a := by
    intro a ha
    apply HasFDerivAt.of_isLittleO
    apply Asymptotics.IsLittleO.of_bound
    intro eps heps
    have he : 0 < eps / 5 := by positivity
    obtain ⟨delta, hdelta, _hdelta1, hD, hR⟩ := hloc a ha (eps / 5) he
    have haa : dist a a < delta := by
      rw [dist_self]
      exact hdelta
    filter_upwards [ball_mem_nhds a (show 0 < delta / 4 by positivity)] with x hx
    have hxa : dist x a < delta / 4 := hx
    rw [g_on a ha]
    by_cases hxA : x ∈ A
    · rw [g_on x hxA]
      have hr' := hR a ha haa x hxA (by linarith)
      exact hr'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    · have hid : g x - f a - tau a (x - a) = g x - P a x := by
        rw [hPdef a x]
        ring
      rw [hid, g_sub a x hxA]
      have hx' : dist x x < r x := by
        rw [dist_self]
        exact r_pos x hxA
      have key := convex_le ℝ (S x) (fun c ↦ w c x) (fun c ↦ P (q c) x - P a x) (eps * ‖x - a‖)
        (fun c _ ↦ w_nonneg c x hxA) (w_sum x hxA x hx') ?_
      · simpa only [smul_eq_mul] using key
      intro c hc
      have hbA : q c ∈ A := hqA c
      have hba : dist (q c) a ≤ 3 * dist x a := anchor2 x hxA a ha c hc
      have hxb : dist x (q c) ≤ 2 * dist x a :=
        (anchor1 x hxA c hc).trans
          (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem ha) (by norm_num))
      have hbadelta : dist (q c) a < delta := by linarith
      have hDb := hD (q c) hbA hbadelta
      have hr' := hR a ha haa (q c) hbA hbadelta
      have hba' : ‖q c - a‖ ≤ 3 * ‖x - a‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact hba
      have hxb' : ‖x - q c‖ ≤ 2 * ‖x - a‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact hxb
      calc ‖P (q c) x - P a x‖
          ≤ ‖f (q c) - f a - tau a (q c - a)‖ + ‖tau (q c) - tau a‖ * ‖x - q c‖ := P_sub a (q c) x
        _ ≤ (eps / 5) * ‖q c - a‖ + (eps / 5) * ‖x - q c‖ :=
            add_le_add hr' (mul_le_mul_of_nonneg_right hDb (norm_nonneg _))
        _ ≤ (eps / 5) * (3 * ‖x - a‖) + (eps / 5) * (2 * ‖x - a‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hba' he.le)
              (mul_le_mul_of_nonneg_left hxb' he.le)
        _ = eps * ‖x - a‖ := by ring
  have g_fderiv_on : ∀ a ∈ A, fderiv ℝ g a = tau a := fun a ha ↦ (g_deriv a ha).fderiv
  have g_cont : ∀ a ∈ A, ContinuousAt (fderiv ℝ g) a := by
    intro a ha
    apply Metric.continuousAt_iff.mpr
    intro eps heps
    have hK : (0 : ℝ) < 1 + 700 * M := by positivity
    obtain ⟨eta, hetadef⟩ : ∃ eta : ℝ, eta = eps / (2 * (1 + 700 * M)) := ⟨_, rfl⟩
    have heta : 0 < eta := by
      rw [hetadef]
      positivity
    have heq : eta * (1 + 700 * M) = eps / 2 := by
      rw [hetadef]
      field_simp
    have hetaeps : eta ≤ eps / 2 := by nlinarith
    obtain ⟨delta, hdelta, hdelta1, hD, hR⟩ := hloc a ha eta heta
    refine ⟨delta / 4, by positivity, fun {x} hxa ↦ ?_⟩
    rw [g_fderiv_on a ha, dist_eq_norm]
    apply lt_of_le_of_lt (b := eps / 2) ?_ (by linarith)
    by_cases hxA : x ∈ A
    · rw [g_fderiv_on x hxA]
      exact (hD x hxA (by linarith)).trans hetaeps
    · have hrx := r_pos x hxA
      have hbA : q x ∈ A := hqA x
      have hba : dist (q x) a ≤ 2 * dist x a := q_pt x a ha
      have hbadelta : dist (q x) a < delta := by linarith
      have hDb := hD (q x) hbA hbadelta
      have hdx : infDist x A ≤ 1 := by
        have hi := infDist_le_dist_of_mem (x := x) ha
        linarith
      have hscale : infDist x A = 100 * r x := r_scale x hdx
      have hD' : ∀ c ∈ S x, ‖tau (q c) - tau a‖ ≤ eta := by
        intro c hc
        apply hD _ (hqA c)
        have hi := anchor2 x hxA a ha c hc
        linarith
      have hP' : ∀ c ∈ S x, ‖P (q c) x - P (q x) x‖ ≤ 700 * eta * r x := by
        intro c hc
        have hdA : q c ∈ A := hqA c
        have hda : dist (q c) a ≤ 3 * dist x a := anchor2 x hxA a ha c hc
        have hdadelta : dist (q c) a < delta := by linarith
        have hxd : dist x (q c) ≤ 2 * infDist x A := anchor1 x hxA c hc
        have hxb : dist x (q x) = infDist x A := (hqd x).symm
        have hdb : dist (q c) (q x) ≤ 3 * infDist x A := by
          have ht := dist_triangle (q c) x (q x)
          rw [dist_comm (q c) x, hxb] at ht
          linarith
        have hDd : ‖tau (q c) - tau (q x)‖ ≤ 2 * eta := by
          calc ‖tau (q c) - tau (q x)‖ = ‖(tau (q c) - tau a) - (tau (q x) - tau a)‖ := by
                congr 1
                abel
            _ ≤ ‖tau (q c) - tau a‖ + ‖tau (q x) - tau a‖ := norm_sub_le _ _
            _ ≤ eta + eta := add_le_add (hD' c hc) hDb
            _ = 2 * eta := by ring
        have hre := hR (q x) hbA hbadelta (q c) hdA hdadelta
        have hdb' : ‖q c - q x‖ ≤ 3 * infDist x A := by
          rw [← dist_eq_norm]
          exact hdb
        have hxd' : ‖x - q c‖ ≤ 2 * infDist x A := by
          rw [← dist_eq_norm]
          exact hxd
        calc ‖P (q c) x - P (q x) x‖
            ≤ ‖f (q c) - f (q x) - tau (q x) (q c - q x)‖ + ‖tau (q c) - tau (q x)‖ * ‖x - q c‖ :=
              P_sub (q x) (q c) x
          _ ≤ eta * ‖q c - q x‖ + (2 * eta) * ‖x - q c‖ :=
              add_le_add hre (mul_le_mul_of_nonneg_right hDd (norm_nonneg _))
          _ ≤ eta * (3 * infDist x A) + (2 * eta) * (2 * infDist x A) :=
              add_le_add (mul_le_mul_of_nonneg_left hdb' heta.le)
                (mul_le_mul_of_nonneg_left hxd' (by positivity))
          _ = 700 * eta * r x := by
              rw [hscale]
              ring
      have hx' : dist x x < r x := by
        rw [dist_self]
        exact hrx
      have hdecomp : fderiv ℝ g x - tau a =
          (∑ c ∈ S x, w c x • (tau (q c) - tau a)) +
            ∑ c ∈ S x, (P (q c) x - P (q x) x) • fderiv ℝ (w c) x := by
        rw [g_fderiv x hxA]
        simp_rw [smul_sub, sub_smul]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_smul, ← Finset.smul_sum, w_sum x hxA x hx', w_dsum x hxA,
          one_smul, smul_zero, sub_zero]
        abel
      rw [hdecomp]
      calc ‖(∑ c ∈ S x, w c x • (tau (q c) - tau a)) +
            ∑ c ∈ S x, (P (q c) x - P (q x) x) • fderiv ℝ (w c) x‖
          ≤ ‖∑ c ∈ S x, w c x • (tau (q c) - tau a)‖ +
            ‖∑ c ∈ S x, (P (q c) x - P (q x) x) • fderiv ℝ (w c) x‖ := norm_add_le _ _
        _ ≤ eta + (700 * eta * r x) * ∑ c ∈ S x, ‖fderiv ℝ (w c) x‖ := by
            apply add_le_add
            · exact convex_le _ (S x) (fun c ↦ w c x) (fun c ↦ tau (q c) - tau a) eta
                (fun c _ ↦ w_nonneg c x hxA) (w_sum x hxA x hx') hD'
            · calc ‖∑ c ∈ S x, (P (q c) x - P (q x) x) • fderiv ℝ (w c) x‖
                  ≤ ∑ c ∈ S x, ‖(P (q c) x - P (q x) x) • fderiv ℝ (w c) x‖ := norm_sum_le _ _
                _ ≤ ∑ c ∈ S x, (700 * eta * r x) * ‖fderiv ℝ (w c) x‖ := by
                    apply Finset.sum_le_sum
                    intro c hc
                    rw [norm_smul]
                    exact mul_le_mul_of_nonneg_right (hP' c hc) (norm_nonneg _)
                _ = (700 * eta * r x) * ∑ c ∈ S x, ‖fderiv ℝ (w c) x‖ := (Finset.mul_sum ..).symm
        _ ≤ eta + (700 * eta * r x) * (M / r x) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (w_dbound x hxA) (by positivity))
        _ = eta * (1 + 700 * M) := by
            field_simp
        _ = eps / 2 := heq
  refine ⟨g, ?_, fun a ha ↦ ⟨g_on a ha, g_deriv a ha⟩⟩
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ ?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · by_cases hx : x ∈ A
    · exact (g_deriv x hx).differentiableAt
    · exact (g_cd x hx).differentiableAt one_ne_zero
  · by_cases hx : x ∈ A
    · exact g_cont x hx
    · exact (g_cd x hx).continuousAt_fderiv one_ne_zero

theorem c1_approximation_real
    (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0) (hg : LipschitzWith K g)
    (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClosed A ∧ (volume : Measure (EuclideanSpace ℝ (Fin n))) Aᶜ < eps ∧
      ContDiff ℝ 1 h ∧ ∀ x ∈ A, g x = h x ∧ HasFDerivAt g (fderiv ℝ h x) x := by
  have heps2 : 0 < eps / 2 := ENNReal.half_pos heps.ne'
  set D : Set (EuclideanSpace ℝ (Fin n)) := {x | DifferentiableAt ℝ g x}
  have hDm : MeasurableSet D := measurableSet_of_differentiableAt ℝ g
  have hDc : (volume : Measure (EuclideanSpace ℝ (Fin n))) Dᶜ = 0 := ae_iff.1 hg.ae_differentiableAt
  obtain ⟨C, hCc, hCD, hDC, hgC⟩ := lpf_c1r_lusin_closed n D (fderiv ℝ g) hDm
    (measurable_fderiv ℝ g) (eps / 2) heps2
  obtain ⟨A, hAc, hAC, hCA, hrem⟩ := lpf_c1r_uniform_remainder n g K hg C hCc
    (fun x hx ↦ hCD hx) hgC (eps / 2) heps2
  obtain ⟨h, hh, hhA⟩ := lpf_c1r_whitney_extension n A g (fderiv ℝ g) hAc
    hg.continuous.continuousOn (hgC.mono hAC) hrem
  refine ⟨A, h, hAc, ?_, hh, fun x hx ↦ ?_⟩
  · have hsub : Aᶜ ⊆ Dᶜ ∪ (D \ C) ∪ (C \ A) := by
      intro x hxA
      by_cases hxD : x ∈ D
      · by_cases hxC : x ∈ C
        · exact Or.inr ⟨hxC, hxA⟩
        · exact Or.inl (Or.inr ⟨hxD, hxC⟩)
      · exact Or.inl (Or.inl hxD)
    calc (volume : Measure (EuclideanSpace ℝ (Fin n))) Aᶜ ≤ volume (Dᶜ ∪ (D \ C) ∪ (C \ A)) :=
          measure_mono hsub
      _ ≤ volume Dᶜ + volume (D \ C) + volume (C \ A) :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ = volume (D \ C) + volume (C \ A) := by rw [hDc, zero_add]
      _ < eps / 2 + eps / 2 := ENNReal.add_lt_add hDC hCA
      _ = eps := ENNReal.add_halves eps
  · obtain ⟨hhx, hDhx⟩ := hhA x hx
    rw [hDhx.fderiv]
    exact ⟨hhx.symm, DifferentiableAt.hasFDerivAt (hCD (hAC hx))⟩

theorem c1_approximation_eucl
    (n Q : ℕ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (K : ℝ≥0)
    (hu : LipschitzWith K u) (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin n)))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)),
      IsClosed A ∧ (volume : Measure (EuclideanSpace ℝ (Fin n))) Aᶜ < eps ∧
      ContDiff ℝ 1 G ∧ ∀ x ∈ A, u x = G x ∧ HasFDerivAt u (fderiv ℝ G x) x := by
  obtain ⟨delta, hdelta, hdeltaQ⟩ := ENNReal.exists_pos_mul_lt (ENNReal.natCast_ne_top Q) heps.ne'
  have hcomp : ∀ l : Fin Q, ∃ (A : Set (EuclideanSpace ℝ (Fin n)))
      (h : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClosed A ∧ (volume : Measure (EuclideanSpace ℝ (Fin n))) Aᶜ < delta ∧
      ContDiff ℝ 1 h ∧ ∀ x ∈ A, u x l = h x ∧ HasFDerivAt (fun y ↦ u y l) (fderiv ℝ h x) x :=
    fun l ↦ c1_approximation_real n (fun y ↦ u y l) _
      ((EuclideanSpace.proj (𝕜 := ℝ) l).lipschitzWith.comp hu) delta hdelta
  choose A h hA hAdelta hh hAh using hcomp
  have hsum : ∀ y : EuclideanSpace ℝ (Fin Q),
      ∑ l, y l • EuclideanSpace.single l (1 : ℝ) = y := fun y ↦ by
    have hy := (EuclideanSpace.basisFun (Fin Q) ℝ).sum_repr y
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hy
    exact hy
  refine ⟨⋂ l, A l, fun x ↦ ∑ l, h l x • EuclideanSpace.single l (1 : ℝ), isClosed_iInter hA,
    ?_, ContDiff.sum fun l _ ↦ (hh l).smul_const _, ?_⟩
  · rw [compl_iInter]
    calc (volume : Measure (EuclideanSpace ℝ (Fin n))) (⋃ l, (A l)ᶜ)
        ≤ ∑ l, (volume : Measure (EuclideanSpace ℝ (Fin n))) (A l)ᶜ := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _l : Fin Q, delta := Finset.sum_le_sum fun l _ ↦ (hAdelta l).le
      _ = delta * Q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ < eps := hdeltaQ
  · intro x hx
    rw [mem_iInter] at hx
    have hG : HasFDerivAt (fun y ↦ ∑ l, h l y • EuclideanSpace.single l (1 : ℝ))
        (∑ l, (fderiv ℝ (h l) x).smulRight (EuclideanSpace.single l (1 : ℝ))) x :=
      HasFDerivAt.fun_sum fun l _ ↦
        ((hh l).differentiable one_ne_zero x).hasFDerivAt.smul_const _
    have hu' : HasFDerivAt (fun y ↦ ∑ l, u y l • EuclideanSpace.single l (1 : ℝ))
        (∑ l, (fderiv ℝ (h l) x).smulRight (EuclideanSpace.single l (1 : ℝ))) x :=
      HasFDerivAt.fun_sum fun l _ ↦ (hAh l x (hx l)).2.smul_const _
    rw [show (fun y ↦ ∑ l, u y l • EuclideanSpace.single l (1 : ℝ)) = u from
      funext fun y ↦ hsum (u y)] at hu'
    refine ⟨?_, ?_⟩
    · rw [← hsum (u x)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [(hAh l x (hx l)).1]
    · rw [hG.fderiv]
      exact hu'

theorem c1_approximation_local_antilipschitz
    (n Q : ℕ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (w : EuclideanSpace ℝ (Fin n)) (hG : ContDiff ℝ 1 G)
    (hinj : Function.Injective (fderiv ℝ G w)) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ ball w r, ∀ z' ∈ ball w r,
      c * ‖z - z'‖ ≤ ‖G z - G z'‖ := by
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Q) := fderiv ℝ G w
  obtain ⟨K, hKpos, hK⟩ :=
    (LinearMap.injective_iff_antilipschitz (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin Q))).mp hinj
  have hK0 : (0 : ℝ) < K := hKpos
  have hm : ∀ v : EuclideanSpace ℝ (Fin n), (K : ℝ)⁻¹ * ‖v‖ ≤ ‖A v‖ := by
    intro v
    rw [inv_mul_le_iff₀ hK0]
    exact ZeroHomClass.bound_of_antilipschitz (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin Q)) hK v
  set c : ℝ≥0 := K⁻¹ / 2 with hc
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (inv_pos.mpr hKpos) two_pos
  have hcK : (c : ℝ) = (K : ℝ)⁻¹ / 2 := by
    rw [hc, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_two]
  have hstrict : HasStrictFDerivAt G A w := hG.hasStrictFDerivAt one_ne_zero
  obtain ⟨s, hs, happrox⟩ := hstrict.approximates_deriv_on_nhds (c := c) (Or.inr hc0)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, hr, c, hc0, fun z hz z' hz' ↦ ?_⟩
  have h1 : ‖G z - G z' - A (z - z')‖ ≤ c * ‖z - z'‖ := happrox z (hrs hz) z' (hrs hz')
  have h2 := hm (z - z')
  have h3 : ‖A (z - z')‖ ≤ ‖G z - G z'‖ + ‖G z - G z' - A (z - z')‖ := by
    calc ‖A (z - z')‖ = ‖(G z - G z') - (G z - G z' - A (z - z'))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖G z - G z'‖ + ‖G z - G z' - A (z - z')‖ := norm_sub_le _ _
  rw [hcK] at h1 ⊢
  linarith

private theorem lpf_wtc_cat_rescaled_integral_tendsto
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (phi : EuclideanSpace ℝ (Fin Q) → ℝ) (w : EuclideanSpace ℝ (Fin n))
    (hOmega : IsOpen Omega) (hw : w ∈ Omega) (hPhic : Continuous Phi)
    (hdiff : DifferentiableAt ℝ Phi w)
    (hanti : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ Omega, ∀ v' ∈ Omega, c * ‖v - v'‖ ≤ ‖Phi v - Phi v'‖)
    (hJ : Continuous J) (hphi : Continuous phi) (hphic : HasCompactSupport phi) :
    Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ v in Omega, J v * phi (r⁻¹ • (Phi v - Phi w)))
      (𝓝[>] 0) (nhds (∫ s, J w * phi (fderiv ℝ Phi w s))) := by
  obtain ⟨c, hc, hcOmega⟩ := hanti
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 < R ∧ tsupport phi ⊆ closedBall (0 : EuclideanSpace ℝ (Fin Q)) R :=
    hphic.isCompact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨A, hA⟩ : ∃ A, ∀ x, ‖phi x‖ ≤ A := hphi.bounded_above_of_compact_support hphic
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ closedBall w (R / c), ‖J z‖ ≤ B :=
    (isCompact_closedBall w (R / c)).exists_bound_of_continuousOn hJ.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB w (mem_closedBall_self (div_pos hR0 hc).le))
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun r s ↦
    Omega.indicator (fun v ↦ J v * phi (r⁻¹ • (Phi v - Phi w))) (w + r • s) with hF
  have hcov : ∀ r : ℝ, 0 < r →
      ∫ s, F r s = (r ^ n)⁻¹ * ∫ v in Omega, J v * phi (r⁻¹ • (Phi v - Phi w)) := by
    intro r hr
    rw [← integral_indicator hOmega.measurableSet]
    have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ Omega.indicator (fun v ↦ J v * phi (r⁻¹ • (Phi v - Phi w))) (w + x)) r
      (hR := hr.le)
    rw [integral_add_left_eq_self, finrank_euclideanSpace_fin, smul_eq_mul] at h1
    exact h1
  have hmeas : ∀ r : ℝ, AEStronglyMeasurable (F r) volume := by
    intro r
    have hk : Continuous (fun v ↦ J v * phi (r⁻¹ • (Phi v - Phi w))) := by
      have h1 : Continuous (fun v ↦ r⁻¹ • (Phi v - Phi w)) :=
        (hPhic.sub continuous_const).const_smul r⁻¹
      exact hJ.mul (hphi.comp h1)
    have hlin : Measurable (fun s : EuclideanSpace ℝ (Fin n) ↦ w + r • s) :=
      (continuous_const.add (continuous_id.const_smul r)).measurable
    exact ((hk.measurable.indicator hOmega.measurableSet).comp hlin).aestronglyMeasurable
  set bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / c)).indicator (fun _ ↦ B * A) with hbound
  have hdom : ∀ r : ℝ, r ∈ Ioc (0 : ℝ) 1 → ∀ s, ‖F r s‖ ≤ bound s := by
    rintro r ⟨hr0, hr1⟩ s
    by_cases hz : F r s = 0
    · rw [hz, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg hB0 hA0) s
    · have hmemOmega : w + r • s ∈ Omega := by
        by_contra hnot
        exact hz (by simp only [hF, indicator_of_notMem hnot])
      have hFeq : F r s = J (w + r • s) * phi (r⁻¹ • (Phi (w + r • s) - Phi w)) := by
        simp only [hF, indicator_of_mem hmemOmega]
      have hphine : phi (r⁻¹ • (Phi (w + r • s) - Phi w)) ≠ 0 := by
        intro h0; apply hz; rw [hFeq, h0, mul_zero]
      have hinR : ‖r⁻¹ • (Phi (w + r • s) - Phi w)‖ ≤ R := by
        have := hR (subset_tsupport phi hphine)
        simpa [mem_closedBall, dist_zero_right] using this
      have hPhiR : ‖Phi (w + r • s) - Phi w‖ ≤ r * R := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_le_iff₀ hr0] at hinR
        exact hinR
      have hant := hcOmega (w + r • s) hmemOmega w hw
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le] at hant
      have hs : ‖s‖ ≤ R / c := by
        rw [le_div_iff₀ hc]
        have : r * (c * ‖s‖) ≤ r * R := by nlinarith
        nlinarith
      have hsball : s ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / c) := by
        simpa [mem_closedBall, dist_zero_right] using hs
      have hwball : w + r • s ∈ closedBall w (R / c) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr0.le]
        calc r * ‖s‖ ≤ 1 * ‖s‖ := by gcongr
          _ = ‖s‖ := one_mul _
          _ ≤ R / c := hs
      rw [hbound, indicator_of_mem hsball, hFeq, norm_mul]
      exact mul_le_mul (hB _ hwball) (hA _) (norm_nonneg _) hB0
  have hint : Integrable bound volume := by
    rw [hbound]
    exact (integrableOn_const (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := R / c)).ne).integrable_indicator measurableSet_closedBall
  have hlim : ∀ s, Tendsto (fun r ↦ F r s) (𝓝[>] 0) (nhds (J w * phi (fderiv ℝ Phi w s))) := by
    intro s
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
    have hgamma : HasDerivAt (fun t : ℝ ↦ Phi (w + t • s)) (fderiv ℝ Phi w s) 0 := by
      have h0 : w + (0 : ℝ) • s = w := by simp
      exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0.symm
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (Phi (w + t • s) - Phi w)) (𝓝[>] 0)
        (nhds (fderiv ℝ Phi w s)) := by
      simpa using hgamma.tendsto_slope_zero_right
    have hcont : Continuous (fun t : ℝ ↦ w + t • s) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hto : Tendsto (fun t : ℝ ↦ w + t • s) (𝓝[>] 0) (nhds w) := by
      have := hcont.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), w + t • s ∈ Omega := hto (hOmega.mem_nhds hw)
    have hJlim : Tendsto (fun t : ℝ ↦ J (w + t • s)) (𝓝[>] 0) (nhds (J w)) :=
      (hJ.tendsto w).comp hto
    have hphilim : Tendsto (fun t : ℝ ↦ phi (t⁻¹ • (Phi (w + t • s) - Phi w))) (𝓝[>] 0)
        (nhds (phi (fderiv ℝ Phi w s))) := (hphi.tendsto _).comp hslope
    refine (hJlim.mul hphilim).congr' ?_
    filter_upwards [hmem] with t ht
    simp only [hF, indicator_of_mem ht]
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (l := 𝓝[>] (0 : ℝ)) (F := F)
    (f := fun s ↦ J w * phi (fderiv ℝ Phi w s)) bound
    (Eventually.of_forall hmeas)
    (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
        exact Eventually.of_forall (hdom r hr))
    hint (Eventually.of_forall hlim)
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hcov r hr

private theorem lpf_wtc_cat_gram_jacobian_continuous
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q)) (hPhi : ContDiff ℝ 1 Phi) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt (Matrix.of fun i j : Fin n ↦
        inner ℝ (fderiv ℝ Phi v (EuclideanSpace.single i 1))
          (fderiv ℝ Phi v (EuclideanSpace.single j 1))).det) := by
  have hD : Continuous (fderiv ℝ Phi) := hPhi.continuous_fderiv one_ne_zero
  refine Real.continuous_sqrt.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (hD.clm_apply continuous_const).inner (hD.clm_apply continuous_const)

theorem weighted_tangent_blowup_integral_split
    (Q n : ℕ) (M C : Set (EuclideanSpace ℝ (Fin Q)))
    (theta : EuclideanSpace ℝ (Fin Q) → ℝ) (y : EuclideanSpace ℝ (Fin Q))
    (phi : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin Q)) ℝ)
    (hM : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hC : NullMeasurableSet C (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hCM : C ⊆ M)
    (hr : ∃ r : ℝ, 0 < r ∧
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y r) < ∞ ∧
      IntegrableOn theta (M ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ x in M, phi (blowUp y t x) * theta x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
        theta y * ∫ x in C, phi (blowUp y t x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) +
        ∫ x in C, phi (blowUp y t x) * (theta x - theta y)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) +
        ∫ x in M \ C, phi (blowUp y t x) * theta x
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  obtain ⟨r, hr, hCr, hthetar⟩ := hr
  obtain ⟨R, -, hR⟩ := phi.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0
    (0 : EuclideanSpace ℝ (Fin Q))
  obtain ⟨A, hA⟩ := (map_continuous phi).bounded_above_of_compact_support phi.hasCompactSupport
  have hlim : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (nhds 0) := by
    have h : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (nhds 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.mul_const R
  filter_upwards [hlim.eventually (eventually_lt_nhds hr), self_mem_nhdsWithin] with t htR ht
  have hcont : Continuous fun x ↦ phi (blowUp y t x) :=
    (map_continuous phi).comp ((continuous_id.sub continuous_const).const_smul t⁻¹)
  have hzero : ∀ x ∉ closedBall y r, phi (blowUp y t x) = 0 := by
    intro x hx
    by_contra hne
    have hball := hR (subset_tsupport _ (Function.mem_support.2 hne))
    rw [mem_ball_zero_iff, blowUp, norm_smul, norm_inv,
      Real.norm_of_nonneg (le_of_lt ht), inv_mul_lt_iff₀ ht] at hball
    exact hx (mem_closedBall.2 (by rw [dist_eq_norm]; linarith))
  suffices key : ∀ F : EuclideanSpace ℝ (Fin Q) → ℝ, Continuous F → (∀ x, ‖F x‖ ≤ A) →
      (∀ x ∉ closedBall y r, F x = 0) →
      ∫ x in M, F x * theta x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
        theta y * ∫ x in C, F x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) +
          ∫ x in C, F x * (theta x - theta y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) +
            ∫ x in M \ C, F x * theta x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) from
    key _ hcont (fun x ↦ hA _) hzero
  intro F hFc hFA hF0
  generalize (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) = mu at hM hC hCr hthetar ⊢
  have hFthetaM : IntegrableOn (fun x ↦ F x * theta x) M mu := by
    refine IntegrableOn.of_ae_sdiff_eq_zero
      (hthetar.bdd_mul hFc.aestronglyMeasurable (Eventually.of_forall hFA)) hM
      (Eventually.of_forall fun x hx ↦ ?_)
    rw [hF0 x fun h ↦ hx.2 ⟨hx.1, h⟩, zero_mul]
  have hFC : IntegrableOn F C mu :=
    (Measure.integrableOn_of_bounded hCr.ne hFc.aestronglyMeasurable
      (Eventually.of_forall hFA)).of_ae_sdiff_eq_zero hC
        (Eventually.of_forall fun x hx ↦ hF0 x fun h ↦ hx.2 ⟨hx.1, h⟩)
  have hFthetaC : IntegrableOn (fun x ↦ F x * theta x) C mu := hFthetaM.mono_set hCM
  have hFthetaMC : IntegrableOn (fun x ↦ F x * theta x) (M \ C) mu := hFthetaM.mono_set sdiff_subset
  have hthetaF : IntegrableOn (fun x ↦ theta y * F x) C mu := hFC.const_mul _
  have hFd : IntegrableOn (fun x ↦ F x * (theta x - theta y)) C mu :=
    (hFthetaC.sub hthetaF).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have h7 : ∫ x in M, F x * theta x ∂mu =
      ∫ x in C, F x * theta x ∂mu + ∫ x in M \ C, F x * theta x ∂mu := by
    conv_lhs => rw [← union_sdiff_cancel hCM]
    exact setIntegral_union₀ disjoint_sdiff_right.aedisjoint (hM.diff hC) hFthetaC hFthetaMC
  have h8 : ∫ x in C, F x * theta x ∂mu =
      theta y * ∫ x in C, F x ∂mu + ∫ x in C, F x * (theta x - theta y) ∂mu := by
    rw [← integral_const_mul, ← integral_add hthetaF hFd]
    congr 1
    funext x
    ring
  rw [h7, h8]

theorem weighted_tangent_continuity_error_vanishes
    (Q n : ℕ) (C : Set (EuclideanSpace ℝ (Fin Q))) (theta : EuclideanSpace ℝ (Fin Q) → ℝ)
    (y : EuclideanSpace ℝ (Fin Q))
    (phi : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin Q)) ℝ)
    (hC : NullMeasurableSet C (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (htheta : ContinuousWithinAt theta C y)
    (hK : ∃ K : ℝ≥0, ∀ᶠ rho in 𝓝[>] (0 : ℝ),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y rho) ≤
        K * ENNReal.ofReal (rho ^ n)) :
    Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ x in C,
      phi (blowUp y t x) * (theta x - theta y)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) (𝓝[>] 0) (nhds 0) := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨R, hR, hRphi⟩ := phi.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0
    (0 : EuclideanSpace ℝ (Fin Q))
  obtain ⟨A, hA⟩ := (map_continuous phi).bounded_above_of_compact_support phi.hasCompactSupport
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hloc : ∀ t : ℝ, 0 < t → ∀ x, x ∉ closedBall y (t * R) → phi (blowUp y t x) = 0 := by
    intro t ht x hx
    by_contra hne
    have hmem := hRphi (subset_tsupport _ hne)
    rw [mem_ball_zero_iff, blowUp, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos ht, inv_mul_lt_iff₀ ht] at hmem
    exact hx (mem_closedBall.2 ((dist_eq_norm x y).trans_le hmem.le))
  have hRt : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (nhds 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id (x := nhds (0 : ℝ)))).mul_const R
  have hRt' : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hRt, eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos ht hR⟩
  have hKt := hRt'.eventually hK
  rw [Metric.tendsto_nhds]
  intro eps heps
  set c : ℝ := A * K * R ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  set eps1 : ℝ := eps / (2 * (c + 1)) with heps1
  have heps10 : 0 < eps1 := by positivity
  obtain ⟨delta, hdelta, hthetadelta⟩ := Metric.continuousWithinAt_iff.1 htheta eps1 heps10
  filter_upwards [hKt, hRt.eventually (Iio_mem_nhds hdelta), self_mem_nhdsWithin]
    with t htK htdelta ht
  have ht0 : 0 < t := ht
  set mu : Measure (EuclideanSpace ℝ (Fin Q)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
  set f : EuclideanSpace ℝ (Fin Q) → ℝ := fun x ↦ phi (blowUp y t x) * (theta x - theta y) with hf
  set B : Set (EuclideanSpace ℝ (Fin Q)) := closedBall y (t * R)
  have hpt : ∀ᵐ x ∂mu.restrict C, ENNReal.ofReal ‖f x‖ ≤
      B.indicator (fun _ ↦ ENNReal.ofReal (A * eps1)) x := by
    filter_upwards [ae_restrict_mem₀ hC] with x hxC
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxy : dist x y < delta := (mem_closedBall.1 hxB).trans_lt htdelta
      have h1 : ‖theta x - theta y‖ ≤ eps1 := by
        rw [← dist_eq_norm]; exact (hthetadelta hxC hxy).le
      simp only [hf, norm_mul]
      exact mul_le_mul (hA _) h1 (norm_nonneg _) hA0
    · rw [indicator_of_notMem hxB]
      simp [hf, hloc t ht0 x hxB]
  have hlin : ∫⁻ x in C, ENNReal.ofReal ‖f x‖ ∂mu ≤
      ENNReal.ofReal (A * eps1) * (K * ENNReal.ofReal ((t * R) ^ n)) := by
    calc ∫⁻ x in C, ENNReal.ofReal ‖f x‖ ∂mu
        ≤ ∫⁻ x in C, B.indicator (fun _ ↦ ENNReal.ofReal (A * eps1)) x ∂mu := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (A * eps1) * mu (C ∩ B) := by
        rw [lintegral_indicator_const measurableSet_closedBall,
          Measure.restrict_apply measurableSet_closedBall, inter_comm]
      _ ≤ ENNReal.ofReal (A * eps1) * (K * ENNReal.ofReal ((t * R) ^ n)) := by
        gcongr
  have hfin : ENNReal.ofReal (A * eps1) * (K * ENNReal.ofReal ((t * R) ^ n)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top)
  have hnorm : ‖∫ x in C, f x ∂mu‖ ≤ A * eps1 * (K * (t * R) ^ n) := by
    refine (norm_integral_le_lintegral_norm f).trans ?_
    refine (ENNReal.toReal_mono hfin hlin).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal]
  rw [dist_zero_right, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos ht0]
  calc (t ^ n)⁻¹ * ‖∫ x in C, f x ∂mu‖
      ≤ (t ^ n)⁻¹ * (A * eps1 * (K * (t * R) ^ n)) := by gcongr
    _ = c * eps1 := by
      rw [hc, mul_pow]
      field_simp
    _ ≤ (c + 1) * eps1 := by gcongr; linarith
    _ = eps / 2 := by
      rw [heps1]
      field_simp
    _ < eps := by linarith

theorem weighted_tangent_remainder_vanishes
    (Q n : ℕ) (D : Set (EuclideanSpace ℝ (Fin Q))) (theta : EuclideanSpace ℝ (Fin Q) → ℝ)
    (y : EuclideanSpace ℝ (Fin Q))
    (phi : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin Q)) ℝ)
    (hD : NullMeasurableSet D (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (htheta : ∀ x ∈ D, 0 ≤ theta x)
    (hlim : Tendsto (fun rho : ℝ ↦
      (∫⁻ x in D ∩ closedBall y rho, ENNReal.ofReal (theta x)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) / ENNReal.ofReal (rho ^ n))
      (𝓝[>] 0) (nhds 0)) :
    Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ x in D,
      phi (blowUp y t x) * theta x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
      (𝓝[>] 0) (nhds 0) := by
  set mu : Measure (EuclideanSpace ℝ (Fin Q)) := μHE[n]
  obtain ⟨R, hR, hRphi⟩ := phi.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨A, hA⟩ := phi.continuous.bounded_above_of_compact_support phi.hasCompactSupport
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hloc : ∀ t : ℝ, 0 < t → ∀ x, x ∉ closedBall y (t * R) → phi (blowUp y t x) = 0 := by
    intro t ht x hx
    by_contra hne
    have hmem := hRphi (subset_tsupport phi (Function.mem_support.2 hne))
    rw [mem_ball_zero_iff, blowUp, norm_smul, norm_inv,
      Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at hmem
    exact hx (mem_closedBall_iff_norm.2 hmem.le)
  have hTR : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ t * R) (nhds 0) (nhds (0 * R)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hR
  have hq := hlim.comp hTR
  have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫⁻ x in D ∩ closedBall y (t * R), ENNReal.ofReal (theta x) ∂mu) /
        ENNReal.ofReal ((t * R) ^ n) < ⊤ :=
    hq.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hb : Tendsto (fun t : ℝ ↦ A * R ^ n * ((∫⁻ x in D ∩ closedBall y (t * R),
      ENNReal.ofReal (theta x) ∂mu) / ENNReal.ofReal ((t * R) ^ n)).toReal) (𝓝[>] 0) (nhds 0) := by
    have h0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hq).const_mul (A * R ^ n)
    rw [ENNReal.toReal_zero, mul_zero] at h0
    exact h0
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hfin, self_mem_nhdsWithin] with t hqt ht
  have ht' : (0 : ℝ) < t := ht
  have htR : 0 < t * R := mul_pos ht' hR
  set L := ∫⁻ x in D ∩ closedBall y (t * R), ENNReal.ofReal (theta x) ∂mu
  have hLtop : L ≠ ⊤ := by
    intro hLt
    rw [hLt, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hqt
    exact lt_irrefl _ hqt
  have hlint : ∫⁻ x in D, ENNReal.ofReal ‖phi (blowUp y t x) * theta x‖ ∂mu ≤
      ENNReal.ofReal A * L := by
    calc ∫⁻ x in D, ENNReal.ofReal ‖phi (blowUp y t x) * theta x‖ ∂mu
        ≤ ∫⁻ x in D, (closedBall y (t * R)).indicator
            (fun x ↦ ENNReal.ofReal A * ENNReal.ofReal (theta x)) x ∂mu := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ hD] with x hx
          by_cases hxB : x ∈ closedBall y (t * R)
          · simp only [indicator_of_mem hxB]
            rw [← ENNReal.ofReal_mul hA0, norm_mul, Real.norm_of_nonneg (htheta x hx)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hA _) (htheta x hx))
          · rw [hloc t ht' x hxB, zero_mul, norm_zero, ENNReal.ofReal_zero]
            exact zero_le
      _ = ∫⁻ x in D ∩ closedBall y (t * R), ENNReal.ofReal A * ENNReal.ofReal (theta x) ∂mu := by
          rw [lintegral_indicator measurableSet_closedBall,
            Measure.restrict_restrict measurableSet_closedBall, inter_comm (closedBall y (t * R)) D]
      _ = ENNReal.ofReal A * L := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hint : ‖∫ x in D, phi (blowUp y t x) * theta x ∂mu‖ ≤ A * L.toReal := by
    calc ‖∫ x in D, phi (blowUp y t x) * theta x ∂mu‖
        ≤ (∫⁻ x in D, ENNReal.ofReal ‖phi (blowUp y t x) * theta x‖ ∂mu).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ (ENNReal.ofReal A * L).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop) hlint
      _ = A * L.toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0]
  have htn : 0 < t ^ n := pow_pos ht' n
  have hRn : 0 < R ^ n := pow_pos hR n
  rw [norm_mul, norm_inv, Real.norm_of_nonneg htn.le, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (pow_pos htR n).le, mul_pow]
  calc (t ^ n)⁻¹ * ‖∫ x in D, phi (blowUp y t x) * theta x ∂mu‖
      ≤ (t ^ n)⁻¹ * (A * L.toReal) := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 htn.le)
    _ = A * R ^ n * (L.toReal / (t ^ n * R ^ n)) := by
      field_simp [htn.ne', hRn.ne']

theorem blowup_set_integral_image
    (Q n : ℕ) (y : EuclideanSpace ℝ (Fin Q)) (r : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin Q))) (g : EuclideanSpace ℝ (Fin Q) → ℝ) (hr : 0 < r) :
    ∫ z in blowUp y r '' S, g z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      (r ^ n)⁻¹ * ∫ x in S, g (blowUp y r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
  let e : EuclideanSpace ℝ (Fin Q) ≃ₜ EuclideanSpace ℝ (Fin Q) :=
    (Homeomorph.addRight (-y)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have he : (e : EuclideanSpace ℝ (Fin Q) → EuclideanSpace ℝ (Fin Q)) = blowUp y r := by
    funext x
    simp [e, blowUp, sub_eq_add_neg]
  have hemb : MeasurableEmbedding (blowUp y r) := he ▸ e.measurableEmbedding
  have hmp : MeasurePreserving (blowUp y r)
      (ENNReal.ofReal ((r ^ n)⁻¹) • (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) μHE[n] := by
    refine ⟨hemb.measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hemb.measurable hB, Measure.smul_apply]
    have hpre : blowUp y r ⁻¹' B = (fun z ↦ y + z) '' ((fun z ↦ r • z) '' B) := by
      ext x
      simp only [mem_preimage, mem_image, blowUp]
      constructor
      · intro hx
        exact ⟨r • r⁻¹ • (x - y), ⟨r⁻¹ • (x - y), hx, rfl⟩, by
          rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
      · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
        rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    rw [hpre, Isometry.euclideanHausdorffMeasure_image (isometry_add_left y), Set.image_smul,
      Measure.euclideanHausdorffMeasure_smul₀ n hr.ne' B, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    have hc : ENNReal.ofReal ((r ^ n)⁻¹) * ((‖r‖₊ ^ n : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_pow,
        coe_nnnorm, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (pow_ne_zero n hr.ne'),
        ENNReal.ofReal_one]
    rw [hc, one_mul]
  rw [hmp.setIntegral_image_emb hemb g S, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem chart_image_measurable_locally_finite
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (hOmega : IsOpen Omega) (hPhi : ContDiff ℝ 1 Phi)
    (hanti : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega, ∀ w' ∈ Omega, c * ‖w - w'‖ ≤ ‖Phi w - Phi w'‖) :
    MeasurableSet (Phi '' Omega) ∧ ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (Phi '' Omega ∩ K) < ∞ := by
  obtain ⟨c, hc, hcPhi⟩ := hanti
  refine ⟨?_, fun K hK ↦ ?_⟩
  · refine hOmega.measurableSet.image_of_continuousOn_injOn hPhi.continuous.continuousOn
      fun w hw w' hw' h ↦ ?_
    have h0 := hcPhi w hw w' hw'
    rw [h, sub_self, norm_zero] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h0 hc))
  · rcases (Phi '' Omega ∩ K).eq_empty_or_nonempty with h | ⟨_, ⟨w0, hw0, rfl⟩, hw0K⟩
    · rw [h, measure_empty]
      exact ENNReal.zero_lt_top
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hK.isBounded
    have hsub : Phi '' Omega ∩ K ⊆ Phi '' closedBall w0 (D / c) := by
      rintro _ ⟨⟨v, hv, rfl⟩, hvK⟩
      refine ⟨v, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hc, mul_comm]
      exact (hcPhi v hv w0 hw0).trans ((dist_eq_norm (Phi v) (Phi w0)).symm.trans_le (hD hvK hw0K))
    obtain ⟨C, hC⟩ := (isCompact_closedBall w0 (D / c)).exists_bound_of_continuousOn
      (hPhi.continuous_fderiv one_ne_zero).continuousOn
    have hLip : LipschitzOnWith (Real.toNNReal C) Phi (closedBall w0 (D / c)) :=
      (convex_closedBall w0 (D / c)).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ ↦ hPhi.differentiable one_ne_zero x)
        (fun x hx ↦ by
          rw [← NNReal.coe_le_coe, coe_nnnorm]
          exact (hC x hx).trans (Real.le_coe_toNNReal C))
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((hLip.hausdorffMeasure_image_le n.cast_nonneg).trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg n.cast_nonneg ENNReal.coe_ne_top)
      (isCompact_closedBall w0 (D / c)).measure_lt_top

private theorem lpf_wtc_caf_lipschitz_localization
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin Q)))
    (hOmega : IsOpen Omega) (hPhi : ContDiff ℝ 1 Phi)
    (hanti : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega, ∀ w' ∈ Omega, c * ‖w - w'‖ ≤ ‖Phi w - Phi w'‖)
    (hK : IsCompact K) :
    ∃ (s : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ≥0), IsOpen s ∧ s ⊆ Omega ∧
      Omega ∩ Phi ⁻¹' K ⊆ s ∧ Bornology.IsBounded s ∧ LipschitzOnWith L Phi s := by
  obtain ⟨c, hc, hcPhi⟩ := hanti
  rcases (Omega ∩ Phi ⁻¹' K).eq_empty_or_nonempty with h | ⟨w0, hw0, hw0K⟩
  · exact ⟨∅, 0, isOpen_empty, empty_subset Omega, h.subset, Bornology.isBounded_empty,
      lipschitzOnWith_empty 0 Phi⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hK.isBounded
  obtain ⟨C, hC⟩ := (isCompact_closedBall w0 (D / c + 1)).exists_bound_of_continuousOn
    (hPhi.continuous_fderiv one_ne_zero).continuousOn
  have hLip : LipschitzOnWith (Real.toNNReal C) Phi (closedBall w0 (D / c + 1)) :=
    (convex_closedBall w0 (D / c + 1)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ ↦ hPhi.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hC x hx).trans (Real.le_coe_toNNReal C))
  refine ⟨Omega ∩ ball w0 (D / c + 1), Real.toNNReal C, hOmega.inter isOpen_ball,
    inter_subset_left, fun v ⟨hv, hvK⟩ ↦ ⟨hv, ?_⟩, isBounded_ball.subset inter_subset_right,
    hLip.mono (inter_subset_right.trans ball_subset_closedBall)⟩
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (lt_add_one (D / c))
  rw [le_div_iff₀ hc, mul_comm]
  exact (hcPhi v hv w0 hw0).trans ((dist_eq_norm (Phi v) (Phi w0)).symm.trans_le (hD hvK hw0K))

private theorem lpf_wtc_caf_signed_of_lintegral
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega s : Set (EuclideanSpace ℝ (Fin n))) (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin Q) → ℝ)
    (hOmega : IsOpen Omega) (hs : IsOpen s) (hsOmega : s ⊆ Omega)
    (hsb : Bornology.IsBounded s) (hPhi : Continuous Phi) (hinj : InjOn Phi Omega)
    (hJ : Continuous J) (hJ0 : ∀ v, 0 ≤ J v) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hsupp : Omega ∩ Phi ⁻¹' tsupport h ⊆ s)
    (H : ∀ g : EuclideanSpace ℝ (Fin Q) → ℝ≥0∞, Measurable g →
      ∫⁻ y in Phi '' s, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
        ∫⁻ v in s, ENNReal.ofReal (J v) * g (Phi v) ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫ x in Phi '' Omega, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫ v in Omega, J v * h (Phi v) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hvan : ∀ v ∈ Omega \ s, h (Phi v) = 0 := fun v hv ↦
    image_eq_zero_of_notMem_tsupport fun hK ↦ hv.2 (hsupp ⟨hv.1, hK⟩)
  obtain ⟨C, hC⟩ := hsb.isCompact_closure.exists_bound_of_continuousOn hJ.continuousOn
  have hJC : ∀ v ∈ s, ‖J v‖ ≤ C := fun v hv ↦ hC v (subset_closure hv)
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hhc
  have hvol : volume s < ∞ := hsb.measure_lt_top
  have hfin : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (Phi '' s) < ∞ := by
    have h1 := H (fun _ ↦ 1) measurable_const
    rw [setLIntegral_one] at h1
    rw [h1]
    calc ∫⁻ v in s, ENNReal.ofReal (J v) * 1 ∂volume
        ≤ ∫⁻ _ in s, ENNReal.ofReal C ∂volume :=
          setLIntegral_mono measurable_const fun v hv ↦ by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hJC v hv))
      _ = ENNReal.ofReal C * volume s := setLIntegral_const s _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  have hint1 : IntegrableOn h (Phi '' s) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) :=
    Measure.integrableOn_of_bounded hfin.ne hh.aestronglyMeasurable (ae_of_all _ hM)
  have hint2 : IntegrableOn (fun v ↦ J v * h (Phi v)) s volume := by
    refine Measure.integrableOn_of_bounded (M := C * M) hvol.ne
      (hJ.mul (hh.comp hPhi)).aestronglyMeasurable
      (ae_restrict_of_forall_mem hs.measurableSet fun v hv ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg' (hJC v hv) (hM _) (norm_nonneg _)
      ((norm_nonneg _).trans (hJC v hv))
  have ePos : ∫⁻ y in Phi '' s, ENNReal.ofReal (h y)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫⁻ v in s, ENNReal.ofReal (J v * h (Phi v)) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [H (fun y ↦ ENNReal.ofReal (h y)) (ENNReal.measurable_ofReal.comp hh.measurable)]
    exact lintegral_congr fun v ↦ (ENNReal.ofReal_mul (hJ0 v)).symm
  have eNeg : ∫⁻ y in Phi '' s, ENNReal.ofReal (-h y)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫⁻ v in s, ENNReal.ofReal (-(J v * h (Phi v)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [H (fun y ↦ ENNReal.ofReal (-h y)) (ENNReal.measurable_ofReal.comp hh.measurable.neg)]
    exact lintegral_congr fun v ↦ by rw [← mul_neg, ENNReal.ofReal_mul (hJ0 v)]
  have key : ∫ x in Phi '' s, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫ v in s, J v * h (Phi v) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint1,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint2, ePos, eNeg]
  have eOmega : ∫ v in Omega, J v * h (Phi v) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ∫ v in s, J v * h (Phi v) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hOmega.measurableSet hsOmega fun v hv ↦ by
      rw [hvan v hv, mul_zero]
  have ePhiOmega : ∫ x in Phi '' Omega, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫ x in Phi '' s, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hOmega.measurableSet.image_of_continuousOn_injOn hPhi.continuousOn hinj) (image_mono hsOmega) ?_
    rintro _ ⟨⟨v, hv, rfl⟩, hvs⟩
    exact hvan v ⟨hv, fun hvs' ↦ hvs (mem_image_of_mem Phi hvs')⟩
  rw [ePhiOmega, eOmega, key]

theorem chart_area_formula
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (hOmega : IsOpen Omega) (hPhi : ContDiff ℝ 1 Phi)
    (hanti : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega, ∀ w' ∈ Omega, c * ‖w - w'‖ ≤ ‖Phi w - Phi w'‖)
    (h : EuclideanSpace ℝ (Fin Q) → ℝ) (hh : Continuous h) (hsupp : HasCompactSupport h) :
    ∫ x in Phi '' Omega, h x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫ v in Omega, Real.sqrt (Matrix.of fun i j : Fin n ↦
        inner ℝ (fderiv ℝ Phi v (EuclideanSpace.single i 1))
          (fderiv ℝ Phi v (EuclideanSpace.single j 1))).det * h (Phi v) := by
  set J : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ Real.sqrt (Matrix.of fun i j : Fin n ↦
    inner ℝ (fderiv ℝ Phi v (EuclideanSpace.single i 1))
      (fderiv ℝ Phi v (EuclideanSpace.single j 1))).det with hJ
  have hJdet : ∀ v, J v = (fderiv ℝ Phi v).normDet := by
    intro v
    have hgram := LinearMap.normDet_sq_eq_det_gram (fderiv ℝ Phi v).toLinearMap
      (EuclideanSpace.basisFun (Fin n) ℝ)
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe] at hgram
    rw [hJ]
    change Real.sqrt (Matrix.gram ℝ fun i : Fin n ↦
      fderiv ℝ Phi v (EuclideanSpace.single i 1)).det = _
    rw [← hgram]
    exact Real.sqrt_sq (LinearMap.normDet_nonneg _)
  have hJcont : Continuous J := by
    have hD : Continuous fun v ↦ fderiv ℝ Phi v := hPhi.continuous_fderiv one_ne_zero
    have hcol : ∀ i : Fin n, Continuous fun v ↦ fderiv ℝ Phi v (EuclideanSpace.single i 1) :=
      fun i ↦ hD.clm_apply continuous_const
    exact Real.continuous_sqrt.comp
      (continuous_matrix fun i j ↦ (hcol i).inner (hcol j)).matrix_det
  have hJnonneg : ∀ v, 0 ≤ J v := fun _ ↦ Real.sqrt_nonneg _
  have hinj : InjOn Phi Omega := by
    obtain ⟨c, hc, hcPhi⟩ := hanti
    intro w hw w' hw' hww'
    have hle := hcPhi w hw w' hw'
    rw [hww', sub_self, norm_zero] at hle
    have h0 : ‖w - w'‖ ≤ 0 := by
      by_contra hpos
      exact absurd hle (not_le.2 (mul_pos hc (lt_of_not_ge hpos)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  obtain ⟨s, L, hs, hsOmega, hcover, hsb, hLip⟩ :=
    lpf_wtc_caf_lipschitz_localization Q n Phi Omega (tsupport h) hOmega hPhi hanti hsupp
  have hlint : ∀ g : EuclideanSpace ℝ (Fin Q) → ℝ≥0∞, Measurable g →
      ∫⁻ y in Phi '' s, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
        ∫⁻ v in s, ENNReal.ofReal (J v) * g (Phi v)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    intro g hg
    have hinjs : InjOn Phi s := hinj.mono hsOmega
    have hsm : MeasurableSet s := hs.measurableSet
    have harea := weighted_area_formula_lipschitzOn_fiber_sum
      hsm.nullMeasurableSet hLip (w := fun v ↦ g (Phi v))
      (hg.comp hPhi.continuous.measurable).aemeasurable.restrict
    rw [finrank_euclideanSpace_fin] at harea
    have hfib : ∀ y, weightedFiberSum s Phi (fun v ↦ g (Phi v)) y =
        (Phi '' s).indicator g y := by
      intro y
      unfold weightedFiberSum fiber
      by_cases hy : y ∈ Phi '' s
      · obtain ⟨x, hx, rfl⟩ := hy
        rw [indicator_of_mem (mem_image_of_mem Phi hx),
          tsum_eq_single (⟨x, hx, rfl⟩ : {x' // x' ∈ s ∧ Phi x' = Phi x})]
        intro z hz
        exact absurd (Subtype.ext (hinjs z.2.1 hx z.2.2)) hz
      · rw [indicator_of_notMem hy]
        have : IsEmpty {x' // x' ∈ s ∧ Phi x' = y} := ⟨fun z ↦ hy ⟨z.1, z.2.1, z.2.2⟩⟩
        exact tsum_empty
    simp_rw [hfib] at harea
    rw [lintegral_indicator (hsm.image_of_continuousOn_injOn hPhi.continuous.continuousOn hinjs)]
      at harea
    rw [harea]
    refine setLIntegral_congr_fun hsm fun v hv ↦ ?_
    simp only [areaJacobianWithin, fderivWithin_of_isOpen hs hv, hJdet v]
  exact lpf_wtc_caf_signed_of_lintegral Q n Phi Omega s J h hOmega hs hsOmega hsb hPhi.continuous
    hinj hJcont hJnonneg hh hsupp hcover hlint

theorem chart_approx_tangent
    (Q n : ℕ) (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (hOmega : IsOpen Omega) (hPhi : ContDiff ℝ 1 Phi)
    (hanti : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega, ∀ w' ∈ Omega, c * ‖w - w'‖ ≤ ‖Phi w - Phi w'‖)
    (w : EuclideanSpace ℝ (Fin n)) (hw : w ∈ Omega) :
    HasApproximateTangentSpaceAt n (Phi '' Omega) (Phi w)
      (LinearMap.range (fderiv ℝ Phi w).toLinearMap) := by
  obtain ⟨c, hc, hcOmega⟩ := hanti
  have hdiff : DifferentiableAt ℝ Phi w := hPhi.differentiable one_ne_zero w
  have hlow : ∀ s : EuclideanSpace ℝ (Fin n), c * ‖s‖ ≤ ‖fderiv ℝ Phi w s‖ :=
    chart_fderiv_lower_bound Q n Phi Omega c w hOmega hw hdiff hcOmega
  have hinj : Function.Injective (fderiv ℝ Phi w) := by
    intro s s' hss'
    have h := hlow (s - s')
    rw [map_sub, hss', sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (s - s')]))
  refine ⟨?_, fun f ↦ ?_⟩
  · exact (LinearMap.finrank_range_of_inj (f := (fderiv ℝ Phi w).toLinearMap) hinj).trans
      finrank_euclideanSpace_fin
  have hT : ∫ y in (LinearMap.range (fderiv ℝ Phi w).toLinearMap : Set (EuclideanSpace ℝ (Fin Q))),
        f y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      ∫ s, Real.sqrt (Matrix.of fun i j : Fin n ↦
          inner ℝ (fderiv ℝ Phi w (EuclideanSpace.single i 1))
            (fderiv ℝ Phi w (EuclideanSpace.single j 1))).det * f (fderiv ℝ Phi w s) := by
    have h := chart_area_formula Q n (fderiv ℝ Phi w) univ isOpen_univ
      (fderiv ℝ Phi w).contDiff
      ⟨c, hc, fun v _ v' _ ↦ by rw [← map_sub (fderiv ℝ Phi w)]; exact hlow (v - v')⟩
      f f.continuous f.hasCompactSupport
    simp only [image_univ, Measure.restrict_univ, ContinuousLinearMap.fderiv] at h
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [hT]
  refine (lpf_wtc_cat_rescaled_integral_tendsto Q n Phi Omega
    (fun v ↦ Real.sqrt (Matrix.of fun i j : Fin n ↦
      inner ℝ (fderiv ℝ Phi v (EuclideanSpace.single i 1))
        (fderiv ℝ Phi v (EuclideanSpace.single j 1))).det) f w hOmega hw hPhi.continuous hdiff
    ⟨c, hc, hcOmega⟩ (lpf_wtc_cat_gram_jacobian_continuous Q n Phi hPhi) f.continuous
    f.hasCompactSupport).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let e : EuclideanSpace ℝ (Fin Q) ≃ₜ EuclideanSpace ℝ (Fin Q) :=
    (Homeomorph.addRight (-Phi w)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have he : (e : EuclideanSpace ℝ (Fin Q) → EuclideanSpace ℝ (Fin Q)) = blowUp (Phi w) r := by
    funext x
    simp [e, blowUp, sub_eq_add_neg]
  have hcont : Continuous fun x ↦ f (blowUp (Phi w) r x) := by
    rw [← he]
    exact f.continuous.comp e.continuous
  have hsupp : HasCompactSupport fun x ↦ f (blowUp (Phi w) r x) := by
    rw [← he]
    exact f.hasCompactSupport.comp_homeomorph e
  rw [blowup_set_integral_image Q n (Phi w) r (Phi '' Omega) f hr,
    chart_area_formula Q n Phi Omega hOmega hPhi ⟨c, hc, hcOmega⟩ _ hcont hsupp]
  rfl

theorem lusin_compact_pieces
    (Q n : ℕ) (V M : Set (EuclideanSpace ℝ (Fin Q))) (theta : EuclideanSpace ℝ (Fin Q) → ℝ)
    (hV : IsOpen V) (hMV : M ⊆ V)
    (hM : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (htheta : ∀ y ∈ M, 0 < theta y)
    (hint : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
      IntegrableOn theta (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) :
    ∃ C : ℕ → Set (EuclideanSpace ℝ (Fin Q)), (∀ k, IsCompact (C k)) ∧ (∀ k, C k ⊆ M) ∧
      (∀ k, ContinuousOn theta (C k)) ∧
      (∀ k, (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C k) < ∞) ∧
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (M \ ⋃ k, C k) = 0 := by
  set mu : Measure (EuclideanSpace ℝ (Fin Q)) := μHE[n]
  obtain ⟨F, hFc, hFV, hFU, hFmono⟩ := hV.exists_iUnion_isClosed
  set K : ℕ → Set (EuclideanSpace ℝ (Fin Q)) := fun i ↦ F i ∩ closedBall 0 i
  have hKc : ∀ i, IsCompact (K i) := fun i ↦ (isCompact_closedBall 0 (i : ℝ)).inter_left (hFc i)
  have hKV : ∀ i, K i ⊆ V := fun i ↦ inter_subset_left.trans (hFV i)
  have hcover : ∀ x ∈ V, ∃ i, x ∈ K i := by
    intro x hx
    rw [← hFU] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    exact ⟨max i j, hFmono (le_max_left i j) hi,
      mem_closedBall_zero_iff.2 (hj.trans (Nat.cast_le.2 (le_max_right i j)))⟩
  have lusin : ∀ (E : Set (EuclideanSpace ℝ (Fin Q))) (g : EuclideanSpace ℝ (Fin Q) → ℝ),
      MeasurableSet E → mu E ≠ ∞ → Measurable g →
      ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin Q)), (∀ l, IsClosed (G l)) ∧ (∀ l, G l ⊆ E) ∧
        (∀ l, ContinuousOn g (G l)) ∧ mu (E \ ⋃ l, G l) = 0 := by
    intro E g hE hmuE hg
    have : IsFiniteMeasure (mu.restrict E) := isFiniteMeasure_restrict.2 hmuE
    have step : ∀ S : Set (EuclideanSpace ℝ (Fin Q)), MeasurableSet S → ∀ delta : ℝ≥0∞, delta ≠ 0 →
        ∃ H, IsClosed H ∧ H ⊆ E ∧ mu (E \ H) < delta ∧ ∃ O, IsOpen O ∧ S ∩ H = O ∩ H := by
      intro S hS delta hdelta
      have hdelta2 : delta / 2 ≠ 0 := (ENNReal.half_pos hdelta).ne'
      obtain ⟨H1, hH1S, hH1c, hH1⟩ :=
        (hE.inter hS).exists_isClosed_sdiff_lt (μ := mu.restrict E) (measure_ne_top _ _) hdelta2
      obtain ⟨H2, hH2S, hH2c, hH2⟩ :=
        (hE.diff hS).exists_isClosed_sdiff_lt (μ := mu.restrict E) (measure_ne_top _ _) hdelta2
      refine ⟨H1 ∪ H2, hH1c.union hH2c,
        union_subset (hH1S.trans inter_subset_left) (hH2S.trans sdiff_subset), ?_,
        H2ᶜ, hH2c.isOpen_compl, ?_⟩
      · calc mu (E \ (H1 ∪ H2)) ≤ mu ((E ∩ S) \ H1 ∪ (E \ S) \ H2) := by
              refine measure_mono fun x hx ↦ ?_
              by_cases hxS : x ∈ S
              · exact Or.inl ⟨⟨hx.1, hxS⟩, fun h ↦ hx.2 (Or.inl h)⟩
              · exact Or.inr ⟨⟨hx.1, hxS⟩, fun h ↦ hx.2 (Or.inr h)⟩
          _ ≤ mu ((E ∩ S) \ H1) + mu ((E \ S) \ H2) := measure_union_le _ _
          _ = mu.restrict E ((E ∩ S) \ H1) + mu.restrict E ((E \ S) \ H2) := by
              rw [Measure.restrict_eq_self _ (sdiff_subset.trans inter_subset_left),
                Measure.restrict_eq_self _ (sdiff_subset.trans sdiff_subset)]
          _ < delta / 2 + delta / 2 := ENNReal.add_lt_add hH1 hH2
          _ = delta := ENNReal.add_halves delta
      · ext x
        constructor
        · rintro ⟨hxS, hxH⟩
          exact ⟨fun h ↦ (hH2S h).2 hxS, hxH⟩
        · rintro ⟨hxO, hxH | hxH⟩
          · exact ⟨(hH1S hxH).2, Or.inl hxH⟩
          · exact absurd hxH hxO
    have piece : ∀ eps : ℝ≥0∞, eps ≠ 0 →
        ∃ H, IsClosed H ∧ H ⊆ E ∧ mu (E \ H) < eps ∧ ContinuousOn g H := by
      intro eps heps
      obtain ⟨delta, hdeltapos, hdeltasum⟩ := ENNReal.exists_pos_sum_of_countable heps (ℚ × Bool)
      set S : ℚ × Bool → Set (EuclideanSpace ℝ (Fin Q)) := fun p ↦
        bif p.2 then g ⁻¹' Ioi (p.1 : ℝ) else g ⁻¹' Iio (p.1 : ℝ)
      have hS : ∀ p, MeasurableSet (S p) := by
        rintro ⟨q, b⟩
        cases b
        · exact hg measurableSet_Iio
        · exact hg measurableSet_Ioi
      choose H hHc hHE hHmu O hOo hSO using fun p ↦
        step (S p) (hS p) (delta p) (ENNReal.coe_ne_zero.2 (hdeltapos p).ne')
      refine ⟨⋂ p, H p, isClosed_iInter hHc, (iInter_subset _ (0, true)).trans (hHE _), ?_, ?_⟩
      · calc mu (E \ ⋂ p, H p) = mu (⋃ p, E \ H p) := by rw [sdiff_iInter]
          _ ≤ ∑' p, mu (E \ H p) := measure_iUnion_le _
          _ ≤ ∑' p, (delta p : ℝ≥0∞) := ENNReal.tsum_le_tsum fun p ↦ (hHmu p).le
          _ < eps := hdeltasum
      · intro x hx
        have hxH : ∀ p, x ∈ H p := mem_iInter.1 hx
        have key : ∀ p, x ∈ S p → ∀ᶠ y in 𝓝[⋂ p, H p] x, y ∈ S p := by
          intro p hxp
          have hxO : x ∈ O p := ((hSO p).subset ⟨hxp, hxH p⟩).1
          filter_upwards [mem_nhdsWithin_of_mem_nhds ((hOo p).mem_nhds hxO),
            self_mem_nhdsWithin] with y hyO hyH
          exact ((hSO p).symm.subset ⟨hyO, mem_iInter.1 hyH p⟩).1
        refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · obtain ⟨q, haq, hqx⟩ := exists_rat_btwn ha
          filter_upwards [key (q, true) hqx] with y hy
          exact haq.trans hy
        · obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hb
          filter_upwards [key (q, false) hxq] with y hy
          exact lt_trans hy hqb
    choose G hGc hGE hGmu hGcont using fun l : ℕ ↦
      piece ((l : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top l))
    refine ⟨G, hGc, hGE, hGcont, ?_⟩
    by_contra h
    obtain ⟨l, hl⟩ := ENNReal.exists_inv_nat_lt h
    exact lt_asymm (hl.trans_le (measure_mono (sdiff_subset_sdiff_right (subset_iUnion G l))))
      (hGmu l)
  have hMU : M = ⋃ i, M ∩ K i := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ (hcover x (hMV hx)).imp fun i hi ↦ ⟨hx, hi⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hthetam : AEMeasurable theta (mu.restrict M) := by
    rw [hMU]
    exact aemeasurable_iUnion_iff.2 fun i ↦ Integrable.aemeasurable (hint (K i) (hKc i) (hKV i))
  set g := hthetam.mk theta
  have hg : Measurable g := hthetam.measurable_mk
  have hbad : mu {x | ¬(x ∈ M → theta x = g x)} = 0 :=
    ae_iff.1 ((ae_restrict_iff'₀ hM).1 hthetam.ae_eq_mk)
  obtain ⟨Z, hZsub, hZm, hZ0⟩ := exists_measurable_superset_of_null hbad
  obtain ⟨B0, hB0M, hB0m, hB0ae⟩ := hM.exists_measurable_subset_ae_eq
  set B := B0 \ Z
  have hBm : MeasurableSet B := hB0m.diff hZm
  have hBM : B ⊆ M := sdiff_subset.trans hB0M
  have hthetagB : ∀ x ∈ B, theta x = g x := fun x hx ↦ by
    by_contra h
    exact hx.2 (hZsub fun hh ↦ h (hh (hBM hx)))
  have hMB : mu (M \ B) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (ae_eq_set.1 hB0ae).2 hZ0)
    by_cases hxB0 : x ∈ B0
    · exact Or.inr (by_contra fun hz ↦ hx.2 ⟨hxB0, hz⟩)
    · exact Or.inl ⟨hx.1, hxB0⟩
  set E : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin Q)) :=
    fun i j ↦ B ∩ K i ∩ g ⁻¹' Ioi ((j : ℝ) + 1)⁻¹
  have hEm : ∀ i j, MeasurableSet (E i j) := fun i j ↦
    (hBm.inter (hKc i).isClosed.measurableSet).inter (hg measurableSet_Ioi)
  have hEfin : ∀ i j, mu (E i j) ≠ ∞ := by
    intro i j htop
    have hc : ENNReal.ofReal ((j : ℝ) + 1)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hle : ENNReal.ofReal ((j : ℝ) + 1)⁻¹ * mu (E i j) ≤
        ∫⁻ x in M ∩ K i, ‖theta x‖ₑ ∂mu :=
      calc ENNReal.ofReal ((j : ℝ) + 1)⁻¹ * mu (E i j)
          = ∫⁻ _ in E i j, ENNReal.ofReal ((j : ℝ) + 1)⁻¹ ∂mu := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in E i j, ‖theta x‖ₑ ∂mu := setLIntegral_mono' (hEm i j) fun x hx ↦ by
            rw [Real.enorm_eq_ofReal_abs, hthetagB x hx.1.1]
            exact ENNReal.ofReal_le_ofReal (hx.2.le.trans (le_abs_self _))
        _ ≤ ∫⁻ x in M ∩ K i, ‖theta x‖ₑ ∂mu :=
            lintegral_mono_set fun x hx ↦ ⟨hBM hx.1.1, hx.1.2⟩
    have hlt := hle.trans_lt (hint (K i) (hKc i) (hKV i)).2
    rw [htop, ENNReal.mul_top hc] at hlt
    exact lt_irrefl _ hlt
  choose G hGc hGE hGcont hGnull using fun i j ↦ lusin (E i j) g (hEm i j) (hEfin i j) hg
  refine ⟨fun k ↦ G k.unpair.1 k.unpair.2.unpair.1 k.unpair.2.unpair.2, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact (hKc _).of_isClosed_subset (hGc _ _ _)
      ((hGE _ _ _).trans (inter_subset_left.trans inter_subset_right))
  · exact (hGE _ _ _).trans (inter_subset_left.trans (inter_subset_left.trans hBM))
  · exact (hGcont _ _ _).congr fun x hx ↦ hthetagB x ((hGE _ _ _) hx).1.1
  · exact (measure_mono (hGE _ _ _)).trans_lt (lt_top_iff_ne_top.2 (hEfin _ _))
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hMB
      (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ hGnull i j))
    obtain ⟨hxM, hxC⟩ := hx
    by_cases hxB : x ∈ B
    · right
      obtain ⟨i, hi⟩ := hcover x (hMV hxM)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt ((hthetagB x hxB) ▸ htheta x hxM)
      refine mem_iUnion₂.2 ⟨i, j, ⟨⟨hxB, hi⟩, by simpa [one_div] using hj⟩, fun hxG ↦ hxC ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hxG
      exact mem_iUnion.2 ⟨Nat.pair i (Nat.pair j l), by simpa [Nat.unpair_pair] using hl⟩
    · exact Or.inl ⟨hxM, hxB⟩

private theorem lpf_wtc_density_bound_of_tangent
    (Q n : ℕ) (S : Set (EuclideanSpace ℝ (Fin Q))) (y : EuclideanSpace ℝ (Fin Q))
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin Q)))
    (hT : HasApproximateTangentSpaceAt n S y T)
    (hfin : ∃ r : ℝ, 0 < r ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (S ∩ closedBall y r) < ∞) :
    ∃ K : ℝ≥0, ∀ᶠ rho in 𝓝[>] (0 : ℝ),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (S ∩ closedBall y rho) ≤
        K * ENNReal.ofReal (rho ^ n) := by
  obtain ⟨r, hr, hfin⟩ := hfin
  have hzero : ∀ z : EuclideanSpace ℝ (Fin Q), 2 ≤ ‖z‖ → min 1 (max 0 (2 - ‖z‖)) = (0 : ℝ) :=
    fun z hz ↦ by rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  let phi0 : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin Q)) ℝ :=
    ⟨⟨fun z ↦ min 1 (max 0 (2 - ‖z‖)), by fun_prop⟩,
      HasCompactSupport.intro (isCompact_closedBall 0 2) fun z hz ↦
        hzero z (not_le.1 (mt mem_closedBall_zero_iff.2 hz)).le⟩
  have hphi0 : ∀ z, phi0 z = min 1 (max 0 (2 - ‖z‖)) := fun _ ↦ rfl
  have hphi001 : ∀ z, 0 ≤ phi0 z ∧ phi0 z ≤ 1 := fun z ↦ by
    rw [hphi0]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hphi0one : ∀ z, ‖z‖ ≤ 1 → phi0 z = 1 := fun z hz ↦ by
    rw [hphi0]
    exact min_eq_left (le_max_of_le_right (by linarith))
  set L0 : ℝ := ∫ z in (T : Set (EuclideanSpace ℝ (Fin Q))), phi0 z
    ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
  refine ⟨(L0 + 1).toNNReal, ?_⟩
  filter_upwards [(hT.2 phi0).eventually (eventually_le_nhds (lt_add_one L0)),
    Ioo_mem_nhdsGT (half_pos hr)] with rho hrho ⟨hrho0, hrho_r⟩
  have hrhon : 0 < rho ^ n := pow_pos hrho0 n
  have hnorm : ∀ x, ‖blowUp y rho x‖ = rho⁻¹ * dist x y := by
    intro x
    rw [blowUp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrho0), dist_eq_norm]
  have hcont : Continuous (blowUp y rho) := by
    unfold blowUp
    fun_prop
  have hsub : ∀ s ≤ r, S ∩ closedBall y s ⊆ S ∩ closedBall y r := fun _ hs ↦
    inter_subset_inter_right _ (closedBall_subset_closedBall hs)
  have hpsiint : Integrable (fun x ↦ phi0 (blowUp y rho x))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict S) := by
    refine Integrable.mono' (g := (closedBall y (2 * rho)).indicator fun _ ↦ (1 : ℝ)) ?_
      (phi0.continuous.comp hcont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    · rw [integrable_indicator_iff measurableSet_closedBall]
      refine integrableOn_const ?_
      rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
      exact ne_top_of_le_ne_top hfin.ne (measure_mono (hsub _ (by linarith)))
    · by_cases hx : x ∈ closedBall y (2 * rho)
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (hphi001 _).1]
        exact (hphi001 _).2
      · have h2 : 2 ≤ ‖blowUp y rho x‖ := by
          rw [mem_closedBall, not_le] at hx
          rw [hnorm, le_inv_mul_iff₀ hrho0]
          linarith
        rw [indicator_of_notMem hx, hphi0, hzero _ h2, norm_zero]
  have hle : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).real (S ∩ closedBall y rho) ≤
      ∫ x in S, phi0 (blowUp y rho x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    rw [inter_comm, ← measureReal_restrict_apply measurableSet_closedBall,
      ← integral_indicator_one measurableSet_closedBall]
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_) hpsiint (ae_of_all _ fun x ↦ ?_)
    · exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · by_cases hx : x ∈ closedBall y rho
      · have h1 : ‖blowUp y rho x‖ ≤ 1 := by
          rw [hnorm, inv_mul_le_iff₀ hrho0, mul_one]
          exact hx
        rw [indicator_of_mem hx, Pi.one_apply]
        exact (hphi0one _ h1).ge
      · rw [indicator_of_notMem hx]
        exact (hphi001 _).1
  have hS : ∫ x in S, phi0 (blowUp y rho x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
      rho ^ n * ∫ z in blowUp y rho '' S, phi0 z
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
    rw [blowup_set_integral_image Q n y rho S phi0 hrho0, mul_inv_cancel_left₀ hrhon.ne']
  have hfinrho : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (S ∩ closedBall y rho) ≠ ∞ :=
    ne_top_of_le_ne_top hfin.ne (measure_mono (hsub _ (by linarith)))
  calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (S ∩ closedBall y rho)
      = ENNReal.ofReal ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).real (S ∩ closedBall y rho)) :=
        (ofReal_measureReal hfinrho).symm
    _ ≤ ENNReal.ofReal ((L0 + 1) * rho ^ n) := by
        refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
        rw [hS, mul_comm]
        exact mul_le_mul_of_nonneg_right hrho hrhon.le
    _ = (L0 + 1).toNNReal * ENNReal.ofReal (rho ^ n) := ENNReal.ofReal_mul' hrhon.le

theorem tangent_transfer
    (Q n : ℕ) (C N : Set (EuclideanSpace ℝ (Fin Q))) (y : EuclideanSpace ℝ (Fin Q))
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin Q)))
    (hC : NullMeasurableSet C (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hN : NullMeasurableSet N (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hNT : HasApproximateTangentSpaceAt n N y T)
    (hfin : ∃ r : ℝ, 0 < r ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (N ∩ closedBall y r) < ∞)
    (hCN : Tendsto (fun rho : ℝ ↦ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
      ((C \ N) ∩ closedBall y rho) / ENNReal.ofReal (rho ^ n)) (𝓝[>] 0) (nhds 0))
    (hNC : Tendsto (fun rho : ℝ ↦ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
      ((N \ C) ∩ closedBall y rho) / ENNReal.ofReal (rho ^ n)) (𝓝[>] 0) (nhds 0)) :
    HasApproximateTangentSpaceAt n C y T := by
  obtain ⟨r, hr, hNr⟩ := hfin
  refine ⟨hNT.1, fun phi ↦ ?_⟩
  obtain ⟨R, hR, hRsupp⟩ :=
    (HasCompactSupport.isCompact phi.hasCompactSupport).isBounded.subset_ball_lt 0
      (0 : EuclideanSpace ℝ (Fin Q))
  obtain ⟨A, hA⟩ := (map_continuous phi).bounded_above_of_compact_support phi.hasCompactSupport
  have hmap : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ t * R) (nhds 0) (nhds (0 * R)) := tendsto_id.mul_const R
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hR
  have hCN' := hCN.comp hmap
  have hNC' := hNC.comp hmap
  have hbound : Tendsto (fun t : ℝ ↦ A * R ^ n *
      (((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ((C \ N) ∩ closedBall y (t * R)) /
          ENNReal.ofReal ((t * R) ^ n)).toReal +
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ((N \ C) ∩ closedBall y (t * R)) /
          ENNReal.ofReal ((t * R) ^ n)).toReal)) (𝓝[>] 0) (nhds 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hCN'
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hNC'
    simpa using (h1.add h2).const_mul (A * R ^ n)
  have key : Tendsto (fun t : ℝ ↦
      (∫ z in blowUp y t '' C, phi z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) -
        ∫ z in blowUp y t '' N, phi z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
      (𝓝[>] 0) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * R < r :=
      (hmap.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hr)
    have hfin1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) ((C \ N) ∩ closedBall y (t * R)) /
          ENNReal.ofReal ((t * R) ^ n) < ∞ :=
      hCN'.eventually (gt_mem_nhds ENNReal.zero_lt_top)
    filter_upwards [self_mem_nhdsWithin, hsmall, hfin1] with t ht htr htfin
    have ht : 0 < t := ht
    have hvan : ∀ x, x ∉ closedBall y (t * R) → phi (blowUp y t x) = 0 := by
      intro x hx
      by_contra hne
      apply hx
      have h1 : blowUp y t x ∈ ball (0 : EuclideanSpace ℝ (Fin Q)) R :=
        hRsupp (subset_tsupport _ hne)
      rw [mem_ball, dist_zero_right, blowUp, norm_smul, norm_inv,
        Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at h1
      rw [mem_closedBall, dist_eq_norm]
      exact h1.le
    have hloc : ∀ S : Set (EuclideanSpace ℝ (Fin Q)),
        ∫ x in S, phi (blowUp y t x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) =
          ∫ x in S ∩ closedBall y (t * R), phi (blowUp y t x)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := by
      intro S
      rw [← setIntegral_indicator measurableSet_closedBall]
      congr 1
      funext x
      by_cases hx : x ∈ closedBall y (t * R)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hvan x hx]
    have hBr : closedBall y (t * R) ⊆ closedBall y r := closedBall_subset_closedBall htr.le
    have hNB : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (N ∩ closedBall y (t * R)) < ∞ :=
      (measure_mono (inter_subset_inter_right N hBr)).trans_lt hNr
    have hP2 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
        ((N \ C) ∩ closedBall y (t * R)) < ∞ :=
      (measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt hNB
    have hP1 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))
        ((C \ N) ∩ closedBall y (t * R)) < ∞ := by
      rw [lt_top_iff_ne_top]
      intro htop
      rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at htfin
      exact lt_irrefl _ htfin
    have hCB : (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y (t * R)) < ∞ := by
      have hsub : C ∩ closedBall y (t * R) ⊆
          (N ∩ closedBall y (t * R)) ∪ ((C \ N) ∩ closedBall y (t * R)) := by
        rintro x ⟨hxC, hxB⟩
        by_cases hxN : x ∈ N
        · exact Or.inl ⟨hxN, hxB⟩
        · exact Or.inr ⟨⟨hxC, hxN⟩, hxB⟩
      exact (measure_mono hsub).trans_lt
        ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hNB, hP1⟩))
    have hcont : Continuous fun x ↦ phi (blowUp y t x) :=
      (map_continuous phi).comp (show Continuous fun x : EuclideanSpace ℝ (Fin Q) ↦ t⁻¹ • (x - y) by
        fun_prop)
    have hint : ∀ S : Set (EuclideanSpace ℝ (Fin Q)),
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) S < ∞ →
        IntegrableOn (fun x ↦ phi (blowUp y t x)) S
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) := fun S hS ↦
      Measure.integrableOn_of_bounded hS.ne hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hA _)
    have hnorm : ∀ S : Set (EuclideanSpace ℝ (Fin Q)),
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) S < ∞ →
        ‖∫ x in S, phi (blowUp y t x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))‖ ≤
          A * ((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) S).toReal :=
      fun S hS ↦ by
        rw [← measureReal_def]
        exact norm_setIntegral_le_of_norm_le_const hS fun x _ ↦ hA _
    have hdC := integral_inter_add_sdiff₀ hN (hint _ hCB)
    have hdN := integral_inter_add_sdiff₀ hC (hint _ hNB)
    have e0 : C ∩ closedBall y (t * R) ∩ N = N ∩ closedBall y (t * R) ∩ C := by
      ext x; simp only [mem_inter_iff]; tauto
    have e1 : (C ∩ closedBall y (t * R)) \ N = (C \ N) ∩ closedBall y (t * R) := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
    have e2 : (N ∩ closedBall y (t * R)) \ C = (N \ C) ∩ closedBall y (t * R) := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
    rw [e0, e1] at hdC
    rw [e2] at hdN
    rw [blowup_set_integral_image Q n y t C phi ht,
      blowup_set_integral_image Q n y t N phi ht, ← mul_sub, hloc C, hloc N,
      ← hdC, ← hdN, add_sub_add_left_eq_sub, norm_mul, norm_inv, norm_pow,
      Real.norm_of_nonneg ht.le]
    have hpow : 0 < (t * R) ^ n := pow_pos (mul_pos ht hR) n
    have hle := (norm_sub_le _ _).trans (add_le_add (hnorm _ hP1) (hnorm _ hP2))
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hpow.le, mul_pow]
    field_simp
  have h := (hNT.2 phi).add key
  rw [add_zero] at h
  exact h.congr fun t ↦ add_sub_cancel _ _

theorem weighted_tangent_transfer
    (Q n : ℕ) (M C : Set (EuclideanSpace ℝ (Fin Q)))
    (theta : EuclideanSpace ℝ (Fin Q) → ℝ) (y : EuclideanSpace ℝ (Fin Q))
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin Q)))
    (hM : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hC : NullMeasurableSet C (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hCM : C ⊆ M) (_hyC : y ∈ C) (htheta : ∀ x ∈ M, 0 ≤ theta x)
    (hT : HasApproximateTangentSpaceAt n C y T)
    (hr : ∃ r : ℝ, 0 < r ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))) (C ∩ closedBall y r) < ∞ ∧
      IntegrableOn theta (M ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hthetaC : ContinuousWithinAt theta C y)
    (hdens : Tendsto (fun rho : ℝ ↦
      (∫⁻ x in (M \ C) ∩ closedBall y rho, ENNReal.ofReal (theta x)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))) / ENNReal.ofReal (rho ^ n))
      (𝓝[>] 0) (nhds 0)) :
    HasWeightedApproximateTangentSpaceAt n M theta y T := by
  have hK := lpf_wtc_density_bound_of_tangent Q n C y T hT
    (hr.imp fun _ h ↦ ⟨h.1, h.2.1⟩)
  refine ⟨hT.1, fun phi ↦ ?_⟩
  have h1 : Tendsto (fun t : ℝ ↦ theta y * ((t ^ n)⁻¹ * ∫ x in C,
      phi (blowUp y t x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q)))))
      (𝓝[>] 0) (nhds (theta y * ∫ z in (T : Set (EuclideanSpace ℝ (Fin Q))), phi z
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))) := by
    refine ((hT.2 phi).const_mul (theta y)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [blowup_set_integral_image Q n y t C phi ht]
  have h2 := weighted_tangent_continuity_error_vanishes Q n C theta y phi hC hthetaC hK
  have h3 := weighted_tangent_remainder_vanishes Q n (M \ C) theta y phi (hM.diff hC)
    (fun x hx ↦ htheta x hx.1) hdens
  have h := (h1.add h2).add h3
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    weighted_tangent_blowup_integral_split Q n M C theta y phi hM hC hCM hr]
    with t (ht : 0 < t) hsplit
  have heta : ∀ x, y + t • blowUp y t x = x := fun x ↦ by
    rw [blowUp, smul_inv_smul₀ ht.ne', add_sub_cancel]
  rw [blowup_set_integral_image Q n y t M _ ht]
  simp_rw [heta]
  rw [hsplit]
  ring

private theorem slicing_im_coarea_chart_cover
    (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))) (hM : CountablyRectifiable n M) :
    ∃ (Phi : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P))
      (Omega : ℕ → Set (EuclideanSpace ℝ (Fin n))),
      (∀ j, IsOpen (Omega j)) ∧ (∀ j, ContDiff ℝ 1 (Phi j)) ∧
      (∀ j, ∃ K : ℝ≥0, LipschitzOnWith K (Phi j) (Omega j)) ∧
      (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega j, ∀ w' ∈ Omega j, c * ‖w - w'‖ ≤ ‖Phi j w - Phi j w'‖) ∧
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ ⋃ j, Phi j '' Omega j) = 0 := by
  classical
  have hvoln : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ (Fin n)))
  obtain ⟨M0, hM0, F, hF, hMsub⟩ := hM
  choose Lam hLam using hF
  have heps : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := fun _ ↦ ENNReal.inv_pos.2 (by simp)
  choose A G _hAc hAm hG hAG using
    fun (j k : ℕ) ↦ c1_approximation_eucl n P (F j) (Lam j) (hLam j) _ (heps k)
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis (EuclideanSpace ℝ (Fin n))
  have hbne : b.Nonempty := by
    obtain ⟨s, hs, -, -⟩ := hb.mem_nhds_iff.1 (univ_mem : (univ : Set (EuclideanSpace ℝ (Fin n))) ∈ nhds 0)
    exact ⟨s, hs⟩
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  let good : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) → Prop := fun j k s ↦
    (∃ K : ℝ≥0, LipschitzOnWith K (G j k) s) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ w ∈ s, ∀ w' ∈ s, c * ‖w - w'‖ ≤ ‖G j k w - G j k w'‖
  let Omega' : ℕ → ℕ → ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j k p ↦ if good j k (e p) then e p else ∅
  have hOmega'pos : ∀ j k p, good j k (e p) → Omega' j k p = e p := fun j k p h ↦ by
    simp only [Omega', h, ↓reduceIte]
  have hOmega'neg : ∀ j k p, ¬ good j k (e p) → Omega' j k p = ∅ := fun j k p h ↦ by
    simp only [Omega', h, ↓reduceIte]
  have hOmega'open : ∀ j k p, IsOpen (Omega' j k p) := by
    intro j k p
    by_cases h : good j k (e p)
    · rw [hOmega'pos j k p h]; exact hb.isOpen (mem_range_self p)
    · rw [hOmega'neg j k p h]; exact isOpen_empty
  have hOmega'good : ∀ j k p, good j k (Omega' j k p) := by
    intro j k p
    by_cases h : good j k (e p)
    · rw [hOmega'pos j k p h]; exact h
    · rw [hOmega'neg j k p h]
      exact ⟨⟨0, fun x hx ↦ absurd hx (notMem_empty x)⟩, 1, one_pos,
        fun w hw ↦ absurd hw (notMem_empty w)⟩
  have hcover : ∀ j k x, Function.Injective (fderiv ℝ (G j k) x) → ∃ p, x ∈ Omega' j k p := by
    intro j k x hinj
    obtain ⟨r, hr, c, hc, hanti⟩ :=
      c1_approximation_local_antilipschitz n P (G j k) x (hG j k) hinj
    obtain ⟨K, t, ht, hLip⟩ := ((hG j k).contDiffAt (x := x)).exists_lipschitzOnWith
    have hnhds : ball x r ∩ t ∈ nhds x := inter_mem (ball_mem_nhds x hr) ht
    obtain ⟨s, hs, hxs, hsub⟩ := hb.mem_nhds_iff.1 hnhds
    obtain ⟨p, rfl⟩ := hs
    have hg : good j k (e p) := ⟨⟨K, hLip.mono (hsub.trans inter_subset_right)⟩, c, hc,
      fun w hw w' hw' ↦ hanti w (hsub hw).1 w' (hsub hw').1⟩
    exact ⟨p, by rw [hOmega'pos j k p hg]; exact hxs⟩
  let Phi : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P) :=
    fun i ↦ G (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1
  let Omega : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    Omega' (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1 (Nat.unpair (Nat.unpair i).2).2
  refine ⟨Phi, Omega, fun i ↦ hOmega'open _ _ _, fun i ↦ hG _ _, fun i ↦ (hOmega'good _ _ _).1,
    fun i ↦ (hOmega'good _ _ _).2, ?_⟩
  let N : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ (⋃ k, A j k)ᶜ
  let C : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    {x | DifferentiableAt ℝ (F j) x ∧ ¬ Function.Injective (fderiv ℝ (F j) x)}
  have hsub : M \ ⋃ i, Phi i '' Omega i ⊆ M0 ∪ ⋃ j, (F j '' N j ∪ F j '' C j) := by
    rintro y ⟨hyM, hyU⟩
    rcases hMsub hyM with hy0 | hy
    · exact Or.inl hy0
    right
    obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨j, ?_⟩
    by_cases hxN : x ∈ N j
    · exact Or.inl ⟨x, hxN, rfl⟩
    right
    have hxA : x ∈ ⋃ k, A j k := not_not.1 hxN
    obtain ⟨k, hxk⟩ := mem_iUnion.1 hxA
    obtain ⟨hval, hder⟩ := hAG j k x hxk
    refine ⟨x, ⟨hder.differentiableAt, ?_⟩, rfl⟩
    rw [hder.fderiv]
    intro hinj
    obtain ⟨p, hp⟩ := hcover j k x hinj
    apply hyU
    refine mem_iUnion.2 ⟨Nat.pair j (Nat.pair k p), x, ?_, ?_⟩
    · simp only [Omega, Nat.unpair_pair]; exact hp
    · simp only [Phi, Nat.unpair_pair]; exact hval.symm
  apply measure_mono_null hsub
  refine measure_union_null hM0 (measure_iUnion_null fun j ↦ measure_union_null ?_ ?_)
  · have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) (N j) = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
      have h1 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (N j) ≤ volume (A j k)ᶜ :=
        measure_mono (compl_subset_compl.2 (subset_iUnion (A j) k))
      have h2 : ((k : ℝ≥0∞) + 1)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
      exact absurd (lt_of_le_of_lt h1 ((hAm j k).trans_le h2)) (not_lt.2 hk.le)
    have h := ((hLam j).lipschitzOnWith (s := N j)).euclideanHausdorffMeasure_image_le n
    rw [hvoln, hvol, mul_zero] at h
    exact nonpos_iff_eq_zero.1 h
  · have h := area_image_criticalSet_eq_zero (F j)
    rwa [finrank_euclideanSpace_fin] at h

private theorem slicing_im_coarea_chart_tangent
    (Q n : ℕ) (V M : Set (EuclideanSpace ℝ (Fin Q)))
    (theta : EuclideanSpace ℝ (Fin Q) → ℝ)
    (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin Q))
    (Omega : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V) (hMV : M ⊆ V)
    (hM : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (htheta : ∀ y ∈ M, 0 < theta y)
    (hint : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V →
      IntegrableOn theta (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))))
    (hOmega : IsOpen Omega) (hPhi : ContDiff ℝ 1 Phi)
    (hanti : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega, ∀ w' ∈ Omega, c * ‖w - w'‖ ≤ ‖Phi w - Phi w'‖) :
    ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))).restrict (M ∩ Phi '' Omega)),
      ∀ w ∈ Omega, Phi w = y →
        HasWeightedApproximateTangentSpaceAt n M theta y
          (LinearMap.range (fderiv ℝ Phi w).toLinearMap) := by
  obtain ⟨hNm, hNfin⟩ :=
    chart_image_measurable_locally_finite Q n Phi Omega hOmega hPhi hanti
  obtain ⟨C, hCc, hCM, hthetaC, hCfin, hnull⟩ :=
    lusin_compact_pieces Q n V M theta hV hMV hM htheta hint
  have hpiece : ∀ k, ∀ᵐ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin Q))),
      y ∈ C k → y ∈ Phi '' Omega → ∀ w ∈ Omega, Phi w = y →
        HasWeightedApproximateTangentSpaceAt n M theta y
          (LinearMap.range (fderiv ℝ Phi w).toLinearMap) := by
    intro k
    have hCm : MeasurableSet (C k) := (hCc k).isClosed.measurableSet
    have h1 := ae_zero_density_off_set Q n univ (C k \ Phi '' Omega) (fun _ ↦ 1)
      isOpen_univ (hCm.diff hNm).nullMeasurableSet fun K _ _ ↦ by
        rw [setLIntegral_one]
        exact (measure_mono (inter_subset_left.trans sdiff_subset)).trans_lt (hCfin k)
    have h2 := ae_zero_density_off_set Q n univ (Phi '' Omega \ C k) (fun _ ↦ 1)
      isOpen_univ (hNm.diff hCm).nullMeasurableSet fun K hK _ ↦ by
        rw [setLIntegral_one]
        exact (measure_mono (inter_subset_inter_left K sdiff_subset)).trans_lt (hNfin K hK)
    have h3 := ae_zero_density_off_set Q n V (M \ C k)
      (fun x ↦ ENNReal.ofReal (theta x)) hV (hM.diff hCm.nullMeasurableSet) fun K hK hKV ↦
        (lintegral_mono_set (inter_subset_inter_left K sdiff_subset)).trans_lt
          (hint K hK hKV).setLIntegral_lt_top
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3 hyC hyN w hw hwy
    subst hwy
    simp only [setLIntegral_one] at hy1 hy2
    have hyV : Phi w ∈ V := hMV (hCM k hyC)
    have hT := chart_approx_tangent Q n Phi Omega hOmega hPhi hanti w hw
    have hCT := tangent_transfer Q n (C k) (Phi '' Omega) (Phi w) _
      hCm.nullMeasurableSet hNm.nullMeasurableSet hT
      ⟨1, one_pos, hNfin _ (isCompact_closedBall _ _)⟩
      (hy1 (mem_univ _) fun h ↦ h.2 hyN) (hy2 (mem_univ _) fun h ↦ h.2 hyC)
    obtain ⟨eps, heps, hepsV⟩ := Metric.isOpen_iff.1 hV _ hyV
    exact weighted_tangent_transfer Q n M (C k) theta (Phi w) _ hM
      hCm.nullMeasurableSet (hCM k) hyC (fun x hx ↦ (htheta x hx).le) hCT
      ⟨eps / 2, half_pos heps, (measure_mono inter_subset_left).trans_lt (hCfin k),
        hint _ (isCompact_closedBall _ _)
          ((closedBall_subset_ball (half_lt_self heps)).trans hepsV)⟩
      ((hthetaC k).continuousWithinAt hyC) (hy3 hyV fun h ↦ h.2 hyC)
  filter_upwards [ae_restrict_mem₀ (hM.inter hNm.nullMeasurableSet),
    ae_restrict_of_ae (ae_all_iff.2 hpiece),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with y hy hyk hyU
  obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun h ↦ hyU ⟨hy.1, h⟩)
  exact hyk k hk hy.2

private theorem slicing_im_coarea_line_deriv
    (n P : ℕ) (F : EuclideanSpace ℝ (Fin P) → ℝ)
    (Phi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P))
    (w : EuclideanSpace ℝ (Fin n))
    (hFV : ∃ K : ℝ≥0, ∃ V ∈ nhds (Phi w), LipschitzOnWith K F V)
    (hPhi : DifferentiableAt ℝ Phi w) (hFPhi : DifferentiableAt ℝ (F ∘ Phi) w)
    (s : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ F (Phi w + t • fderiv ℝ Phi w s)) (fderiv ℝ (F ∘ Phi) w s) 0 := by
  rcases hFV with ⟨K, V, hV, hFV⟩
  have hl : HasDerivAt (fun t : ℝ ↦ w + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
  have hl0 : w = w + (0 : ℝ) • s := by simp
  have hphi : HasDerivAt (fun t : ℝ ↦ Phi (w + t • s)) (fderiv ℝ Phi w s) 0 :=
    hPhi.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl hl0
  have hg : HasDerivAt (fun t : ℝ ↦ F (Phi (w + t • s))) (fderiv ℝ (F ∘ Phi) w s) 0 :=
    hFPhi.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl hl0
  have hrem : (fun t : ℝ ↦ Phi (w + t • s) - Phi w - t • fderiv ℝ Phi w s) =o[nhds 0]
      fun t : ℝ ↦ t := by
    simpa using hphi.isLittleO
  have h1 : ∀ᶠ t : ℝ in nhds 0, Phi w + t • fderiv ℝ Phi w s ∈ V := by
    have hc : Continuous fun t : ℝ ↦ Phi w + t • fderiv ℝ Phi w s := by fun_prop
    have : Tendsto (fun t : ℝ ↦ Phi w + t • fderiv ℝ Phi w s) (nhds 0) (nhds (Phi w)) := by
      simpa using hc.tendsto 0
    exact this.eventually_mem hV
  have h2 : ∀ᶠ t : ℝ in nhds 0, Phi (w + t • s) ∈ V := by
    have : Tendsto (fun t : ℝ ↦ Phi (w + t • s)) (nhds 0) (nhds (Phi w)) := by
      simpa using hphi.continuousAt.tendsto
    exact this.eventually_mem hV
  have hO : (fun t : ℝ ↦ F (Phi w + t • fderiv ℝ Phi w s) - F (Phi (w + t • s))) =O[nhds 0]
      fun t : ℝ ↦ Phi (w + t • s) - Phi w - t • fderiv ℝ Phi w s := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [h1, h2] with t ht1 ht2
    have hK := hFV.dist_le_mul _ ht1 _ ht2
    rw [dist_eq_norm, dist_eq_norm] at hK
    rw [sub_sub, norm_sub_rev (Phi (w + t • s))]
    exact hK
  have hq : HasDerivAt (fun t : ℝ ↦ F (Phi w + t • fderiv ℝ Phi w s) - F (Phi (w + t • s))) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hO.trans_isLittleO hrem
  have hsum := hg.add hq
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp

theorem coarea_pieces
    (P m : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P)))
    (theta : EuclideanSpace ℝ (Fin P) → ℝ)
    (xi : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1))
    (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0) (G : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (hU : IsOpen U) (hT : IsRectifiableTriple U (m + 1) M theta xi) (hf : LipschitzWith L f)
    (hTG : ∀ᵐ x ∂((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
        HasWeightedApproximateTangentSpaceAt (m + 1) M theta x Q →
          G x ∈ Q ∧ ∀ u ∈ Q, HasDerivAt (fun s : ℝ ↦ f (x + s • u)) (inner ℝ (G x) u) 0) :
    ∃ (Phi : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin P))
      (Omega : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (W : ℕ → Set (EuclideanSpace ℝ (Fin P))),
      (∀ i, IsOpen (Omega i)) ∧ (∀ i, ContDiff ℝ 1 (Phi i)) ∧
      (∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (Phi i) (Omega i)) ∧
      (∀ i, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Omega i, ∀ w' ∈ Omega i,
        c * ‖w - w'‖ ≤ ‖Phi i w - Phi i w'‖) ∧
      (∀ i, ContDiff ℝ 1 (h i)) ∧ (∀ i, MeasurableSet (W i)) ∧ (∀ i, W i ⊆ M) ∧
      (∀ i, W i ⊆ Phi i '' Omega i) ∧ Pairwise (Function.onFun Disjoint W) ∧
      (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) (M \ ⋃ i, W i) = 0 ∧
      ∀ i, ∀ w ∈ Omega i, Phi i w ∈ W i → f (Phi i w) = h i w ∧
        G (Phi i w) ∈ LinearMap.range (fderiv ℝ (Phi i) w).toLinearMap ∧
        ∀ u, inner ℝ (G (Phi i w)) (fderiv ℝ (Phi i) w u) = fderiv ℝ (h i) w u := by
  have hvolm : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin (m + 1)))) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := EuclideanSpace ℝ (Fin (m + 1))))
  obtain ⟨Phi, Omega, hOmega, hPhi, hPhiK, hPhic, hcov⟩ :=
    slicing_im_coarea_chart_cover P (m + 1) M hT.countablyRectifiable
  choose K hK using hPhiK
  choose c hc0 hc using hPhic
  have hinj : ∀ j, InjOn (Phi j) (Omega j) := by
    intro j w hw w' hw' hww'
    have h1 := hc j w hw w' hw'
    rw [hww', sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra hne
      exact absurd h1 (not_le.mpr (mul_pos (hc0 j) (not_le.mp hne)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hfPhi : ∀ j, LipschitzOnWith (L * K j) (f ∘ Phi j) (Omega j) := fun j ↦
    hf.comp_lipschitzOnWith (hK j)
  choose u hu hfu using fun j ↦ (hfPhi j).extend_real
  choose A' H hA' hA'c hH hAH using fun j (k : ℕ) ↦
    c1_approximation_real (m + 1) (u j) (L * K j) (hu j) ((k : ℝ≥0∞)⁻¹)
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k))
  have hstep2 : ∀ j k, ∀ w ∈ Omega j, w ∈ A' j k →
      f (Phi j w) = H j k w ∧ HasFDerivAt (f ∘ Phi j) (fderiv ℝ (H j k) w) w := by
    intro j k w hw hwA
    obtain ⟨huH, hder⟩ := hAH j k w hwA
    refine ⟨(hfu j hw).trans huH, hder.congr_of_eventuallyEq ?_⟩
    filter_upwards [(hOmega j).mem_nhds hw] with y hy using hfu j hy
  have hnull : ∀ (S : Set (EuclideanSpace ℝ (Fin P))) (p : EuclideanSpace ℝ (Fin P) → Prop),
      (∀ᵐ y ∂((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))).restrict S), p y) →
      ∃ Z : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet Z ∧
        (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 ∧
        ∀ y ∈ S, y ∉ Z → p y := by
    intro S p hp
    refine ⟨toMeasurable (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) ({y | ¬ p y} ∩ S),
      measurableSet_toMeasurable _ _, ?_, fun y hyS hyZ ↦ ?_⟩
    · rw [measure_toMeasurable]
      exact nonpos_iff_eq_zero.mp
        ((Measure.le_restrict_apply S {y | ¬ p y}).trans (ae_iff.mp hp).le)
    · by_contra hpy
      exact hyZ (subset_toMeasurable _ _ ⟨hpy, hyS⟩)
  choose Z1 hZ1m hZ1 hZ1p using fun j ↦ hnull _ _
    (slicing_im_coarea_chart_tangent P (m + 1) U M theta (Phi j) (Omega j) hU hT.subset
      hT.nullMeasurableSet hT.pos hT.integrableOn (hOmega j) (hPhi j) ⟨c j, hc0 j, hc j⟩)
  obtain ⟨Z2, hZ2m, hZ2, hZ2p⟩ := hnull _ _ hTG
  obtain ⟨B, hBM, hBm, hBae⟩ := hT.nullMeasurableSet.exists_measurable_subset_ae_eq
  have hMB : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) (M \ B) = 0 := (ae_eq_set.mp hBae).2
  have hgrad : ∀ j k, ∀ w ∈ Omega j, w ∈ A' j k → Phi j w ∈ M → Phi j w ∉ Z1 j → Phi j w ∉ Z2 →
      G (Phi j w) ∈ LinearMap.range (fderiv ℝ (Phi j) w).toLinearMap ∧
        ∀ v, inner ℝ (G (Phi j w)) (fderiv ℝ (Phi j) w v) = fderiv ℝ (H j k) w v := by
    intro j k w hw hwA hxM hx1 hx2
    obtain ⟨hGQ, hGd⟩ :=
      hZ2p (Phi j w) hxM hx2 _ (hZ1p j (Phi j w) ⟨hxM, w, hw, rfl⟩ hx1 w hw rfl)
    refine ⟨hGQ, fun v ↦ ?_⟩
    have hder := (hstep2 j k w hw hwA).2
    have hline := slicing_im_coarea_line_deriv (m + 1) P f (Phi j) w
      ⟨L, univ, univ_mem, hf.lipschitzOnWith⟩ ((hPhi j).differentiable one_ne_zero w)
      hder.differentiableAt v
    rw [hder.fderiv] at hline
    exact (hGd _ (LinearMap.mem_range_self _ v)).unique hline
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set (EuclideanSpace ℝ (Fin P)), ∀ i, V i =
      (B ∩ Phi (Nat.unpair i).1 ''
        (Omega (Nat.unpair i).1 ∩ A' (Nat.unpair i).1 (Nat.unpair i).2)) \
        (Z1 (Nat.unpair i).1 ∪ Z2) := ⟨_, fun _ ↦ rfl⟩
  have hVm : ∀ i, MeasurableSet (V i) := by
    intro i
    rw [hV]
    refine (hBm.inter ?_).diff ((hZ1m _).union hZ2m)
    exact ((hOmega _).measurableSet.inter (hA' _ _).measurableSet).image_of_continuousOn_injOn
      (hPhi _).continuous.continuousOn ((hinj _).mono inter_subset_left)
  refine ⟨fun i ↦ Phi (Nat.unpair i).1, fun i ↦ Omega (Nat.unpair i).1,
    fun i ↦ H (Nat.unpair i).1 (Nat.unpair i).2, disjointed V,
    fun i ↦ hOmega _, fun i ↦ hPhi _, fun i ↦ ⟨K _, hK _⟩, fun i ↦ ⟨c _, hc0 _, hc _⟩,
    fun i ↦ hH _ _, MeasurableSet.disjointed hVm, fun i ↦ ?_, fun i ↦ ?_,
    disjoint_disjointed V, ?_, fun i w hw hwW ↦ ?_⟩
  · refine (disjointed_subset V i).trans fun x hx ↦ ?_
    rw [hV] at hx
    exact hBM hx.1.1
  · refine (disjointed_subset V i).trans fun x hx ↦ ?_
    rw [hV] at hx
    exact image_mono inter_subset_left hx.1.2
  · rw [iUnion_disjointed]
    refine measure_mono_null (t := (M \ B) ∪ (M \ ⋃ j, Phi j '' Omega j) ∪
      (⋃ j, Phi j '' (Omega j \ ⋃ k, A' j k)) ∪ (⋃ j, Z1 j) ∪ Z2) ?_ ?_
    · rintro x ⟨hxM, hxV⟩
      by_cases hxB : x ∈ B
      swap
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxM, hxB⟩)))
      by_cases hxPhi : x ∈ ⋃ j, Phi j '' Omega j
      swap
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxM, hxPhi⟩)))
      obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.mp hxPhi
      by_cases hwA : w ∈ ⋃ k, A' j k
      swap
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, w, ⟨hw, hwA⟩, rfl⟩)))
      obtain ⟨k, hk⟩ := mem_iUnion.mp hwA
      by_cases hx1 : Phi j w ∈ Z1 j
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hx1⟩))
      by_cases hx2 : Phi j w ∈ Z2
      · exact Or.inr hx2
      refine absurd (mem_iUnion.mpr ⟨Nat.pair j k, ?_⟩) hxV
      rw [hV, Nat.unpair_pair]
      exact ⟨⟨hxB, w, ⟨hw, hk⟩, rfl⟩, fun h ↦ h.elim hx1 hx2⟩
    · refine measure_union_null (measure_union_null (measure_union_null
        (measure_union_null hMB hcov) (measure_iUnion_null fun j ↦ ?_))
        (measure_iUnion_null hZ1)) hZ2
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
          (Omega j \ ⋃ k, A' j k) = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
        have hsub : Omega j \ ⋃ k, A' j k ⊆ (A' j k)ᶜ := fun w hw hwA ↦
          hw.2 (mem_iUnion.mpr ⟨k, hwA⟩)
        exact lt_irrefl _ (((measure_mono hsub).trans_lt (hA'c j k)).trans hk)
      have himg := ((hK j).mono (Set.sdiff_subset : Omega j \ ⋃ k, A' j k ⊆ Omega j)).euclideanHausdorffMeasure_image_le
        (m + 1)
      rw [hvolm, hvol, mul_zero] at himg
      exact nonpos_iff_eq_zero.mp himg
  · have hwV := disjointed_subset V i hwW
    rw [hV] at hwV
    obtain ⟨⟨hxB, w', hw'A, hw'w⟩, hZ⟩ := hwV
    obtain rfl : w = w' := (hinj _ hw'A.1 hw hw'w).symm
    exact ⟨(hstep2 _ _ w hw hw'A.2).1,
      hgrad _ _ w hw hw'A.2 (hBM hxB) (fun h ↦ hZ (Or.inl h)) (fun h ↦ hZ (Or.inr h))⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
