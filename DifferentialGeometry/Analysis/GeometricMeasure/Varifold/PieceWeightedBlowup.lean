/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Weighted
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.LipschitzPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Topology ContDiff CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold.RectifiableVarifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n ℓ : ℕ}

theorem ae_tendsto_density_compl_zero : ∀ (n ℓ : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (A : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsFiniteMeasureOnCompacts ν → MeasurableSet A → ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∉ A → Tendsto (fun r : ℝ ↦ ν.real (A ∩ closedBall x r) / r ^ n) (𝓝[>] 0) (𝓝 0) := by
  intro n ℓ ν A hν hA
  set T : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun k m ↦ {x | x ∉ A ∧ ‖x‖ < m ∧
    ∃ᶠ r in 𝓝[>] (0 : ℝ), r ^ n ≤ k * ν.real (A ∩ closedBall x r)}
  have hTnull : ∀ k m : ℕ, (μH[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (T k m) = 0 := by
    intro k m
    set A' : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := A ∩ ball 0 ((m : ℝ) + 1)
    have hA'meas : MeasurableSet A' := hA.inter measurableSet_ball
    have hA'fin : ν A' ≠ ⊤ :=
      ((measure_mono (inter_subset_right.trans ball_subset_closedBall)).trans_lt
        (isCompact_closedBall _ _).measure_lt_top).ne
    have hcov : ∀ F : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsClosed F → F ⊆ A' →
        (μH[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (T k m) ≤ 8 ^ n * ((k : ℝ≥0∞) * ν (A' \ F)) := by
      intro F hF hFA'
      set S := A' \ F
      have hSmeas : MeasurableSet S := hA'meas.diff hF.measurableSet
      have hfine : ∀ x ∈ T k m, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
          ENNReal.ofReal r ^ n ≤ (k : ℝ≥0∞) * ν (S ∩ closedBall x r) := by
        rintro x ⟨hxA, hxm, hfreq⟩ δ hδ
        have hxF : x ∉ F := fun h ↦ hxA (hFA' h).1
        obtain ⟨ρ, hρ, hρF⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hxF
        obtain ⟨r, hrle, hr⟩ :=
          (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_min hρ (lt_min one_pos hδ)))).exists
        have hr0 : 0 < r := hr.1
        have hrρ : r < ρ := hr.2.trans_le (min_le_left _ _)
        have hr1 : r < 1 := hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hrδ : r ≤ δ := hr.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hsub : A ∩ closedBall x r ⊆ S ∩ closedBall x r := by
          rintro y ⟨hyA, hyr⟩
          rw [mem_closedBall] at hyr
          refine ⟨⟨⟨hyA, ?_⟩, ?_⟩, hyr⟩
          · rw [mem_ball, dist_zero_right]
            have h1 := norm_le_insert' y x
            rw [← dist_eq_norm] at h1
            linarith
          · exact hρF (mem_ball.2 (hyr.trans_lt hrρ))
        refine ⟨r, hr0, hrδ, ?_⟩
        calc ENNReal.ofReal r ^ n = ENNReal.ofReal (r ^ n) := (ENNReal.ofReal_pow hr0.le n).symm
          _ ≤ ENNReal.ofReal (k * ν.real (A ∩ closedBall x r)) := ENNReal.ofReal_le_ofReal hrle
          _ = (k : ℝ≥0∞) * ν (A ∩ closedBall x r) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
              ofReal_measureReal ((measure_mono inter_subset_right).trans_lt
                (isCompact_closedBall x r).measure_lt_top).ne]
          _ ≤ (k : ℝ≥0∞) * ν (S ∩ closedBall x r) := mul_le_mul_right (measure_mono hsub) _
      have hvit : ∀ δ : ℝ, 0 < δ → ∃ u : Set (EuclideanSpace ℝ (Fin (n + ℓ)) × ℝ), u.Countable ∧
          (∀ p ∈ u, 0 < p.2 ∧ p.2 ≤ δ) ∧ T k m ⊆ ⋃ p : u, closedBall p.1.1 (4 * p.1.2) ∧
          ∑' p : u, ENNReal.ofReal p.1.2 ^ n ≤ (k : ℝ≥0∞) * ν S := by
        intro δ hδ
        obtain ⟨u, hut, hudisj, hucov⟩ :=
          Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
            {p : EuclideanSpace ℝ (Fin (n + ℓ)) × ℝ | 0 < p.2 ∧ p.2 ≤ δ ∧
              ENNReal.ofReal p.2 ^ n ≤ (k : ℝ≥0∞) * ν (S ∩ closedBall p.1 p.2)}
            Prod.fst Prod.snd δ (fun p hp ↦ hp.2.1) 4 (by norm_num)
        have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun p hp ↦
          ⟨p.1, interior_mono ball_subset_closedBall
            (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (hut hp).1)⟩
        refine ⟨u, hucount, fun p hp ↦ ⟨(hut hp).1, (hut hp).2.1⟩, ?_, ?_⟩
        · intro x hx
          obtain ⟨r, hr0, hrδ, hrν⟩ := hfine x hx δ hδ
          obtain ⟨b, hbu, hb⟩ := hucov (x, r) ⟨hr0, hrδ, hrν⟩
          exact mem_iUnion.2 ⟨⟨b, hbu⟩, hb (mem_closedBall_self hr0.le)⟩
        · calc ∑' p : u, ENNReal.ofReal p.1.2 ^ n
              ≤ ∑' p : u, (k : ℝ≥0∞) * ν (S ∩ closedBall p.1.1 p.1.2) :=
                ENNReal.tsum_le_tsum fun p ↦ (hut p.2).2.2
            _ = (k : ℝ≥0∞) * ν (⋃ p ∈ u, S ∩ closedBall p.1 p.2) := by
                rw [ENNReal.tsum_mul_left, measure_biUnion hucount
                  (hudisj.mono fun p ↦ inter_subset_right)
                  fun p _ ↦ hSmeas.inter measurableSet_closedBall]
            _ ≤ (k : ℝ≥0∞) * ν S :=
                mul_le_mul_right (measure_mono (iUnion₂_subset fun p _ ↦ inter_subset_left)) _
      choose u hucount hurad hucov hsum using
        fun j : ℕ ↦ hvit (1 / ((j : ℝ) + 1)) (by positivity)
      have : ∀ j, Countable ↥(u j) := fun j ↦ (hucount j).to_subtype
      have hlim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (8 * (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 : ℝ)
        rw [mul_zero] at h
        simpa using ENNReal.tendsto_ofReal h
      have hH := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun j ↦ ↥(u j)) (n : ℝ) (T k m)
        _ hlim (fun j p ↦ closedBall p.1.1 (4 * p.1.2))
        (Eventually.of_forall fun j p ↦ ?_) (Eventually.of_forall fun j ↦ hucov j)
      · refine hH.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ ?_))
        calc ∑' p : ↥(u j), Metric.ediam (closedBall p.1.1 (4 * p.1.2)) ^ (n : ℝ)
            ≤ ∑' p : ↥(u j), 8 ^ n * ENNReal.ofReal p.1.2 ^ n := by
              refine ENNReal.tsum_le_tsum fun p ↦ ?_
              rw [ENNReal.rpow_natCast, ← mul_pow]
              gcongr
              calc Metric.ediam (closedBall p.1.1 (4 * p.1.2)) ≤ ENNReal.ofReal (8 * p.1.2) := by
                    refine Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_
                    have := dist_triangle_right y z p.1.1
                    rw [mem_closedBall] at hy hz
                    linarith
                _ = 8 * ENNReal.ofReal p.1.2 := by
                    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          _ = 8 ^ n * ∑' p : ↥(u j), ENNReal.ofReal p.1.2 ^ n := ENNReal.tsum_mul_left
          _ ≤ 8 ^ n * ((k : ℝ≥0∞) * ν S) := mul_le_mul_right (hsum j) _
      · have hp := hurad j p.1 p.2
        refine (Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_).trans
          (ENNReal.ofReal_le_ofReal (show 8 * p.1.2 ≤ 8 * (1 / ((j : ℝ) + 1)) by linarith))
        have := dist_triangle_right y z p.1.1
        rw [mem_closedBall] at hy hz
        linarith
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) bot_le
    rw [zero_add]
    have hKtop : (8 : ℝ≥0∞) ^ n * (k : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.natCast_ne_top k)
    obtain ⟨F, hFA', hFc, hFν⟩ := hA'meas.exists_isClosed_sdiff_lt hA'fin
      (ε := (η : ℝ≥0∞) / (8 ^ n * k)) (ENNReal.div_pos_iff.2 ⟨by exact_mod_cast hη.ne', hKtop⟩).ne'
    calc (μH[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (T k m) ≤ 8 ^ n * ((k : ℝ≥0∞) * ν (A' \ F)) :=
          hcov F hFc hFA'
      _ = 8 ^ n * k * ν (A' \ F) := (mul_assoc _ _ _).symm
      _ ≤ 8 ^ n * k * ((η : ℝ≥0∞) / (8 ^ n * k)) := mul_le_mul_right hFν.le _
      _ ≤ η := ENNReal.mul_div_le
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ k : ℕ, ⋃ m : ℕ, T k m) ?_
    (measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ ?_)
  · intro x hx
    simp only [mem_ofPred_eq, not_imp] at hx
    obtain ⟨hxA, hnt⟩ := hx
    simp only [Metric.tendsto_nhds, not_forall, not_eventually, not_lt, exists_prop] at hnt
    obtain ⟨ε, hε, hfreq⟩ := hnt
    obtain ⟨k, hk⟩ := exists_nat_ge ε⁻¹
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨m, hxA, hm, ?_⟩⟩
    refine (hfreq.and_eventually self_mem_nhdsWithin).mono fun r hr ↦ ?_
    obtain ⟨hr, hr0⟩ := hr
    have hr0' : (0 : ℝ) < r := hr0
    have hpos : 0 < r ^ n := pow_pos hr0' n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg measureReal_nonneg hpos.le),
      le_div_iff₀ hpos] at hr
    calc r ^ n = ε⁻¹ * (ε * r ^ n) := by field_simp
      _ ≤ ε⁻¹ * ν.real (A ∩ closedBall x r) := by gcongr
      _ ≤ k * ν.real (A ∩ closedBall x r) := by gcongr
  · rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hTnull k m, smul_zero]
theorem ae_density_one_of_lipschitz_image : ∀ (n ℓ : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet C → (∃ K : NNReal, LipschitzWith K F) → ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), ∀ w ∈ C, F w = x → Tendsto (fun r : ℝ ↦ volume (C ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1) := by
  intro n ℓ C F hC ⟨κ, hF⟩
  set Z : Set (EuclideanSpace ℝ (Fin n)) := {w | ¬ Tendsto (fun r : ℝ ↦ volume (C ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1)} ∩ C with hZ
  have hZ0 : volume Z = 0 := by
    have h := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (EuclideanSpace ℝ (Fin n))) C
    rw [ae_iff, Measure.restrict_apply' hC] at h
    exact h
  have hFZ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (F '' Z) = 0 := by
    have h1 := LipschitzOnWith.euclideanHausdorffMeasure_image_le
      (A := Z) n (hF.lipschitzOnWith (s := Z))
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n, hZ0, mul_zero] at h1
    exact le_antisymm h1 bot_le
  rw [ae_iff]
  refine measure_mono_null ?_ hFZ
  intro x hx
  simp only [not_forall, mem_ofPred_eq] at hx
  obtain ⟨w, hwC, hFw, hnt⟩ := hx
  exact ⟨w, ⟨hnt, hwC⟩, hFw⟩
theorem hausdorffMeasure_image_inter_closedBall_le : ∀ (n ℓ : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))) (K : NNReal) (c : ℝ) (w : EuclideanSpace ℝ (Fin n)), LipschitzWith K F → 0 < c → (∀ v ∈ C, c * ‖v - w‖ ≤ ‖F v - F w‖) → ∀ ρ : ℝ, 0 < ρ → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (F '' C ∩ closedBall (F w) ρ) ≤ ENNReal.ofReal ((K : ℝ) ^ n * euclideanUnitBallVolume n / c ^ n * ρ ^ n) := by
  intro n ℓ C F K c w hF hc hCw ρ hρ
  have hsub : F '' C ∩ closedBall (F w) ρ ⊆ F '' (C ∩ closedBall w (ρ / c)) := by
    rintro _ ⟨⟨v, hv, rfl⟩, hvρ⟩
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hvρ
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hc]
    linarith [hCw v hv]
  have hunit : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (euclideanUnitBallVolume n) := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hV0 : euclideanUnitBallVolume 0 = 1 := by
        simp [euclideanUnitBallVolume, Real.Gamma_one]
      have hball : (ball (0 : EuclideanSpace ℝ (Fin 0)) 1) = univ := by
        ext x
        rw [mem_ball, dist_zero_right, show x = 0 from Subsingleton.elim x 0, norm_zero]
        norm_num
      have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
        have hsingle : (volume : Measure (EuclideanSpace ℝ (Fin 0))) ({0} : Set _) = 1 := by
          rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
            Measure.euclideanHausdorffMeasure_zero]
          exact Measure.hausdorffMeasure_zero_singleton 0
        rw [show (univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} from by
          ext x
          simp [Subsingleton.elim x 0], hsingle]
      rw [hball, huniv, hV0, ENNReal.ofReal_one]
    · let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
      simp [euclideanUnitBallVolume]
  have hS : μHE[n] (C ∩ closedBall w (ρ / c)) ≤
      ENNReal.ofReal ((ρ / c) ^ n) * ENNReal.ofReal (euclideanUnitBallVolume n) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    refine (measure_mono inter_subset_right).trans_eq ?_
    rw [Measure.addHaar_closedBall (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) w (div_pos hρ hc).le,
      finrank_euclideanSpace_fin, hunit, ENNReal.ofReal_pow (by positivity)]
  have hV : 0 ≤ euclideanUnitBallVolume n := (euclideanUnitBallVolume_pos n).le
  calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (F '' C ∩ closedBall (F w) ρ)
      ≤ μHE[n] (F '' (C ∩ closedBall w (ρ / c))) := measure_mono hsub
    _ ≤ (K : ℝ≥0∞) ^ n * μHE[n] (C ∩ closedBall w (ρ / c)) :=
        LipschitzOnWith.euclideanHausdorffMeasure_image_le n hF.lipschitzOnWith
    _ ≤ (K : ℝ≥0∞) ^ n *
          (ENNReal.ofReal ((ρ / c) ^ n) * ENNReal.ofReal (euclideanUnitBallVolume n)) := by
        gcongr
    _ = ENNReal.ofReal ((K : ℝ) ^ n * euclideanUnitBallVolume n / c ^ n * ρ ^ n) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_pow K.coe_nonneg,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow]
        field_simp
theorem setIntegral_linearMap_range : ∀ (n ℓ : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (j : ℝ), 0 ≤ j → (∀ S : Set (EuclideanSpace ℝ (Fin n)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (A '' S) = ENNReal.ofReal j * volume S) → ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ), ∫ y in (LinearMap.range A.toLinearMap : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n] = j * ∫ u, f (A u) := by
  intro n ℓ A j hj hA f
  have hmeas : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (LinearMap.range A.toLinearMap) =
      (ENNReal.ofReal j • (volume : Measure (EuclideanSpace ℝ (Fin n)))).map A := by
    ext T hT
    rw [Measure.restrict_apply hT, Measure.map_apply A.measurable hT, Measure.smul_apply,
      smul_eq_mul, ← hA, LinearMap.coe_range, ContinuousLinearMap.coe_coe,
      Set.image_preimage_eq_inter_range]
  rw [hmeas, integral_map A.measurable.aemeasurable (map_continuous f).aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hj, smul_eq_mul]
theorem tendsto_volume_rescaled_compl_zero_of_density_one : ∀ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) (R : ℝ), MeasurableSet C → 0 < R → Tendsto (fun r : ℝ ↦ volume (C ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1) → Tendsto (fun t : ℝ ↦ volume {u : EuclideanSpace ℝ (Fin n) | u ∈ closedBall 0 R ∧ w + t • u ∉ C}) (𝓝[>] 0) (𝓝 0) := by
  intro n C w R hC hR hq
  set V : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : Tendsto (fun r : ℝ ↦ 1 - volume (C ∩ closedBall w r) / volume (closedBall w r))
      (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hq (Or.inl ENNReal.one_ne_top)
    simpa using this
  have hmul : Tendsto (fun t : ℝ ↦ t * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ ↦ t * R) (𝓝 0) (𝓝 (0 * R)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos ht hR
  have h2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (R ^ n) * V *
      (1 - volume (C ∩ closedBall w (t * R)) / volume (closedBall w (t * R)))) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (h1.comp hmul)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (R ^ n) * V ≠ ⊤)
    simpa using this
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hr : 0 < t * R := mul_pos ht hR
  set B := closedBall w (t * R) with hB
  have hBpos : volume B ≠ 0 := (measure_closedBall_pos volume w hr).ne'
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBval : volume B = ENNReal.ofReal ((t * R) ^ n) * V := by
    rw [hB, Measure.addHaar_closedBall volume w hr.le, finrank_euclideanSpace_fin]
  have hdiff : volume (B \ C) = volume B * (1 - volume (C ∩ B) / volume B) := by
    have hBC : B \ C = B \ (C ∩ B) := by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [hBC, measure_sdiff inter_subset_right (hC.inter measurableSet_closedBall).nullMeasurableSet
      (ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)),
      ENNReal.mul_sub (fun _ _ ↦ hBfin), mul_one, ENNReal.mul_div_cancel hBpos hBfin]
  have hset : {u : EuclideanSpace ℝ (Fin n) | u ∈ closedBall 0 R ∧ w + t • u ∉ C} =
      (fun u ↦ t • u) ⁻¹' ((fun x ↦ w + x) ⁻¹' (B \ C)) := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_sdiff, hB, mem_closedBall, sub_zero,
      dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    constructor
    · rintro ⟨hu, hw⟩; exact ⟨mul_le_mul_of_nonneg_left hu ht.le, hw⟩
    · rintro ⟨hu, hw⟩; exact ⟨le_of_mul_le_mul_left hu ht, hw⟩
  rw [hset, Measure.addHaar_preimage_smul volume ht.ne', measure_preimage_add, hdiff, hBval,
    finrank_euclideanSpace_fin, ← mul_assoc, ← mul_assoc]
  congr 2
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), mul_pow,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n ht.ne'), one_mul]
theorem tendsto_rescaled_jacobian_integral_of_density_one : ∀ (n ℓ : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))) (J : EuclideanSpace ℝ (Fin n) → ℝ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (w : EuclideanSpace ℝ (Fin n)) (c : ℝ), IsCompact C → Continuous F → ContinuousOn J C → w ∈ C → HasFDerivAt F A w → Function.Injective A → 0 < c → (∀ v ∈ C, c * ‖v - w‖ ≤ ‖F v - F w‖) → Tendsto (fun r : ℝ ↦ volume (C ∩ closedBall w r) / volume (closedBall w r)) (𝓝[>] 0) (𝓝 1) → ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ), Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ v in C, J v * f (t⁻¹ • (F v - F w))) (𝓝[>] 0) (𝓝 (J w * ∫ u, f (A u))) := by
  intro n ℓ C F J A w c hC hF hJ hw hA hAinj hc hlow hdens f
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfR : ∀ z, R < ‖z‖ → f z = 0 := by
    intro z hz
    refine image_eq_zero_of_notMem_tsupport fun hz' ↦ ?_
    have h := hR₀ hz'
    rw [mem_closedBall, dist_zero_right] at h
    linarith [le_max_left R₀ 1]
  obtain ⟨Mf, hMf⟩ := (map_continuous f).bounded_above_of_compact_support f.hasCompactSupport
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  obtain ⟨K, -, hK⟩ := (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hAinj)
  have hKu : ∀ u, ‖u‖ ≤ K * ‖A u‖ := fun u ↦ by simpa using hK.le_mul_dist u 0
  set R' : ℝ := R * (c⁻¹ + K) with hR'eq
  have hR' : 0 < R' := by positivity
  have hcR' : R ≤ c * R' := by
    have h : c * R' = R + c * R * K := by rw [hR'eq]; field_simp
    nlinarith [mul_nonneg (mul_nonneg hc.le hR.le) (NNReal.coe_nonneg K)]
  have hKR' : K * R ≤ R' := by
    have h : R' = R * c⁻¹ + K * R := by rw [hR'eq]; ring
    nlinarith [mul_nonneg hR.le (inv_pos.2 hc).le]
  set φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t v ↦ J v * f (t⁻¹ • (F v - F w)) with hφ
  set G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t u ↦ C.indicator (φ t) (w + t • u) with hG
  set H : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ J w * f (A u) with hH
  have hresc : ∀ t : ℝ, 0 < t →
      (t ^ n)⁻¹ * ∫ v in C, J v * f (t⁻¹ • (F v - F w)) = ∫ u, G t u := by
    intro t ht
    have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun x ↦ C.indicator (φ t) (w + x)) t
    rw [integral_add_left_eq_self (C.indicator (φ t)) w, integral_indicator hCm,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h
    exact h.symm
  have hφint : ∀ t, IntegrableOn (φ t) C := fun t ↦ ContinuousOn.integrableOn_compact hC
    (hJ.mul ((map_continuous f).comp ((hF.sub continuous_const).const_smul t⁻¹)).continuousOn)
  have hGint : ∀ t, t ≠ 0 → Integrable (G t) := fun t ht ↦
    (((integrable_indicator_iff hCm).2 (hφint t)).comp_add_left w).comp_smul ht
  have hH0 : ∀ u, R' < ‖u‖ → H u = 0 := by
    intro u hu
    have hAu : R < ‖A u‖ := by
      by_contra h
      push Not at h
      have h1 : (K : ℝ) * ‖A u‖ ≤ K * R := mul_le_mul_of_nonneg_left h K.2
      linarith [hKu u]
    simp only [hH, hfR _ hAu, mul_zero]
  have hHint : Integrable H := by
    have hHc : Continuous H := continuous_const.mul ((map_continuous f).comp A.continuous)
    refine hHc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R') ?_)
    intro u hu
    exact hH0 u (by simpa [mem_closedBall, dist_zero_right, not_le] using hu)
  have hG0 : ∀ t, 0 < t → ∀ u, R' < ‖u‖ → G t u = 0 := by
    intro t ht u hu
    by_cases hmem : w + t • u ∈ C
    · have h1 := hlow _ hmem
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h1
      have hQ : R < ‖t⁻¹ • (F (w + t • u) - F w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
        have h2 : c * ‖u‖ ≤ t⁻¹ * ‖F (w + t • u) - F w‖ := by
          rw [le_inv_mul_iff₀ ht]
          linarith
        have h3 : c * R' < c * ‖u‖ := mul_lt_mul_of_pos_left hu hc
        linarith
      simp only [hG, indicator_of_mem hmem, hφ, hfR _ hQ, mul_zero]
    · simp only [hG, indicator_of_notMem hmem]
  have hunif : ∀ ε > 0, ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → ∀ u, ‖u‖ ≤ R' → w + t • u ∈ C →
      |G t u - H u| ≤ ε := by
    intro ε hε
    set ε₁ := ε / (2 * (|J w| + 1)) with hε₁def
    set ε₂ := ε / (2 * (Mf + 1)) with hε₂def
    have hε₁ : 0 < ε₁ := by positivity
    have hε₂ : 0 < ε₂ := by positivity
    obtain ⟨δf, hδf, hfδ⟩ := Metric.uniformContinuous_iff.1
      (CompactlySupportedContinuousMapClass.uniformContinuous f) ε₁ hε₁
    obtain ⟨δJ, hδJ, hJδ⟩ := Metric.continuousOn_iff.1 hJ w hw ε₂ hε₂
    set η := δf / (2 * (R' + 1)) with hηdef
    have hη : 0 < η := by positivity
    obtain ⟨δd, hδd, hdδ⟩ := Metric.eventually_nhds_iff.1
      (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hA) hη)
    refine ⟨min δJ δd / (R' + 1), by positivity, ?_⟩
    intro t ht ht₀ u hu hmem
    have htu : ‖t • u‖ < min δJ δd := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc t * ‖u‖ ≤ t * R' := mul_le_mul_of_nonneg_left hu ht.le
        _ < t * (R' + 1) := by nlinarith
        _ < min δJ δd / (R' + 1) * (R' + 1) := mul_lt_mul_of_pos_right ht₀ (by positivity)
        _ = min δJ δd := by field_simp
    have hJe : |J (w + t • u) - J w| < ε₂ := by
      have h := hJδ (w + t • u) hmem
        (by rw [dist_eq_norm, add_sub_cancel_left]; exact htu.trans_le (min_le_left _ _))
      rwa [Real.dist_eq] at h
    have hde : ‖F (w + t • u) - F w - A (t • u)‖ ≤ η * ‖t • u‖ :=
      hdδ (by rw [dist_zero_right]; exact htu.trans_le (min_le_right _ _))
    have hQ : dist (t⁻¹ • (F (w + t • u) - F w)) (A u) < δf := by
      have h : t⁻¹ • (F (w + t • u) - F w) - A u =
          t⁻¹ • (F (w + t • u) - F w - A (t • u)) := by
        rw [map_smul, smul_sub t⁻¹ (F (w + t • u) - F w) (t • A u), inv_smul_smul₀ ht.ne']
      rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
      calc t⁻¹ * ‖F (w + t • u) - F w - A (t • u)‖ ≤ t⁻¹ * (η * ‖t • u‖) :=
            mul_le_mul_of_nonneg_left hde (by positivity)
        _ = η * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; field_simp
        _ ≤ η * R' := mul_le_mul_of_nonneg_left hu hη.le
        _ < δf := by
          rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have hfe : |f (t⁻¹ • (F (w + t • u) - F w)) - f (A u)| < ε₁ := by
      have h := hfδ hQ
      rwa [Real.dist_eq] at h
    have hfQ : |f (t⁻¹ • (F (w + t • u) - F w))| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf (t⁻¹ • (F (w + t • u) - F w))
    simp only [hG, hH, indicator_of_mem hmem, hφ]
    calc |J (w + t • u) * f (t⁻¹ • (F (w + t • u) - F w)) - J w * f (A u)|
        = |(J (w + t • u) - J w) * f (t⁻¹ • (F (w + t • u) - F w)) +
            J w * (f (t⁻¹ • (F (w + t • u) - F w)) - f (A u))| := by ring_nf
      _ ≤ |J (w + t • u) - J w| * |f (t⁻¹ • (F (w + t • u) - F w))| +
            |J w| * |f (t⁻¹ • (F (w + t • u) - F w)) - f (A u)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ε₂ * Mf + |J w| * ε₁ := by gcongr
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          · rw [hε₂def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          · rw [hε₁def, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [abs_nonneg (J w)]
      _ = ε := by ring
  set B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R' with hBdef
  set S : ℝ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ {u | u ∈ closedBall 0 R' ∧ w + t • u ∉ C}
  set M : ℝ := |J w| * Mf with hMdef
  have hM : 0 ≤ M := by positivity
  have hpt : ∀ ε > 0, ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → ∀ u,
      ‖G t u - H u‖ ≤ B.indicator (fun _ ↦ ε) u + (S t).indicator (fun _ ↦ M) u := by
    intro ε hε
    obtain ⟨t₀, ht₀, h⟩ := hunif ε hε
    refine ⟨t₀, ht₀, fun t ht htt₀ u ↦ ?_⟩
    rw [Real.norm_eq_abs]
    by_cases hu : ‖u‖ ≤ R'
    · have huB : u ∈ B := by rwa [hBdef, mem_closedBall, dist_zero_right]
      rw [indicator_of_mem huB]
      by_cases hmem : w + t • u ∈ C
      · have hS : u ∉ S t := fun h ↦ h.2 hmem
        rw [indicator_of_notMem hS, add_zero]
        exact h t ht htt₀ u hu hmem
      · have hS : u ∈ S t := ⟨huB, hmem⟩
        have hG' : G t u = 0 := by simp only [hG, indicator_of_notMem hmem]
        have hH' : |H u| ≤ M := by
          simp only [hH, hMdef, abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMf (A u))
            (abs_nonneg _)
        rw [indicator_of_mem hS, hG', zero_sub, abs_neg]
        linarith
    · push Not at hu
      rw [hG0 t ht u hu, hH0 u hu, sub_zero, abs_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ hε.le) _) (indicator_nonneg (fun _ _ ↦ hM) _)
  have hint : ∀ ε > 0, ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
      ‖(∫ u, G t u) - ∫ u, H u‖ ≤ ε * volume.real B + M * volume.real (S t) := by
    intro ε hε
    obtain ⟨t₀, ht₀, h⟩ := hpt ε hε
    refine ⟨t₀, ht₀, fun t ht htt₀ ↦ ?_⟩
    have hBm : MeasurableSet B := measurableSet_closedBall
    have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hSm : MeasurableSet (S t) := measurableSet_closedBall.inter
      (hCm.compl.preimage (measurable_const.add (measurable_const_smul t)))
    have hSfin : volume (S t) ≠ ⊤ := ne_top_of_le_ne_top hBfin (measure_mono fun u hu ↦ hu.1)
    have hb1 : Integrable (B.indicator fun _ ↦ ε) :=
      (integrable_indicator_iff hBm).2 (integrableOn_const hBfin)
    have hb2 : Integrable ((S t).indicator fun _ ↦ M) :=
      (integrable_indicator_iff hSm).2 (integrableOn_const hSfin)
    rw [← integral_sub (hGint t ht.ne') hHint]
    calc ‖∫ u, G t u - H u‖
        ≤ ∫ u, (B.indicator (fun _ ↦ ε) u + (S t).indicator (fun _ ↦ M) u) :=
          norm_integral_le_of_norm_le (hb1.add hb2) (Eventually.of_forall (h t ht htt₀))
      _ = ε * volume.real B + M * volume.real (S t) := by
          rw [integral_add hb1 hb2, integral_indicator_const _ hBm, integral_indicator_const _ hSm,
            smul_eq_mul, smul_eq_mul, mul_comm (volume.real B), mul_comm (volume.real (S t))]
  have hS0 : Tendsto (fun t ↦ volume.real (S t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_volume_rescaled_compl_zero_of_density_one n C w R' hCm hR' hdens)
    rw [ENNReal.toReal_zero] at h
    exact h
  have hlim : Tendsto (fun t ↦ ∫ u, G t u) (𝓝[>] 0) (𝓝 (∫ u, H u)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set VB := volume.real B
    have hVB : 0 ≤ VB := measureReal_nonneg
    set ε := δ / (2 * (VB + 1)) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨t₀, ht₀, h⟩ := hint ε hε
    have hεVB : ε * VB < δ / 2 := by
      rw [hεdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hMS : Tendsto (fun t ↦ M * volume.real (S t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hS0.const_mul M
    filter_upwards [hMS.eventually (gt_mem_nhds (half_pos hδ)), Ioo_mem_nhdsGT ht₀]
      with t h1t h2t
    rw [dist_eq_norm]
    calc ‖(∫ u, G t u) - ∫ u, H u‖ ≤ ε * VB + M * volume.real (S t) := h t h2t.1 h2t.2
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := by ring
  have hHval : ∫ u, H u = J w * ∫ u, f (A u) := integral_const_mul _ _
  rw [← hHval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (hresc t ht).symm
private theorem continuous_normDet :
    Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) =>
      A.normDet) := by
  have h : (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) =>
        A.normDet) =
      fun A => Real.sqrt ((Matrix.gram ℝ (fun i =>
        A ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i))).det) := by
    funext A
    have h2 : (A.normDet) ^ 2 =
        (Matrix.gram ℝ (fun i =>
          A ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i))).det := by
      simpa using LinearMap.normDet_sq_eq_det_gram
        (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)))
    rw [← h2, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  rw [h]
  refine Real.continuous_sqrt.comp ?_
  refine Continuous.matrix_det ?_
  refine continuous_matrix ?_
  intro i j
  have hi : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) =>
      A ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))
      ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i)).continuous
  have hj : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) =>
      A ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) j)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))
      ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) j)).continuous
  exact continuous_inner.comp (hi.prodMk hj)
theorem tendsto_rescaled_hausdorffMeasure_integral_piece : ∀ (n ℓ : ℕ) (C : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))), 0 < n →
    (IsCompact C ∧ (∃ K : NNReal, LipschitzWith K F) ∧
      (∀ w ∈ C, DifferentiableAt ℝ F w ∧ Function.Injective (fderiv ℝ F w)) ∧
      ContinuousOn (fderiv ℝ F) C ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v ∈ C, ∀ w ∈ C, c * ‖v - w‖ ≤ ‖F v - F w‖) →
    (∃ Γ : ℝ, ∀ x ∈ F '' C, ∀ ρ : ℝ, 0 < ρ →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (F '' C ∩ closedBall x ρ) ≤ ENNReal.ofReal (Γ * ρ ^ n)) ∧
    ∀ w ∈ C, Tendsto (fun r : ℝ ↦ volume (C ∩ closedBall w r) / volume (closedBall w r))
      (𝓝[>] 0) (𝓝 1) →
    ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
      Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y in F '' C, f (t⁻¹ • (y - F w)) ∂μHE[n]) (𝓝[>] 0)
        (𝓝 (∫ y in (LinearMap.range (fderiv ℝ F w).toLinearMap : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
          f y ∂μHE[n])) := by
  rintro n ℓ C F hn ⟨hC, ⟨K, hK⟩, hdiff, hcont, c, hc, hlow⟩
  have hinj : Set.InjOn F C := fun v hv w hw hvw ↦ by
    have h := hlow v hv w hw
    rw [hvw, sub_self, norm_zero] at h
    have h' : ‖v - w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (v - w)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h')
  refine ⟨⟨(K : ℝ) ^ n * euclideanUnitBallVolume n / c ^ n, ?_⟩, ?_⟩
  · rintro x ⟨w, hw, rfl⟩ ρ hρ
    exact hausdorffMeasure_image_inter_closedBall_le n ℓ C F K c w hK hc
      (fun v hv ↦ hlow v hv w hw) ρ hρ
  · intro w hw hdens f
    have hnorm : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + ℓ)) => A.normDet) := continuous_normDet
    have hJ : ContinuousOn (areaJacobian F) C := hnorm.comp_continuousOn hcont
    have hJnn : ∀ v ∈ C, 0 ≤ areaJacobian F v := fun v _ =>
      LinearMap.normDet_nonneg (fderiv ℝ F v).toLinearMap
    have hJwS : ∀ v ∈ C, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (fderiv ℝ F v '' S) =
          ENNReal.ofReal (areaJacobian F v) * volume S := by
      intro v hv S
      have h := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
        (fderiv ℝ F v).toLinearMap S
      rw [finrank_euclideanSpace_fin] at h
      change (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ((fderiv ℝ F v).toLinearMap '' S) =
        ENNReal.ofReal (areaJacobian F v) * volume S
      exact h
    have harea : ∀ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ,
        ∫ y in F '' C, g y ∂μHE[n] = ∫ v in C, areaJacobian F v * g (F v) := by
      intro g
      have h := integral_area_formula_of_injective_derivative (G := ℝ) hC.isClosed.measurableSet
        (fun x hx ↦ (hdiff x hx).1) (fun x hx ↦ (hdiff x hx).2) hinj g
      rw [finrank_euclideanSpace_fin,
        show (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume from
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume n] at h
      simpa only [smul_eq_mul] using h
    have hN : ∀ t : ℝ, ∫ y in F '' C, f (t⁻¹ • (y - F w)) ∂μHE[n] =
        ∫ v in C, areaJacobian F v * f (t⁻¹ • (F v - F w)) := fun t ↦
      harea (fun y ↦ f (t⁻¹ • (y - F w)))
    have hT : ∫ y in (LinearMap.range (fderiv ℝ F w).toLinearMap : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
        f y ∂μHE[n] = areaJacobian F w * ∫ u, f (fderiv ℝ F w u) :=
      setIntegral_linearMap_range n ℓ (fderiv ℝ F w) (areaJacobian F w) (hJnn w hw) (hJwS w hw) f
    rw [hT]
    refine (tendsto_rescaled_jacobian_integral_of_density_one n ℓ C F (areaJacobian F)
      (fderiv ℝ F w) w c hC hK.continuous hJ hw (hdiff w hw).1.hasFDerivAt (hdiff w hw).2 hc
      (fun v hv ↦ hlow v hv w hw) hdens f).congr fun t ↦ ?_
    rw [hN t]
theorem ofTangentField_weight_isFiniteMeasureOnCompacts
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPm : AEMeasurable P (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule) :
    IsFiniteMeasureOnCompacts (RectifiableVarifold.ofTangentField hM hθ hPm hPt).weight := by
  have hw := RectifiableVarifold.ofTangentField_weight hM hθ hPm hPt
  refine ⟨fun K hK ↦ ?_⟩
  rw [hw, withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet]
  have hint := hθ.integrableOn_inter_compact hK
  rw [inter_comm] at hint
  calc ∫⁻ x in K ∩ M, ENNReal.ofReal (θ x) ∂μHE[n]
      ≤ ∫⁻ x in K ∩ M, ‖θ x‖ₑ ∂μHE[n] := lintegral_mono fun x ↦ Real.ofReal_le_enorm _
    _ < ⊤ := hint.2
theorem integral_ofTangentField_weight
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPm : AEMeasurable P (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) :
    ∫ y, g y ∂(RectifiableVarifold.ofTangentField hM hθ hPm hPt).weight =
      ∫ y in M, θ y * g y ∂μHE[n] := by
  have hw := RectifiableVarifold.ofTangentField_weight hM hθ hPm hPt
  rw [hw, integral_withDensity_eq_integral_toReal_smul₀
    (f := fun x ↦ ENNReal.ofReal (θ x))
    (ENNReal.measurable_ofReal.comp_aemeasurable hθ.aemeasurable)
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ hθ.nullMeasurableSet] with y hy
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hθ.positive hy).le]
theorem RectifiableVarifold.tendsto_rescaled_weight_of_piece_blowup
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (N K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (x : EuclideanSpace ℝ (Fin (n + ℓ)))
    (f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ)) {Γ L : ℝ}
    (hNm : MeasurableSet N) (hNfin : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) N ≠ ⊤)
    (hKc : IsCompact K) (hKMN : K ⊆ M ∩ N) (_hxK : x ∈ K) (hθc : ContinuousWithinAt θ K x)
    (hΓ : ∀ ρ : ℝ, 0 < ρ →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (N ∩ closedBall x ρ) ≤
        ENNReal.ofReal (Γ * ρ ^ n))
    (hA : Tendsto (fun r : ℝ ↦ (ofTangentField hM hθ hPm hPt).weight.real
      (Kᶜ ∩ closedBall x r) / r ^ n) (𝓝[>] 0) (𝓝 0))
    (hB : Tendsto (fun r : ℝ ↦ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict N).real
      (Kᶜ ∩ closedBall x r) / r ^ n) (𝓝[>] 0) (𝓝 0))
    (hI1 : Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y in N, f (t⁻¹ • (y - x)) ∂μHE[n])
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y,
      f (t⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0) (𝓝 (θ x * L)) := by
  have hfin : IsFiniteMeasureOnCompacts (ofTangentField hM hθ hPm hPt).weight :=
    ofTangentField_weight_isFiniteMeasureOnCompacts hM hθ hPm hPt
  have hint : ∀ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ,
      ∫ y, g y ∂(ofTangentField hM hθ hPm hPt).weight = ∫ y in M, θ y * g y ∂μHE[n] :=
    integral_ofTangentField_weight hM hθ hPm hPt
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKM : K ⊆ M := fun y hy ↦ (hKMN hy).1
  have hKN : K ⊆ N := fun y hy ↦ (hKMN hy).2
  have hMm := hθ.nullMeasurableSet
  obtain ⟨m, hm⟩ : ∃ m, ∀ z, ‖f z‖ ≤ m :=
    f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  obtain ⟨R, hR, hRs⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z, R < ‖z‖ → f z = 0 := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 f.hasCompactSupport.isCompact.isBounded
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z hz ↦ ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hzs
    exact absurd (hC z hzs) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hz))
  set g : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun t y ↦ f (t⁻¹ • (y - x)) with hg
  have hgc : ∀ t, Continuous (g t) := fun t ↦
    f.continuous.comp (by fun_prop)
  have hgb : ∀ t y, ‖g t y‖ ≤ m := fun t y ↦ hm _
  have hgs : ∀ t, 0 < t → ∀ y, y ∉ closedBall x (R * t) → g t y = 0 := by
    intro t ht y hy
    apply hRs
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, lt_inv_mul_iff₀ ht]
    linarith [mul_comm R t]
  have hgN : ∀ t, IntegrableOn (g t) N μHE[n] := fun t ↦
    IntegrableOn.of_bound (lt_top_iff_ne_top.2 hNfin) (hgc t).aestronglyMeasurable m
      (Eventually.of_forall (hgb t))
  have hθg : ∀ t, 0 < t → IntegrableOn (fun y ↦ θ y * g t y) M μHE[n] := by
    intro t ht
    have h1 : IntegrableOn θ (M ∩ closedBall x (R * t)) μHE[n] :=
      hθ.integrableOn_inter_compact (isCompact_closedBall _ _)
    have h2 : IntegrableOn (fun y ↦ θ y * g t y) (M ∩ closedBall x (R * t)) μHE[n] :=
      Integrable.mul_bdd h1 (hgc t).aestronglyMeasurable (Eventually.of_forall (hgb t))
    refine h2.of_ae_sdiff_eq_zero hMm (Eventually.of_forall fun y hy ↦ ?_)
    rw [hgs t ht y (fun hyB ↦ hy.2 ⟨hy.1, hyB⟩), mul_zero]
  have hdec : ∀ t, 0 < t → (t ^ n)⁻¹ * ∫ y, g t y ∂(ofTangentField hM hθ hPm hPt).weight =
      θ x * ((t ^ n)⁻¹ * ∫ y in N, g t y ∂μHE[n]) -
        θ x * ((t ^ n)⁻¹ * ∫ y in N \ K, g t y ∂μHE[n]) +
        (t ^ n)⁻¹ * ∫ y in K, (θ y - θ x) * g t y ∂μHE[n] +
        (t ^ n)⁻¹ * ∫ y in Kᶜ, g t y ∂(ofTangentField hM hθ hPm hPt).weight := by
    intro t ht
    have e1 : ∫ y, g t y ∂(ofTangentField hM hθ hPm hPt).weight = ∫ y in M, θ y * g t y ∂μHE[n] := hint (g t)
    have e2 : ∫ y in M, θ y * g t y ∂μHE[n] =
        ∫ y in K, θ y * g t y ∂μHE[n] + ∫ y in M \ K, θ y * g t y ∂μHE[n] := by
      rw [← integral_inter_add_sdiff hKm (hθg t ht), inter_eq_right.2 hKM]
    have e3 : ∫ y in M \ K, θ y * g t y ∂μHE[n] = ∫ y in Kᶜ, g t y ∂(ofTangentField hM hθ hPm hPt).weight := by
      rw [← integral_indicator hKm.compl, hint, Set.sdiff_eq, ← setIntegral_indicator hKm.compl]
      congr 1
      ext y
      by_cases hy : y ∈ Kᶜ <;> simp [indicator, hy]
    have hgK : IntegrableOn (g t) K μHE[n] := (hgN t).mono_set hKN
    have hθgK : IntegrableOn (fun y ↦ θ y * g t y) K μHE[n] := (hθg t ht).mono_set hKM
    have e4 : ∫ y in K, θ y * g t y ∂μHE[n] =
        θ x * ∫ y in K, g t y ∂μHE[n] + ∫ y in K, (θ y - θ x) * g t y ∂μHE[n] := by
      have : (fun y ↦ (θ y - θ x) * g t y) = fun y ↦ θ y * g t y - θ x * g t y := by
        ext y; ring
      rw [this, integral_sub hθgK (hgK.const_mul _), integral_const_mul]
      ring
    have e5 : ∫ y in K, g t y ∂μHE[n] = ∫ y in N, g t y ∂μHE[n] - ∫ y in N \ K, g t y ∂μHE[n] := by
      rw [← integral_inter_add_sdiff hKm (hgN t), inter_eq_right.2 hKN]
      ring
    rw [e1, e2, e3, e4, e5]
    ring
  have hRt : Tendsto (fun t : ℝ ↦ R * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ ↦ R * t) (𝓝 0) (𝓝 (R * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hR ht
  have hA' := hA.comp hRt
  have hB' := hB.comp hRt
  have hT2 : Tendsto (fun t ↦ (t ^ n)⁻¹ * ∫ y in N \ K, g t y ∂μHE[n]) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ m * R ^ n * (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict N).real
        (Kᶜ ∩ closedBall x (R * t)) / (R * t) ^ n)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hB'.const_mul (m * R ^ n)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hsplit : ∫ y in N \ K, g t y ∂μHE[n] =
        ∫ y in (N \ K) ∩ closedBall x (R * t), g t y ∂μHE[n] :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hNm.diff hKm) inter_subset_left
        (fun y hy ↦ hgs t ht' y (fun hyB ↦ hy.2 ⟨hy.1, hyB⟩))
    have hmeas : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ((N \ K) ∩ closedBall x (R * t)) < ⊤ :=
      (measure_mono (inter_subset_left.trans sdiff_subset)).trans_lt (lt_top_iff_ne_top.2 hNfin)
    have hbound := norm_setIntegral_le_of_norm_le_const hmeas (fun y _ ↦ hgb t y)
    have hreal : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).real ((N \ K) ∩ closedBall x (R * t)) =
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict N).real (Kᶜ ∩ closedBall x (R * t)) := by
      rw [Measure.real, Measure.real,
        Measure.restrict_apply (hKm.compl.inter measurableSet_closedBall)]
      congr 2
      ext y
      simp only [mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
      tauto
    rw [norm_mul, hsplit, norm_inv, norm_pow, Real.norm_of_nonneg ht'.le]
    calc (t ^ n)⁻¹ * ‖∫ y in (N \ K) ∩ closedBall x (R * t), g t y ∂μHE[n]‖
        ≤ (t ^ n)⁻¹ * (m * (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).real
            ((N \ K) ∩ closedBall x (R * t))) := by gcongr
      _ = m * R ^ n * (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict N).real
            (Kᶜ ∩ closedBall x (R * t)) / (R * t) ^ n) := by
        rw [hreal, mul_pow]
        field_simp
  have hT4 : Tendsto (fun t ↦ (t ^ n)⁻¹ * ∫ y in Kᶜ, g t y ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ m * R ^ n * ((ofTangentField hM hθ hPm hPt).weight.real
        (Kᶜ ∩ closedBall x (R * t)) / (R * t) ^ n)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hA'.const_mul (m * R ^ n)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hsplit : ∫ y in Kᶜ, g t y ∂(ofTangentField hM hθ hPm hPt).weight =
        ∫ y in Kᶜ ∩ closedBall x (R * t), g t y ∂(ofTangentField hM hθ hPm hPt).weight :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKm.compl inter_subset_left
        (fun y hy ↦ hgs t ht' y (fun hyB ↦ hy.2 ⟨hy.1, hyB⟩))
    have hmeas : (ofTangentField hM hθ hPm hPt).weight (Kᶜ ∩ closedBall x (R * t)) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt (isCompact_closedBall _ _).measure_lt_top
    rw [norm_mul, hsplit, norm_inv, norm_pow, Real.norm_of_nonneg ht'.le]
    calc (t ^ n)⁻¹ * ‖∫ y in Kᶜ ∩ closedBall x (R * t), g t y ∂(ofTangentField hM hθ hPm hPt).weight‖
        ≤ (t ^ n)⁻¹ * (m * (ofTangentField hM hθ hPm hPt).weight.real (Kᶜ ∩ closedBall x (R * t))) := by
          gcongr
          exact norm_setIntegral_le_of_norm_le_const hmeas (fun y _ ↦ hgb t y)
      _ = m * R ^ n * ((ofTangentField hM hθ hPm hPt).weight.real (Kᶜ ∩ closedBall x (R * t)) / (R * t) ^ n) := by
        rw [mul_pow]
        field_simp
  have hT3 : Tendsto (fun t ↦ (t ^ n)⁻¹ * ∫ y in K, (θ y - θ x) * g t y ∂μHE[n])
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set c := m * max Γ 0 * R ^ n + 1 with hc
    have hc0 : 0 < c := by positivity
    obtain ⟨δ, hδ, hδθ⟩ := Metric.continuousWithinAt_iff.1 hθc (ε / c) (div_pos hε hc0)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with t ht
    obtain ⟨ht0, htδ⟩ := ht
    have hRtδ : R * t < δ := by
      rw [lt_div_iff₀ hR] at htδ
      linarith [mul_comm R t]
    have hsplit : ∫ y in K, (θ y - θ x) * g t y ∂μHE[n] =
        ∫ y in K ∩ closedBall x (R * t), (θ y - θ x) * g t y ∂μHE[n] :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKm inter_subset_left
        (fun y hy ↦ by rw [hgs t ht0 y (fun hyB ↦ hy.2 ⟨hy.1, hyB⟩), mul_zero])
    have hmeasN : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (N ∩ closedBall x (R * t)) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.2 hNfin)
    have hmeasK : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (K ∩ closedBall x (R * t)) < ⊤ :=
      (measure_mono (inter_subset_inter_left _ hKN)).trans_lt hmeasN
    have hpt : ∀ y ∈ K ∩ closedBall x (R * t), ‖(θ y - θ x) * g t y‖ ≤ ε / c * m := by
      intro y hy
      rw [norm_mul]
      have h1 : dist y x < δ := lt_of_le_of_lt (mem_closedBall.1 hy.2) hRtδ
      have h2 := hδθ hy.1 h1
      rw [Real.dist_eq] at h2
      exact mul_le_mul (le_of_lt (by simpa [Real.norm_eq_abs] using h2)) (hgb t y)
        (norm_nonneg _) (div_pos hε hc0).le
    have hbound := norm_setIntegral_le_of_norm_le_const hmeasK hpt
    have hKreal : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).real (K ∩ closedBall x (R * t)) ≤
        max Γ 0 * (R * t) ^ n := by
      calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).real (K ∩ closedBall x (R * t))
          ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).real (N ∩ closedBall x (R * t)) :=
            measureReal_mono (inter_subset_inter_left _ hKN) hmeasN.ne
        _ ≤ (ENNReal.ofReal (Γ * (R * t) ^ n)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hΓ _ (mul_pos hR ht0))
        _ = max (Γ * (R * t) ^ n) 0 := ENNReal.toReal_ofReal'
        _ ≤ max Γ 0 * (R * t) ^ n := by
          have hp : 0 ≤ (R * t) ^ n := by positivity
          rcases le_total Γ 0 with h | h
          · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hp), zero_mul]
          · rw [max_eq_left h, max_eq_left (mul_nonneg h hp)]
    rw [dist_zero_right, norm_mul, hsplit, norm_inv, norm_pow, Real.norm_of_nonneg ht0.le]
    have hεc : 0 ≤ ε / c * m := mul_nonneg (div_pos hε hc0).le hm0
    calc (t ^ n)⁻¹ * ‖∫ y in K ∩ closedBall x (R * t), (θ y - θ x) * g t y ∂μHE[n]‖
        ≤ (t ^ n)⁻¹ * (ε / c * m * (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).real
            (K ∩ closedBall x (R * t))) := by gcongr
      _ ≤ (t ^ n)⁻¹ * (ε / c * m * (max Γ 0 * (R * t) ^ n)) := by gcongr
      _ = ε / c * (m * max Γ 0 * R ^ n) := by
        rw [mul_pow]
        field_simp
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hc0, hc]
        nlinarith
  have hsum := (((hI1.const_mul (θ x)).sub (hT2.const_mul (θ x))).add hT3).add hT4
  rw [mul_zero, sub_zero, add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hdec t ht).symm
theorem RectifiableVarifold.ae_tendsto_rescaled_weight_piece
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))) (hn : 0 < n)
    (hpiece : IsCompact C ∧ (∃ K : NNReal, LipschitzWith K F) ∧
      (∀ w ∈ C, DifferentiableAt ℝ F w ∧ Function.Injective (fderiv ℝ F w)) ∧
      ContinuousOn (fderiv ℝ F) C ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v ∈ C, ∀ w ∈ C, c * ‖v - w‖ ≤ ‖F v - F w‖) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ w ∈ C, F w = x → ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
      Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y,
        f (t⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0)
        (𝓝 (θ x * ∫ y in (LinearMap.range (fderiv ℝ F w).toLinearMap :
          Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n])) := by
  have hC : IsCompact C := hpiece.1
  obtain ⟨κ, hF⟩ := hpiece.2.1
  have hMm := hθ.nullMeasurableSet
  obtain ⟨⟨Γ, hΓ⟩, hblow⟩ := tendsto_rescaled_hausdorffMeasure_integral_piece n ℓ C F hn hpiece
  have hNc : IsCompact (F '' C) := hC.image hF.continuous
  have hNm : MeasurableSet (F '' C) := hNc.isClosed.measurableSet
  have hNfin : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (F '' C) ≠ ⊤ := by
    rcases (F '' C).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h, measure_empty]
      exact ENNReal.zero_ne_top
    obtain ⟨r, hr⟩ := hNc.isBounded.subset_closedBall z
    have h := hΓ z hz (max r 1) (one_pos.trans_le (le_max_right r 1))
    rw [inter_eq_left.2 (hr.trans (closedBall_subset_closedBall (le_max_left r 1)))] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨K, hK, hKnull⟩ := exists_compact_continuousOn_exhaustion (n + ℓ) (μHE[n]) (M ∩ F '' C) θ
    (hMm.inter hNm.nullMeasurableSet)
    (ne_top_of_le_ne_top hNfin (measure_mono inter_subset_right))
    (Integrable.aestronglyMeasurable (hθ.integrableOn_inter_compact hNc))
  have hfin : IsFiniteMeasureOnCompacts ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (F '' C)) := by
    have : IsFiniteMeasure ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (F '' C)) :=
      isFiniteMeasure_restrict.2 hNfin
    infer_instance
  have hA := fun k ↦ ae_tendsto_density_compl_zero n ℓ (ofTangentField hM hθ hPm hPt).weight (K k)ᶜ
    (ofTangentField_weight_isFiniteMeasureOnCompacts hM hθ hPm hPt)
    (hK k).1.isClosed.measurableSet.compl
  have hB := fun k ↦ ae_tendsto_density_compl_zero n ℓ _ (K k)ᶜ hfin
    (hK k).1.isClosed.measurableSet.compl
  have hD := ae_density_one_of_lipschitz_image n ℓ C F hC.isClosed.measurableSet ⟨κ, hF⟩
  filter_upwards [ae_restrict_mem₀ hMm, ae_restrict_of_ae (ae_all_iff.2 hA),
    ae_restrict_of_ae (ae_all_iff.2 hB), ae_restrict_of_ae hD,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hKnull)] with x hxM hxA hxB hxD hxK
  intro w hw hFw f
  have hxN : x ∈ F '' C := ⟨w, hw, hFw⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun h ↦ hxK ⟨⟨hxM, hxN⟩, h⟩)
  have hL := hblow w hw (hxD w hw hFw) f
  rw [hFw] at hL
  exact RectifiableVarifold.tendsto_rescaled_weight_of_piece_blowup hM hθ hPm hPt (F '' C) (K k) x f hNm hNfin (hK k).1
    (hK k).2.1 hk ((hK k).2.2 x hk) (hΓ x hxN) (hxA k fun h ↦ h hk) (hxB k fun h ↦ h hk) hL
end

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold
