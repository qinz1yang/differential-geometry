/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MetricSpace X]

private theorem densityNormalization_ne_zero {n r : ℝ} (hn : 0 ≤ n) (hr : 0 < r) :
    realUnitBallVolume n hn * ENNReal.ofReal r ^ n ≠ 0 :=
  mul_ne_zero (realUnitBallVolume_pos hn).ne'
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'

private theorem densityNormalization_ne_top {n : ℝ} (hn : 0 ≤ n) (r : ℝ) :
    realUnitBallVolume n hn * ENNReal.ofReal r ^ n ≠ ∞ :=
  ENNReal.mul_ne_top (realUnitBallVolume_ne_top n hn)
    (ENNReal.rpow_ne_top_of_nonneg hn ENNReal.ofReal_ne_top)

private theorem hausdorffContentOuter_eq_boundedBy
    (n : ℝ) (hn : 0 ≤ n) (δ : ℝ≥0∞) :
    hausdorffContentOuter (X := X) n hn δ =
      OuterMeasure.boundedBy (fun C => realUnitBallVolume n hn * hausdorffCoverCost n hn δ C) := by
  rw [hausdorffContentOuter, OuterMeasure.smul_boundedBy (realUnitBallVolume_ne_top n hn)]
  rfl

theorem hausdorffCoverCost_eq_of_ediam_lt
    (n : ℝ) (hn : 0 ≤ n) {δ : ℝ≥0∞} {C : Set X} (hC : ediam C < δ) :
    hausdorffCoverCost n hn δ C = (ediam C / 2) ^ n := by
  rw [hausdorffCoverCost]
  exact MeasureTheory.extend_eq (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ n) (s := C) hC

theorem hausdorffCoverCost_eq_top_of_not_ediam_lt
    (n : ℝ) (hn : 0 ≤ n) {δ : ℝ≥0∞} {C : Set X} (hC : ¬ ediam C < δ) :
    hausdorffCoverCost n hn δ C = ∞ := by
  rw [hausdorffCoverCost]
  exact MeasureTheory.extend_eq_top (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ n) (s := C) hC

theorem hausdorffContentOuter_le_hausdorffMeasure
    (n : ℝ) (hn : 0 ≤ n) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := X) n hn δ ≤ hausdorffOuterMeasure n hn := by
  rw [hausdorffOuterMeasure]
  exact le_iSup_of_le δ (le_iSup_of_le hδ le_rfl)

private theorem exists_countable_small_diameter_cover_of_content_finite
    {n : ℝ} (hn : 0 ≤ n) {δ : ℝ≥0∞} (hδ : 0 < δ) {A : Set X}
    (hfin : hausdorffContentOuter n hn δ A < ∞) :
    ∃ C : ℕ → Set X, A ⊆ ⋃ j, C j ∧ ∀ j, ediam (C j) < δ := by
  rw [hausdorffContentOuter_eq_boundedBy, OuterMeasure.boundedBy_apply] at hfin
  obtain ⟨C, hcover, hsum⟩ := (by simpa only [iInf_lt_iff] using hfin)
  refine ⟨C, hcover, fun j => ?_⟩
  rcases (C j).eq_empty_or_nonempty with hj | hj
  · simpa only [hj, ediam_empty] using hδ
  · have hterm : realUnitBallVolume n hn * hausdorffCoverCost n hn δ (C j) < ∞ :=
      ((le_iSup (fun _ : (C j).Nonempty => _) hj).trans
        (ENNReal.le_tsum (f := fun k => ⨆ _ : (C k).Nonempty,
          realUnitBallVolume n hn * hausdorffCoverCost n hn δ (C k)) j)).trans_lt hsum
    by_contra hnot
    rw [hausdorffCoverCost_eq_top_of_not_ediam_lt n hn hnot,
      ENNReal.mul_top (realUnitBallVolume_pos hn).ne'] at hterm
    exact hterm.false

theorem hausdorffContentOuter_eq_zero_of_infinite_content_zero
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hzero : hausdorffContentOuter n hn ∞ A = 0)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : hausdorffContentOuter n hn δ A = 0 := by
  apply le_antisymm _ bot_le
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  let w := realUnitBallVolume n hn
  have hw : 0 < w := realUnitBallVolume_pos hn
  have hcost : 0 < w * (δ / 2) ^ n :=
    pos_iff_ne_zero.mpr (mul_ne_zero hw.ne'
      (ENNReal.rpow_pos_of_nonneg (ENNReal.div_pos hδ.ne' (by norm_num)) hn).ne')
  have hsmall : (OuterMeasure.boundedBy
      (fun C : Set X => w * hausdorffCoverCost n hn ∞ C)) A <
      min ε (w * (δ / 2) ^ n) := by
    rw [← hausdorffContentOuter_eq_boundedBy, hzero]
    exact lt_min hε hcost
  rw [OuterMeasure.boundedBy_apply] at hsmall
  obtain ⟨C, hcover, hsum⟩ := (by simpa only [iInf_lt_iff] using hsmall)
  have hdiam : ∀ j, (C j).Nonempty → ediam (C j) < δ ∧ ediam (C j) < ∞ := by
    intro j hj
    have ht : w * hausdorffCoverCost n hn ∞ (C j) < min ε (w * (δ / 2) ^ n) :=
      ((le_iSup (fun _ : (C j).Nonempty => _) hj).trans
        (ENNReal.le_tsum (f := fun k => ⨆ _ : (C k).Nonempty,
          w * hausdorffCoverCost n hn ∞ (C k)) j)).trans_lt hsum
    have htop : ediam (C j) < ∞ := by
      by_contra hnot
      rw [hausdorffCoverCost_eq_top_of_not_ediam_lt n hn hnot, ENNReal.mul_top hw.ne'] at ht
      exact (ht.trans_le le_top).false
    refine ⟨?_, htop⟩
    by_contra hnot
    have hle : w * (δ / 2) ^ n ≤ w * hausdorffCoverCost n hn ∞ (C j) := by
      rw [hausdorffCoverCost_eq_of_ediam_lt n hn htop]
      gcongr
      exact le_of_not_gt hnot
    exact ((ht.trans_le (min_le_right _ _)).not_ge hle)
  calc
    hausdorffContentOuter n hn δ A ≤
        ∑' j, ⨆ _ : (C j).Nonempty, w * hausdorffCoverCost n hn δ (C j) := by
      rw [hausdorffContentOuter_eq_boundedBy, OuterMeasure.boundedBy_apply]
      exact iInf_le_of_le C (iInf_le_of_le hcover le_rfl)
    _ = ∑' j, ⨆ _ : (C j).Nonempty, w * hausdorffCoverCost n hn ∞ (C j) := by
      congr 1
      funext j
      apply iSup_congr
      intro hj
      rw [hausdorffCoverCost_eq_of_ediam_lt n hn (hdiam j hj).1,
        hausdorffCoverCost_eq_of_ediam_lt n hn (hdiam j hj).2]
    _ ≤ ε := (hsum.trans_le (min_le_left _ _)).le

theorem hausdorffOuterMeasure_eq_zero_iff_infinite_content_zero
    {n : ℝ} (hn : 0 ≤ n) (A : Set X) :
    hausdorffOuterMeasure n hn A = 0 ↔ hausdorffContentOuter n hn ∞ A = 0 := by
  constructor
  · intro hzero
    exact le_antisymm ((hausdorffContentOuter_le_hausdorffMeasure n hn (by simp) A).trans_eq hzero) bot_le
  · intro hzero
    rw [hausdorffOuterMeasure, OuterMeasure.iSup_apply]
    apply le_antisymm _ bot_le
    refine iSup_le fun δ => ?_
    rw [OuterMeasure.iSup_apply]
    exact iSup_le fun hδ => (hausdorffContentOuter_eq_zero_of_infinite_content_zero hn hzero hδ).le

private theorem infinite_content_eq_zero_of_uniform_ball_bound_of_small_diameter
    {n : ℝ} (hn : 0 ≤ n) {A B : Set X} (hBA : B ⊆ A)
    (hfin : hausdorffContentOuter n hn ∞ A < ∞)
    {t : ℝ≥0∞} (htfin : t ≠ ∞) (ht : t * (2 : ℝ≥0∞) ^ n < 1)
    {R : ℝ} (hR : 0 < R) (hdiam : ediam B < ENNReal.ofReal R)
    (hball : ∀ x ∈ B, ∀ r : ℝ, 0 < r → r < R →
      hausdorffContentOuter n hn ∞ (A ∩ closedBall x r) ≤
        t * (realUnitBallVolume n hn * ENNReal.ofReal r ^ n)) :
    hausdorffContentOuter n hn ∞ B = 0 := by
  let η : OuterMeasure X := hausdorffContentOuter n hn ∞
  let κ : ℝ≥0∞ := t * (2 : ℝ≥0∞) ^ n
  have hκfin : κ ≠ ∞ := ht.ne_top
  have hle : OuterMeasure.restrict B η ≤ κ • η := by
    rw [show κ • η = OuterMeasure.boundedBy
      (fun C : Set X => κ * (realUnitBallVolume n hn * hausdorffCoverCost n hn ∞ C)) by
        change κ • hausdorffContentOuter n hn ∞ = _
        rw [hausdorffContentOuter_eq_boundedBy, OuterMeasure.smul_boundedBy hκfin]
        rfl]
    apply OuterMeasure.le_boundedBy.mpr
    intro C
    rw [OuterMeasure.restrict_apply]
    rcases (C ∩ B).eq_empty_or_nonempty with hempty | hnonempty
    · simp only [hempty, measure_empty, zero_le]
    obtain ⟨x, hxC, hxB⟩ := hnonempty
    let D := C ∩ B
    have hDdiam : ediam D < ENNReal.ofReal R := (ediam_mono inter_subset_right).trans_lt hdiam
    have hDfin : ediam D ≠ ∞ := hDdiam.ne_top
    let d : ℝ := (ediam D).toReal
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hd : ENNReal.ofReal d = ediam D := ENNReal.ofReal_toReal hDfin
    have hdR : d < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp (hd.symm ▸ hDdiam)
    have hlim : Tendsto (fun r : ℝ => t * realUnitBallVolume n hn * ENNReal.ofReal r ^ n)
        (𝓝[>] d) (𝓝 (t * realUnitBallVolume n hn * ediam D ^ n)) := by
      have hpow : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ n) (𝓝[>] d)
          (𝓝 (ENNReal.ofReal d ^ n)) :=
        ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).tendsto d).mono_left
          nhdsWithin_le_nhds
      simpa only [hd] using ENNReal.Tendsto.const_mul hpow
        (Or.inr (ENNReal.mul_ne_top htfin (realUnitBallVolume_ne_top n hn)))
    have hmass : η D ≤ t * realUnitBallVolume n hn * ediam D ^ n := by
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsGT hdR] with r hr
      have hr0 : 0 < r := hd0.trans_lt hr.1
      have hsub : D ⊆ A ∩ closedBall x r := by
        intro y hy
        refine ⟨hBA hy.2, ?_⟩
        rw [mem_closedBall]
        apply (ENNReal.ofReal_le_ofReal_iff hr0.le).mp
        rw [← edist_dist]
        exact (edist_le_ediam_of_mem hy (show x ∈ D from ⟨hxC, hxB⟩)).trans
          (hd ▸ ENNReal.ofReal_le_ofReal hr.1.le)
      exact ((η.mono hsub).trans (hball x hxB r hr0 hr.2)).trans_eq (mul_assoc _ _ _).symm
    have hcost : (ediam C / 2) ^ n ≤ hausdorffCoverCost n hn ∞ C := by
      by_cases hC : ediam C < ∞
      · rw [hausdorffCoverCost_eq_of_ediam_lt n hn hC]
      · rw [hausdorffCoverCost_eq_top_of_not_ediam_lt n hn hC]
        exact le_top
    calc
      η (C ∩ B) ≤ t * realUnitBallVolume n hn * ediam D ^ n := hmass
      _ ≤ t * realUnitBallVolume n hn * ediam C ^ n := by
        gcongr
        exact inter_subset_left
      _ = κ * (realUnitBallVolume n hn * (ediam C / 2) ^ n) := by
        nth_rw 1 [show ediam C = 2 * (ediam C / 2) by
          rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hn]
        dsimp only [κ]
        ac_rfl
      _ ≤ κ * (realUnitBallVolume n hn * hausdorffCoverCost n hn ∞ C) := by gcongr
  have hBB : η B ≤ κ * η B := by
    simpa only [OuterMeasure.restrict_apply, inter_self, smul_apply, smul_eq_mul] using hle B
  by_contra hne
  have hηBfin : η B ≠ ∞ := ((η.mono hBA).trans_lt hfin).ne
  have hlt := ENNReal.mul_lt_mul_left hne hηBfin ht
  rw [one_mul] at hlt
  exact hlt.not_ge hBB

private theorem hausdorff_eq_zero_of_uniform_content_ball_bound
    {n : ℝ} (hn : 0 ≤ n) {A B : Set X} (hBA : B ⊆ A)
    {R : ℝ} (hR : 0 < R)
    (hfin : hausdorffContentOuter n hn (ENNReal.ofReal R) A < ∞)
    {t : ℝ≥0∞} (htfin : t ≠ ∞) (ht : t * (2 : ℝ≥0∞) ^ n < 1)
    (hball : ∀ x ∈ B, ∀ r : ℝ, 0 < r → r < R →
      hausdorffContentOuter n hn ∞ (A ∩ closedBall x r) ≤
        t * (realUnitBallVolume n hn * ENNReal.ofReal r ^ n)) :
    hausdorffOuterMeasure n hn B = 0 := by
  obtain ⟨C, hcover, hdiam⟩ := exists_countable_small_diameter_cover_of_content_finite
    hn (ENNReal.ofReal_pos.mpr hR) hfin
  have hinftyfin : hausdorffContentOuter n hn ∞ A < ∞ :=
    (hausdorffContent_antitone n hn le_top A).trans_lt hfin
  apply measure_mono_null (t := ⋃ j, B ∩ C j)
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (hBA hx))
    exact mem_iUnion.mpr ⟨j, hx, hj⟩
  · apply measure_iUnion_null
    intro j
    apply (hausdorffOuterMeasure_eq_zero_iff_infinite_content_zero hn _).mpr
    exact infinite_content_eq_zero_of_uniform_ball_bound_of_small_diameter hn
      (inter_subset_left.trans hBA) hinftyfin htfin ht hR
      ((ediam_mono inter_subset_right).trans_lt (hdiam j))
      (fun x hx r hr hrR => hball x hx.1 r hr hrR)

theorem hausdorffOuterMeasure_upperDensity_lt_two_neg_eq_zero
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (_hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hfin : ∀ δ : ℝ, 0 < δ → hausdorffContentOuter n hn (ENNReal.ofReal δ) A < ∞) :
    hausdorffOuterMeasure n hn {x | x ∈ A ∧
      dimensionalUpperDensity (hausdorffContentOuter n hn ∞) n hn A x < (2 : ℝ≥0∞) ^ (-n)} = 0 := by
  let E (q R : ℚ) : Set X := {x | x ∈ A ∧ ∀ r : ℝ, 0 < r → r < R →
    hausdorffContentOuter n hn ∞ (A ∩ closedBall x r) ≤
      (Real.toNNReal q : ℝ≥0∞) * (realUnitBallVolume n hn * ENNReal.ofReal r ^ n)}
  apply measure_mono_null (t := ⋃ (q : ℚ)
    (_ : (Real.toNNReal q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n < 1),
      ⋃ (R : ℚ) (_ : 0 < R), E q R)
  · intro x hx
    obtain ⟨q, _, hxq, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hx.2
    have htwo0 : (2 : ℝ≥0∞) ^ n ≠ 0 :=
      (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
    have htwofin : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hn (by norm_num)
    have hqmul : (Real.toNNReal q : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n < 1 := by
      simpa only [ENNReal.rpow_neg, ENNReal.inv_mul_cancel htwo0 htwofin] using
        ENNReal.mul_lt_mul_left htwo0 htwofin hq
    obtain ⟨R, hR, hbound⟩ := nhdsGT_zero_basis_rat.mem_iff.mp
      (eventually_lt_of_limsup_lt hxq)
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqmul, mem_iUnion.mpr
      ⟨R, mem_iUnion.mpr ⟨hR, hx.1, fun r hr hrR => ?_⟩⟩⟩⟩
    have hdiv : dimensionalDensityQuotient (hausdorffContentOuter n hn ∞) n hn A x r ≤
        (Real.toNNReal q : ℝ≥0∞) :=
      (show dimensionalDensityQuotient (hausdorffContentOuter n hn ∞) n hn A x r <
        (Real.toNNReal q : ℝ≥0∞) from hbound ⟨hr, hrR⟩).le
    exact (ENNReal.div_le_iff_le_mul (Or.inl (densityNormalization_ne_zero hn hr))
      (Or.inl (densityNormalization_ne_top hn r))).mp hdiv
  · apply measure_iUnion_null
    intro q
    apply measure_iUnion_null
    intro hq
    apply measure_iUnion_null
    intro R
    apply measure_iUnion_null
    intro hR
    have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
    exact hausdorff_eq_zero_of_uniform_content_ball_bound hn (fun _ hx => hx.1)
      hRreal (hfin R hRreal) ENNReal.coe_ne_top hq (fun _ hx => hx.2)

theorem hausdorffOuterMeasure_upperDensity_lt_two_neg_eq_zero_of_totallyBounded
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hbounded : TotallyBounded A) :
    hausdorffOuterMeasure n hn {x | x ∈ A ∧
      dimensionalUpperDensity (hausdorffContentOuter n hn ∞) n hn A x < (2 : ℝ≥0∞) ^ (-n)} = 0 := by
  apply hausdorffOuterMeasure_upperDensity_lt_two_neg_eq_zero hn hA
  intro δ hδ
  exact hausdorffContent_lt_top_of_totallyBounded hn (ENNReal.ofReal_pos.mpr hδ) hbounded

section Borel

variable [MeasurableSpace X] [BorelSpace X]

theorem ae_hausdorff_content_dimensionalUpperDensity_ge_two_neg
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hfin : ∀ δ : ℝ, 0 < δ → hausdorffContentOuter n hn (ENNReal.ofReal δ) A < ∞) :
    ∀ᵐ x ∂normalizedHausdorffMeasureReal n hn,
      x ∈ A → (2 : ℝ≥0∞) ^ (-n) ≤
        dimensionalUpperDensity (hausdorffContentOuter n hn ∞) n hn A x := by
  rw [ae_iff]
  change (normalizedHausdorffMeasureReal n hn).toOuterMeasure _ = 0
  rw [normalizedHausdorffMeasureReal_toOuterMeasure hn]
  simpa only [not_imp, not_le] using hausdorffOuterMeasure_upperDensity_lt_two_neg_eq_zero hn hA hfin

end Borel

end MeasureTheory
