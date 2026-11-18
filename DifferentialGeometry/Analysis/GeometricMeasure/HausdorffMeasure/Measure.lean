/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Topology.MetricSpace.Cover
public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.Caratheodory
public import DifferentialGeometry.Analysis.Integration.Measure.NormalizedHausdorffMeasure

@[expose] public section

open Filter Metric Set
open scoped ENNReal MeasureTheory Pointwise Topology

namespace MeasureTheory

universe u

variable {X : Type u} [EMetricSpace X]

noncomputable def realUnitBallVolume (m : ℝ) (_hm : 0 ≤ m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi ^ (m / 2) / Real.Gamma (m / 2 + 1))

theorem realUnitBallVolume_eq (m : ℝ) (hm : 0 ≤ m) :
    realUnitBallVolume m hm =
      ENNReal.ofReal (Real.pi ^ (m / 2) / Real.Gamma (m / 2 + 1)) :=
  rfl

noncomputable def hausdorffCoverCost
    (m : ℝ) (_hm : 0 ≤ m) (δ : ℝ≥0∞) (C : Set X) : ℝ≥0∞ :=
  MeasureTheory.extend
    (fun C (_ : ediam C < δ) => (ediam C / 2) ^ m) C

noncomputable def hausdorffClosedCoverCost
    (m : ℝ) (_hm : 0 ≤ m) (δ : ℝ≥0∞) (C : Set X) : ℝ≥0∞ :=
  MeasureTheory.extend
    (fun C (_ : ediam C < δ ∧ IsClosed C) => (ediam C / 2) ^ m) C

noncomputable def hausdorffContentOuter
    (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) : OuterMeasure X :=
  realUnitBallVolume m hm •
    OuterMeasure.boundedBy (hausdorffCoverCost (X := X) m hm δ)

noncomputable def hausdorffClosedContentOuter
    (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) : OuterMeasure X :=
  realUnitBallVolume m hm •
    OuterMeasure.boundedBy (hausdorffClosedCoverCost (X := X) m hm δ)

noncomputable def hausdorffContent
    (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) (A : Set X) : ℝ≥0∞ :=
  hausdorffContentOuter (X := X) m hm δ A

noncomputable def setEDist (A B : Set X) : ℝ≥0∞ :=
  ⨅ x : A, ⨅ y : B, edist (x : X) (y : X)

theorem setEDist_le_edist {A B : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ B) :
    setEDist A B ≤ edist x y :=
  iInf_le_of_le ⟨x, hx⟩ <| iInf_le_of_le ⟨y, hy⟩ le_rfl

@[simp] theorem hausdorffContent_empty (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) :
    hausdorffContent (X := X) m hm δ ∅ = 0 :=
  (hausdorffContentOuter (X := X) m hm δ).empty

theorem hausdorffClosedContentOuter_eq
    (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) :
    hausdorffClosedContentOuter (X := X) m hm δ =
      hausdorffContentOuter (X := X) m hm δ := by
  have hcost (C : Set X) :
      hausdorffCoverCost m hm δ C ≤
        hausdorffClosedCoverCost m hm δ C := by
    by_cases hd : ediam C < δ <;>
      by_cases hc : IsClosed C <;>
        simp [hausdorffCoverCost, hausdorffClosedCoverCost,
          MeasureTheory.extend, hd, hc]
  have hunrestricted_le_closed :
      OuterMeasure.boundedBy (hausdorffCoverCost (X := X) m hm δ) ≤
        OuterMeasure.boundedBy (hausdorffClosedCoverCost (X := X) m hm δ) :=
    OuterMeasure.le_boundedBy.2 fun C =>
      (OuterMeasure.boundedBy_le C).trans (hcost C)
  have hclosed_le_unrestricted :
      OuterMeasure.boundedBy (hausdorffClosedCoverCost (X := X) m hm δ) ≤
        OuterMeasure.boundedBy (hausdorffCoverCost (X := X) m hm δ) := by
    apply OuterMeasure.le_boundedBy.2
    intro C
    by_cases hd : ediam C < δ
    · calc
        OuterMeasure.boundedBy (hausdorffClosedCoverCost (X := X) m hm δ) C ≤
            OuterMeasure.boundedBy
              (hausdorffClosedCoverCost (X := X) m hm δ) (closure C) :=
          measure_mono subset_closure
        _ ≤ hausdorffClosedCoverCost m hm δ (closure C) :=
          OuterMeasure.boundedBy_le _
        _ = hausdorffCoverCost m hm δ C := by
          simp [hausdorffCoverCost, hausdorffClosedCoverCost,
            MeasureTheory.extend, ediam_closure, hd]
    · simp [hausdorffCoverCost, MeasureTheory.extend, hd]
  unfold hausdorffClosedContentOuter hausdorffContentOuter
  rw [le_antisymm hclosed_le_unrestricted hunrestricted_le_closed]

theorem hausdorffContent_union_of_le_setEDist
    (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) {A B : Set X}
    (hδ : δ ≤ setEDist A B) :
    hausdorffContent m hm δ (A ∪ B) =
      hausdorffContent m hm δ A + hausdorffContent m hm δ B := by
  rw [hausdorffContent, hausdorffContent, hausdorffContent, hausdorffContentOuter]
  simp only [smul_apply, smul_eq_mul]
  rw [OuterMeasure.boundedBy_union_of_top_of_nonempty_inter]
  · exact mul_add _ _ _
  · intro C hAC hBC
    apply MeasureTheory.extend_eq_top
    intro hC
    rcases hAC with ⟨x, hxA, hxC⟩
    rcases hBC with ⟨y, hyB, hyC⟩
    exact (hδ.trans <| (setEDist_le_edist hxA hyB).trans <|
      Metric.edist_le_ediam_of_mem hxC hyC).not_gt hC

theorem hausdorffContent_union_of_lt_half_setEDist
    (m : ℝ) (hm : 0 ≤ m) (δ : ℝ≥0∞) {A B : Set X}
    (hδ : δ < setEDist A B / 2) :
    hausdorffContent m hm δ (A ∪ B) =
      hausdorffContent m hm δ A + hausdorffContent m hm δ B :=
  hausdorffContent_union_of_le_setEDist m hm δ (hδ.le.trans ENNReal.half_le_self)

theorem hausdorffContent_lt_top_of_totallyBounded
    {m : ℝ} (hm : 0 ≤ m) {δ : ℝ≥0∞} (hδ : 0 < δ)
    {A : Set X} (hA : TotallyBounded A) :
    hausdorffContent m hm δ A < ∞ := by
  rcases ENNReal.exists_nnreal_pos_mul_lt
      (a := (2 : ℝ≥0∞)) (b := δ) ENNReal.ofNat_ne_top hδ.ne' with
    ⟨ε, hε, hεδ⟩
  rcases Metric.exists_finite_isCover_of_totallyBounded hε.ne' hA with
    ⟨N, -, hN, hcover⟩
  let _ := hN.fintype
  let ν : OuterMeasure X :=
    OuterMeasure.boundedBy (hausdorffCoverCost (X := X) m hm δ)
  have hA_cover : A ⊆ ⋃ z : N, closedEBall (z : X) (ε : ℝ≥0∞) := by
    intro x hx
    rcases hcover hx with ⟨z, hzN, hxz⟩
    refine mem_iUnion.2 ⟨⟨z, hzN⟩, ?_⟩
    simpa [Metric.mem_closedEBall] using hxz
  have hdiam (z : N) :
      ediam (closedEBall (z : X) (ε : ℝ≥0∞)) < δ :=
    Metric.ediam_closedEBall_le.trans_lt (by simpa [mul_comm] using hεδ)
  have hball (z : N) :
      ν (closedEBall (z : X) (ε : ℝ≥0∞)) ≤
        (ediam (closedEBall (z : X) (ε : ℝ≥0∞)) / 2) ^ m := by
    calc
      ν (closedEBall (z : X) (ε : ℝ≥0∞)) ≤
          hausdorffCoverCost m hm δ (closedEBall (z : X) (ε : ℝ≥0∞)) :=
        OuterMeasure.boundedBy_le _
      _ = (ediam (closedEBall (z : X) (ε : ℝ≥0∞)) / 2) ^ m := by
        simpa [hausdorffCoverCost] using
          (MeasureTheory.extend_eq
            (fun C (_ : ediam C < δ) => (ediam C / 2) ^ m) (hdiam z))
  have hball_top (z : N) :
      ν (closedEBall (z : X) (ε : ℝ≥0∞)) < ∞ :=
    (hball z).trans_lt <| ENNReal.rpow_lt_top_of_nonneg hm <|
      ENNReal.div_ne_top ((hdiam z).trans_le le_top).ne (by norm_num)
  have hνA : ν A < ∞ := by
    refine (measure_mono hA_cover).trans_lt ?_
    refine (measure_iUnion_le
      (fun z : N => closedEBall (z : X) (ε : ℝ≥0∞))).trans_lt ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun z _ => hball_top z
  rw [hausdorffContent, hausdorffContentOuter]
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by simp [realUnitBallVolume]) hνA

theorem hausdorffContent_antitone
    (m : ℝ) (hm : 0 ≤ m) {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (A : Set X) :
    hausdorffContent m hm δ₂ A ≤ hausdorffContent m hm δ₁ A := by
  have hcost : ∀ C : Set X,
      hausdorffCoverCost m hm δ₂ C ≤ hausdorffCoverCost m hm δ₁ C := by
    intro C
    by_cases hC : ediam C < δ₁
    · have hC₂ : ediam C < δ₂ := hC.trans_le hδ
      have heq₁ :
            MeasureTheory.extend
              (fun C (_ : ediam C < δ₁) => (ediam C / 2) ^ m) C =
            (ediam C / 2) ^ m :=
        MeasureTheory.extend_eq
          (m := fun C (_ : ediam C < δ₁) => (ediam C / 2) ^ m)
          (s := C) hC
      have heq₂ :
            MeasureTheory.extend
              (fun C (_ : ediam C < δ₂) => (ediam C / 2) ^ m) C =
            (ediam C / 2) ^ m :=
        MeasureTheory.extend_eq
          (m := fun C (_ : ediam C < δ₂) => (ediam C / 2) ^ m)
          (s := C) hC₂
      simp [hausdorffCoverCost, heq₁, heq₂]
    · have heq₁ :
          MeasureTheory.extend
              (fun C (_ : ediam C < δ₁) => (ediam C / 2) ^ m) C = ∞ :=
        MeasureTheory.extend_eq_top
          (m := fun C (_ : ediam C < δ₁) => (ediam C / 2) ^ m)
          (s := C) hC
      simp [hausdorffCoverCost, heq₁]
  have hb :
      OuterMeasure.boundedBy (hausdorffCoverCost (X := X) m hm δ₂) ≤
        OuterMeasure.boundedBy (hausdorffCoverCost (X := X) m hm δ₁) :=
    OuterMeasure.le_boundedBy.2 fun C =>
      (OuterMeasure.boundedBy_le C).trans (hcost C)
  rw [hausdorffContent, hausdorffContent,
    hausdorffContentOuter, hausdorffContentOuter]
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul (le_refl _) (hb A) zero_le zero_le

noncomputable def hausdorffOuterMeasure (m : ℝ) (hm : 0 ≤ m) : OuterMeasure X :=
  ⨆ (δ : ℝ≥0∞), ⨆ (_ : 0 < δ), hausdorffContentOuter (X := X) m hm δ

noncomputable def hausdorffOuterValue (m : ℝ) (hm : 0 ≤ m) (A : Set X) : ℝ≥0∞ :=
  hausdorffOuterMeasure (X := X) m hm A

theorem outerMeasure_iSup_strictDiameter_eq_mkMetric'
    (q : Set X → ℝ≥0∞) :
    (⨆ (δ : ℝ≥0∞), ⨆ (_ : 0 < δ),
      OuterMeasure.boundedBy
        (MeasureTheory.extend (fun C (_ : ediam C < δ) => q C))) =
      OuterMeasure.mkMetric' q := by
  apply le_antisymm
  · refine iSup_le fun δ => iSup_le fun hδ => ?_
    obtain ⟨r, hr, hrδ⟩ := exists_between hδ
    apply le_trans ?_ (le_iSup₂_of_le r hr le_rfl)
    apply OuterMeasure.mkMetric'.le_pre.mpr
    intro C hC
    exact (OuterMeasure.boundedBy_le C).trans_eq
      (MeasureTheory.extend_eq (fun C (_ : ediam C < δ) => q C) (hC.trans_lt hrδ))
  · refine iSup_le fun δ => iSup_le fun hδ => ?_
    apply le_trans ?_ (le_iSup₂_of_le δ hδ le_rfl)
    apply OuterMeasure.le_boundedBy.mpr
    intro C
    by_cases hC : ediam C < δ
    · rw [MeasureTheory.extend_eq (fun C (_ : ediam C < δ) => q C) hC]
      exact OuterMeasure.mkMetric'.pre_le hC.le
    · rw [MeasureTheory.extend_eq_top (fun C (_ : ediam C < δ) => q C) hC]
      exact le_top

theorem hausdorffOuterMeasure_eq_smul_mkMetric (m : ℝ) (hm : 0 ≤ m) :
    hausdorffOuterMeasure (X := X) m hm =
      realUnitBallVolume m hm • OuterMeasure.mkMetric (fun d => (d / 2) ^ m) := by
  unfold hausdorffOuterMeasure hausdorffContentOuter hausdorffCoverCost
  have h := congrArg (fun ν : OuterMeasure X => realUnitBallVolume m hm • ν)
    (outerMeasure_iSup_strictDiameter_eq_mkMetric' (fun C : Set X => (ediam C / 2) ^ m))
  simpa only [OuterMeasure.smul_iSup, OuterMeasure.mkMetric] using h

theorem hausdorffOuterMeasure_isMetric (m : ℝ) (hm : 0 ≤ m) :
    (hausdorffOuterMeasure (X := X) m hm).IsMetric := by
  rw [hausdorffOuterMeasure_eq_smul_mkMetric]
  intro A B hAB
  simp only [smul_apply, OuterMeasure.mkMetric]
  rw [OuterMeasure.mkMetric'_isMetric _ A B hAB, smul_add]

theorem hausdorffOuterValue_union_of_areSeparated (m : ℝ) (hm : 0 ≤ m)
    {A B : Set X} (hAB : Metric.AreSeparated A B) :
    hausdorffOuterValue m hm (A ∪ B) =
      hausdorffOuterValue m hm A + hausdorffOuterValue m hm B :=
  hausdorffOuterMeasure_isMetric m hm A B hAB

theorem hausdorffOuterValue_union_of_pos_setEDist (m : ℝ) (hm : 0 ≤ m)
    {A B : Set X} (hAB : 0 < setEDist A B) :
    hausdorffOuterValue m hm (A ∪ B) =
      hausdorffOuterValue m hm A + hausdorffOuterValue m hm B := by
  apply hausdorffOuterValue_union_of_areSeparated m hm
  refine ⟨setEDist A B, hAB.ne', fun x hx y hy => ?_⟩
  exact iInf_le_of_le ⟨x, hx⟩ <| iInf_le_of_le ⟨y, hy⟩ le_rfl

theorem realUnitBallVolume_pos {m : ℝ} (hm : 0 ≤ m) : 0 < realUnitBallVolume m hm := by
  rw [realUnitBallVolume, ENNReal.ofReal_pos]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by linarith))

theorem realUnitBallVolume_ne_top (m : ℝ) (hm : 0 ≤ m) : realUnitBallVolume m hm ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[simp] theorem realUnitBallVolume_zero : realUnitBallVolume 0 le_rfl = 1 := by
  simp [realUnitBallVolume, Real.Gamma_one]

@[simp] theorem realUnitBallVolume_one : realUnitBallVolume 1 zero_le_one = 2 := by
  have h : Real.pi ^ ((1 : ℝ) / 2) / Real.Gamma (1 / 2 + 1) = 2 := by
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  simpa only [realUnitBallVolume, h] using (ENNReal.ofReal_ofNat (n := 2))

section Borel

variable [MeasurableSpace X] [BorelSpace X]

noncomputable def normalizedHausdorffMeasureReal (m : ℝ) (hm : 0 ≤ m) : Measure X :=
  (realUnitBallVolume m hm / (2 : ℝ≥0∞) ^ m) • μH[m]

private lemma normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure (n : ℕ) :
    (normalizedHausdorffMeasure n : Measure X) = Measure.euclideanHausdorffMeasure n := by
  simp only [normalizedHausdorffMeasure, euclideanHausdorffFactor,
    Measure.euclideanHausdorffMeasure_def, finrank_euclideanSpace, Fintype.card_fin]

theorem normalizedHausdorffMeasure_isMetric (n : ℕ) :
    (normalizedHausdorffMeasure (X := X) n).toOuterMeasure.IsMetric := by
  have hbase :
      (Measure.hausdorffMeasure (X := X) (n : ℝ)).toOuterMeasure.IsMetric := by
    rw [Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
    exact OuterMeasure.mkMetric'_isMetric _
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    Measure.euclideanHausdorffMeasure_def, Measure.smul_toOuterMeasure]
  intro A B hAB
  simp only [smul_apply]
  rw [hbase A B hAB, smul_add]

theorem normalizedHausdorffMeasure_union_of_areSeparated (n : ℕ)
    {A B : Set X} (hAB : Metric.AreSeparated A B) :
    normalizedHausdorffMeasure n (A ∪ B) =
      normalizedHausdorffMeasure n A + normalizedHausdorffMeasure n B := by
  change (normalizedHausdorffMeasure n).toOuterMeasure (A ∪ B) = _
  exact normalizedHausdorffMeasure_isMetric n A B hAB

@[simp] theorem normalizedHausdorffMeasure_zero_singleton (x : X) :
    normalizedHausdorffMeasure 0 ({x} : Set X) = 1 := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]

theorem normalizedHausdorffMeasure_isometry_image
    {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (n : ℕ) {f : X → Y} (hf : Isometry f) (A : Set X) :
    normalizedHausdorffMeasure n (f '' A) = normalizedHausdorffMeasure n A := by
  simp only [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact hf.euclideanHausdorffMeasure_image A

theorem normalizedHausdorffMeasure_smul
    {𝕜 E : Type*} [NormedAddCommGroup E] [NormedDivisionRing 𝕜]
    [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) {r : 𝕜} (hr : r ≠ 0) (A : Set E) :
    normalizedHausdorffMeasure n (r • A) =
      ‖r‖₊ ^ n • normalizedHausdorffMeasure n A := by
  simp only [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact Measure.euclideanHausdorffMeasure_smul₀ n hr A

theorem hausdorffOuterMeasure_eq_scaled_hausdorffMeasure
    {m : ℝ} (hm : 0 ≤ m) :
    hausdorffOuterMeasure (X := X) m hm =
      (realUnitBallVolume m hm / (2 : ℝ≥0∞) ^ m) •
        (Measure.hausdorffMeasure (X := X) m).toOuterMeasure := by
  have hpow0 : (2 : ℝ≥0∞) ^ m ≠ 0 := by simp
  have hpowfin : (2 : ℝ≥0∞) ^ m ≠ ∞ := by simp
  have hfun : (fun d : ℝ≥0∞ => (d / 2) ^ m) =
      ((2 : ℝ≥0∞) ^ m)⁻¹ • (fun d : ℝ≥0∞ => d ^ m) := by
    funext d
    rw [ENNReal.div_rpow_of_nonneg d 2 hm]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hausdorffOuterMeasure_eq_smul_mkMetric, hfun,
    OuterMeasure.mkMetric_smul _ (ENNReal.inv_ne_top.mpr hpow0)
      (ENNReal.inv_ne_zero.mpr hpowfin), smul_smul]
  rw [Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
  rfl

theorem normalizedHausdorffMeasureReal_toOuterMeasure {m : ℝ} (hm : 0 ≤ m) :
    (normalizedHausdorffMeasureReal (X := X) m hm).toOuterMeasure =
      hausdorffOuterMeasure (X := X) m hm := by
  rw [normalizedHausdorffMeasureReal, Measure.smul_toOuterMeasure,
    hausdorffOuterMeasure_eq_scaled_hausdorffMeasure hm]

theorem hausdorffOuterValue_eq_normalizedHausdorffMeasureReal
    {m : ℝ} (hm : 0 ≤ m) (A : Set X) :
    hausdorffOuterValue m hm A = normalizedHausdorffMeasureReal m hm A := by
  rw [hausdorffOuterValue, ← normalizedHausdorffMeasureReal_toOuterMeasure hm]
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem hausdorffOuterMeasure_isBorelRegular {m : ℝ} (hm : 0 ≤ m) :
    OuterMeasure.IsBorelRegular (hausdorffOuterMeasure (X := X) m hm) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  rw [← normalizedHausdorffMeasureReal_toOuterMeasure hm]
  exact OuterMeasure.measure_toOuterMeasure_isBorelRegular _

theorem normalizedHausdorffMeasureReal_zero :
    normalizedHausdorffMeasureReal (X := X) 0 le_rfl = normalizedHausdorffMeasure 0 := by
  simp [normalizedHausdorffMeasureReal, normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    Measure.euclideanHausdorffMeasure_zero]

theorem normalizedHausdorffMeasureReal_one :
    normalizedHausdorffMeasureReal (X := X) 1 zero_le_one = normalizedHausdorffMeasure 1 := by
  have hreal : (normalizedHausdorffMeasure 1 : Measure ℝ) = volume := by
    rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
    simpa only [Module.finrank_self] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  have hc := congrArg (fun ν : Measure ℝ => ν (Ioo 0 1)) hreal
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    Measure.euclideanHausdorffMeasure_def] at hc
  simp only [Measure.smul_apply, Nat.cast_one,
    hausdorffMeasure_real, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul] at hc
  have hc' := ENNReal.coe_eq_one.mp (by simpa using hc)
  rw [normalizedHausdorffMeasureReal, realUnitBallVolume_one,
    normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    Measure.euclideanHausdorffMeasure_def]
  norm_num [hc']
  rw [ENNReal.div_self (by norm_num) (by norm_num), one_smul]

theorem hausdorffOuterMeasure_nat_eq_smul_volume (n : ℕ) :
    hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin n)) (n : ℝ) (Nat.cast_nonneg n) =
      ((realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) / (2 : ℝ≥0∞) ^ (n : ℝ)) *
        (Measure.addHaarScalarFactor
          (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) volume : ℝ≥0∞)) •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure := by
  rw [hausdorffOuterMeasure_eq_scaled_hausdorffMeasure (Nat.cast_nonneg n)]
  have h := Measure.isAddLeftInvariant_eq_smul
    (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) volume
  conv_lhs => rw [h]
  rw [Measure.smul_toOuterMeasure, ENNReal.smul_def, smul_smul]

theorem hausdorffOuterMeasure_euclidean_zero_eq_volume :
    hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin 0)) 0 le_rfl =
      (volume : Measure (EuclideanSpace ℝ (Fin 0))).toOuterMeasure := by
  rw [← normalizedHausdorffMeasureReal_toOuterMeasure le_rfl,
    normalizedHausdorffMeasureReal_zero, normalizedHausdorffMeasure_euclidean]

theorem hausdorffOuterMeasure_euclidean_one_eq_volume :
    hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin 1)) 1 zero_le_one =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure := by
  rw [← normalizedHausdorffMeasureReal_toOuterMeasure zero_le_one,
    normalizedHausdorffMeasureReal_one, normalizedHausdorffMeasure_euclidean]

end Borel

end MeasureTheory
