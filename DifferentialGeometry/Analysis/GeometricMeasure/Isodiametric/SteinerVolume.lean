/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.EuclideanUpper

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric

theorem exists_compact_superset_same_ediam
    {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ A ⊆ K ∧
      ediam K = ediam A ∧ volume A ≤ volume K :=
  ⟨closure A, hA.isCompact_closure, subset_closure, ediam_closure A,
    measure_mono subset_closure⟩

theorem subset_closedBall_half_diam_of_neg_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    (hA : Bornology.IsBounded A) (hneg : ∀ x ∈ A, -x ∈ A) :
    A ⊆ closedBall 0 (diam A / 2) := by
  intro x hx
  have hdist := dist_le_diam_of_mem hA hx (hneg x hx)
  rw [dist_eq_norm_sub, sub_neg_eq_add, ← two_smul ℝ, norm_smul] at hdist
  norm_num at hdist
  rw [mem_closedBall, dist_zero_right]
  linarith

theorem volume_le_normalized_diameter_pow_of_neg_mem
    {n : ℕ} (hn : 0 < n) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hneg : ∀ x ∈ A, -x ∈ A) :
    volume A ≤
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ n := by
  by_cases hfin : ediam A = ∞
  · rw [hfin, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      ENNReal.top_pow hn.ne',
      ENNReal.mul_top (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne']
    exact le_top
  have hA : Bornology.IsBounded A := isBounded_iff_ediam_ne_top.mpr hfin
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hball : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (diam A / 2)) =
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal (diam A / 2) ^ n := by
    have hpow : Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, realUnitBallVolume, hpow, mul_comm]
  calc
    volume A ≤ volume (closedBall 0 (diam A / 2)) :=
      measure_mono (subset_closedBall_half_diam_of_neg_mem hA hneg)
    _ = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal (diam A / 2) ^ n :=
      hball
    _ = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ n := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat, diam, ENNReal.ofReal_toReal hfin]

theorem hausdorffContentOuter_euclidean_one_eq_volume
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := EuclideanSpace ℝ (Fin 1)) 1 zero_le_one δ =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure := by
  refine le_antisymm (by
    simpa only [Nat.cast_one] using
      (hausdorffContentOuter_euclidean_le_volume (n := 1) (by decide) hδ)) ?_
  rw [hausdorffContentOuter, OuterMeasure.smul_boundedBy (realUnitBallVolume_ne_top 1 zero_le_one)]
  apply OuterMeasure.le_boundedBy.mpr
  intro C
  change volume C ≤ realUnitBallVolume 1 zero_le_one * hausdorffCoverCost 1 zero_le_one δ C
  by_cases hC : ediam C < δ
  · rw [hausdorffCoverCost,
      extend_eq (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ (1 : ℝ)) (s := C) hC]
    rw [realUnitBallVolume_one, ENNReal.rpow_one,
      ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr
    calc
      volume C = volume (e ⁻¹' C) :=
        (e.measurePreserving.measure_preimage_emb
          e.toHomeomorph.toMeasurableEquiv.measurableEmbedding C).symm
      _ ≤ ediam (e ⁻¹' C) := Real.volume_le_diam _
      _ = ediam C := e.toIsometryEquiv.ediam_preimage C
  · simp [hausdorffCoverCost, extend, hC, realUnitBallVolume_one]

theorem volume_euclidean_zero_univ :
    volume (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have hu : ({0} : Set (EuclideanSpace ℝ (Fin 0))) = univ :=
    (singleton_nonempty 0).eq_univ
  rw [← hu, ← normalizedHausdorffMeasure_euclidean 0,
    normalizedHausdorffMeasure_zero_singleton]

theorem isodiametric_zero (A : Set (EuclideanSpace ℝ (Fin 0))) :
    volume A ≤ realUnitBallVolume 0 le_rfl * (ediam A / 2) ^ (0 : ℝ) := by
  simpa only [realUnitBallVolume_zero, ENNReal.rpow_zero, mul_one,
    volume_euclidean_zero_univ] using
    (measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin 0)))) (subset_univ A))

theorem hausdorffContentOuter_euclidean_zero_eq_volume
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := EuclideanSpace ℝ (Fin 0)) 0 le_rfl δ =
      (volume : Measure (EuclideanSpace ℝ (Fin 0))).toOuterMeasure := by
  have hcost (C : Set (EuclideanSpace ℝ (Fin 0))) :
      hausdorffCoverCost 0 le_rfl δ C = 1 := by
    have hC : C.Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    simp [hausdorffCoverCost, extend, hC.ediam_eq, hδ]
  rw [hausdorffContentOuter, realUnitBallVolume_zero, one_smul]
  apply le_antisymm
  · intro C
    rcases C.eq_empty_or_nonempty with rfl | hC
    · simp
    · rw [hC.eq_univ]
      change OuterMeasure.boundedBy (hausdorffCoverCost 0 le_rfl δ) univ ≤ volume univ
      rw [volume_euclidean_zero_univ]
      exact (OuterMeasure.boundedBy_le _).trans_eq (hcost _)
  · apply OuterMeasure.le_boundedBy.mpr
    intro C
    rw [hcost]
    change volume C ≤ 1
    exact (measure_mono (subset_univ C)).trans_eq volume_euclidean_zero_univ

theorem hausdorffContent_eq_volume_zero_one {n : ℕ} (hn : n ≤ 1)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A = hausdorffOuterValue (n : ℝ) (Nat.cast_nonneg n) A ∧
      hausdorffOuterValue (n : ℝ) (Nat.cast_nonneg n) A =
        hausdorffContent (n : ℝ) (Nat.cast_nonneg n) δ A := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [hausdorffOuterValue, hausdorffContent,
      hausdorffOuterMeasure_euclidean_zero_eq_volume,
      hausdorffContentOuter_euclidean_zero_eq_volume hδ]
  · simp [hausdorffOuterValue, hausdorffContent,
      hausdorffOuterMeasure_euclidean_one_eq_volume,
      hausdorffContentOuter_euclidean_one_eq_volume hδ]

end DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Steiner

theorem volume_add_le_twice_of_cross_dist_le
    {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ}
    (hcross : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d) :
    volume A + volume B ≤ ENNReal.ofReal (2 * d) := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hdist (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) :
      a - b ≤ d ∧ b - a ≤ d :=
    abs_sub_le_iff.mp (by simpa only [Real.dist_eq] using hcross a ha b hb)
  have hAl : BddBelow A := ⟨b₀ - d, fun a ha => by have := (hdist a ha b₀ hb₀).2; linarith⟩
  have hAu : BddAbove A := ⟨b₀ + d, fun a ha => by have := (hdist a ha b₀ hb₀).1; linarith⟩
  have hBl : BddBelow B := ⟨a₀ - d, fun b hb => by have := (hdist a₀ ha₀ b hb).1; linarith⟩
  have hBu : BddAbove B := ⟨a₀ + d, fun b hb => by have := (hdist a₀ ha₀ b hb).2; linarith⟩
  have hAB : sSup A ≤ d + sInf B := by
    apply csSup_le ⟨a₀, ha₀⟩
    intro a ha
    have h : a - d ≤ sInf B := le_csInf ⟨b₀, hb₀⟩ fun b hb => by
      have := (hdist a ha b hb).1
      linarith
    linarith
  have hBA : sSup B ≤ d + sInf A := by
    apply csSup_le ⟨b₀, hb₀⟩
    intro b hb
    have h : b - d ≤ sInf A := le_csInf ⟨a₀, ha₀⟩ fun a ha => by
      have := (hdist a ha b hb).2
      linarith
    linarith
  have hwidthA : 0 ≤ sSup A - sInf A :=
    sub_nonneg.mpr ((csInf_le hAl ha₀).trans (le_csSup hAu ha₀))
  have hwidthB : 0 ≤ sSup B - sInf B :=
    sub_nonneg.mpr ((csInf_le hBl hb₀).trans (le_csSup hBu hb₀))
  calc
    volume A + volume B ≤
        volume (Icc (sInf A) (sSup A)) + volume (Icc (sInf B) (sSup B)) :=
      add_le_add (measure_mono (subset_Icc_csInf_csSup hAl hAu))
        (measure_mono (subset_Icc_csInf_csSup hBl hBu))
    _ = ENNReal.ofReal ((sSup A - sInf A) + (sSup B - sInf B)) := by
      rw [Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_add hwidthA hwidthB]
    _ ≤ ENNReal.ofReal (2 * d) := ENNReal.ofReal_le_ofReal (by linarith)

theorem dist_le_of_abs_le_half_volume
    {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ}
    (hcross : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d) {x y : ℝ}
    (hx : |x| ≤ (volume A).toReal / 2) (hy : |y| ≤ (volume B).toReal / 2) :
    dist x y ≤ d := by
  have hsum := volume_add_le_twice_of_cross_dist_le hA hB hcross
  have hfin : volume A + volume B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
  have hAfin : volume A ≠ ∞ := (ENNReal.add_ne_top.mp hfin).1
  have hBfin : volume B ≠ ∞ := (ENNReal.add_ne_top.mp hfin).2
  have hd : 0 ≤ d := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact dist_nonneg.trans (hcross a ha b hb)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_add hAfin hBfin, ENNReal.toReal_ofReal (by positivity)] at hreal
  calc
    dist x y = |x - y| := Real.dist_eq _ _
    _ ≤ |x| + |y| := abs_sub _ _
    _ ≤ (volume A).toReal / 2 + (volume B).toReal / 2 := add_le_add hx hy
    _ ≤ d := by linarith

open Classical in
noncomputable def centeredSlice (A : Set ℝ) : Set ℝ :=
  if A = ∅ then ∅
  else if volume A = ∞ then Set.univ
  else Icc (-(volume A).toReal / 2) ((volume A).toReal / 2)

theorem isClosed_centeredSlice (A : Set ℝ) : IsClosed (centeredSlice A) := by
  by_cases hA : A = ∅
  · simp [centeredSlice, hA]
  · by_cases hinf : volume A = ∞
    · simp [centeredSlice, hA, hinf]
    · simp [centeredSlice, hA, hinf, isClosed_Icc]

theorem volume_centeredSlice {A : Set ℝ} (hfin : volume A ≠ ∞) :
    volume (centeredSlice A) = volume A := by
  by_cases hA : A = ∅
  · simp [centeredSlice, hA]
  · simp only [centeredSlice, hA, ↓reduceIte, hfin, Real.volume_Icc]
    convert ENNReal.ofReal_toReal hfin using 1
    congr 1
    ring

theorem neg_mem_centeredSlice {A : Set ℝ} {x : ℝ} (hx : x ∈ centeredSlice A) :
    -x ∈ centeredSlice A := by
  by_cases hA : A = ∅
  · simp [centeredSlice, hA] at hx
  · by_cases hinf : volume A = ∞
    · simp [centeredSlice, hA, hinf]
    · simp only [centeredSlice, hA, ↓reduceIte, hinf, mem_Icc] at hx ⊢
      constructor <;> linarith

theorem dist_le_centeredSlice
    {A B : Set ℝ} {d : ℝ} (hcross : ∀ a ∈ A, ∀ b ∈ B, dist a b ≤ d)
    {x y : ℝ} (hx : x ∈ centeredSlice A) (hy : y ∈ centeredSlice B) :
    dist x y ≤ d := by
  by_cases hA : A = ∅
  · simp [centeredSlice, hA] at hx
  · by_cases hB : B = ∅
    · simp [centeredSlice, hB] at hy
    · have hsum := volume_add_le_twice_of_cross_dist_le
        (nonempty_iff_ne_empty.mpr hA) (nonempty_iff_ne_empty.mpr hB) hcross
      have hfin : volume A + volume B ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
      have hAfin : volume A ≠ ∞ := (ENNReal.add_ne_top.mp hfin).1
      have hBfin : volume B ≠ ∞ := (ENNReal.add_ne_top.mp hfin).2
      simp only [centeredSlice, hA, ↓reduceIte, hAfin, hB, hBfin, mem_Icc] at hx hy
      exact dist_le_of_abs_le_half_volume
        (nonempty_iff_ne_empty.mpr hA) (nonempty_iff_ne_empty.mpr hB) hcross
        (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)

end DifferentialGeometry.Analysis.GeometricMeasure.Steiner

open Metric Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Steiner

private theorem euclidean_dist_sq_coordinate_update {n : ℕ} (j : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    dist (WithLp.toLp 2 (Function.update x.ofLp j a))
      (WithLp.toLp 2 (Function.update y.ofLp j b)) ^ 2 =
      dist x y ^ 2 - dist (x j) (y j) ^ 2 + dist a b ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  have hsum := Finset.sum_erase_add Finset.univ
    (fun i : Fin n => dist (x i) (y i) ^ 2) (Finset.mem_univ j)
  have hsum' := Finset.sum_erase_add Finset.univ
    (fun i : Fin n => dist (Function.update x.ofLp j a i)
      (Function.update y.ofLp j b i) ^ 2) (Finset.mem_univ j)
  have hrest : (∑ i ∈ Finset.univ.erase j,
      dist (Function.update x.ofLp j a i) (Function.update y.ofLp j b i) ^ 2) =
      ∑ i ∈ Finset.univ.erase j, dist (x i) (y i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hrest, Function.update_self, Function.update_self] at hsum'
  linarith

def coordinateSlice {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {t | WithLp.toLp 2 (Function.update x.ofLp j t) ∈ A}

noncomputable def steinerSymmetrization {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x j ∈ centeredSlice (coordinateSlice j A x)}

theorem ediam_steinerSymmetrization_le {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ediam (steinerSymmetrization j A) ≤ ediam A := by
  by_cases hfin : ediam A = ∞
  · rw [hfin]
    exact le_top
  have hbounded : Bornology.IsBounded A := isBounded_iff_ediam_ne_top.mpr hfin
  have hdiam : ediam (steinerSymmetrization j A) ≤ ENNReal.ofReal (diam A) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    change x j ∈ centeredSlice (coordinateSlice j A x) at hx
    change y j ∈ centeredSlice (coordinateSlice j A y) at hy
    have hxn : (coordinateSlice j A x).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hempty
      simp [centeredSlice, hempty] at hx
    have hyn : (coordinateSlice j A y).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hempty
      simp [centeredSlice, hempty] at hy
    let D : ℝ := diam A ^ 2 - dist x y ^ 2 + dist (x j) (y j) ^ 2
    have hsq (a : ℝ) (ha : a ∈ coordinateSlice j A x)
        (b : ℝ) (hb : b ∈ coordinateSlice j A y) : dist a b ^ 2 ≤ D := by
      have hd := dist_le_diam_of_mem hbounded ha hb
      have hsq' : dist (WithLp.toLp 2 (Function.update x.ofLp j a))
          (WithLp.toLp 2 (Function.update y.ofLp j b)) ^ 2 ≤ diam A ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hd 2
      rw [euclidean_dist_sq_coordinate_update] at hsq'
      dsimp [D]
      linarith
    have hD : 0 ≤ D := by
      obtain ⟨a, ha⟩ := hxn
      obtain ⟨b, hb⟩ := hyn
      exact (sq_nonneg (dist a b)).trans (hsq a ha b hb)
    have hcross : ∀ a ∈ coordinateSlice j A x,
        ∀ b ∈ coordinateSlice j A y, dist a b ≤ Real.sqrt D := by
      intro a ha b hb
      have h := hsq a ha b hb
      have hsqrt := Real.sq_sqrt hD
      nlinarith [dist_nonneg (x := a) (y := b), Real.sqrt_nonneg D]
    have hcentered := dist_le_centeredSlice hcross hx hy
    have hsqrt := Real.sq_sqrt hD
    have hcentered_sq : dist (x j) (y j) ^ 2 ≤ D := by
      nlinarith [dist_nonneg (x := x j) (y := y j), Real.sqrt_nonneg D]
    dsimp [D] at hcentered_sq
    nlinarith [dist_nonneg (x := x) (y := y), diam_nonneg (s := A)]
  simpa only [diam, ENNReal.ofReal_toReal hfin] using hdiam

end DifferentialGeometry.Analysis.GeometricMeasure.Steiner

open Metric Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Steiner

theorem volume_le_volume_steinerSymmetrization
    {n : ℕ} (j : Fin n) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    volume A ≤ volume (steinerSymmetrization j A) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    let φ : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun p => WithLp.toLp 2 (e.symm p)
    have hφ : MeasurePreserving φ volume volume :=
      (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
        (MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ j))
    have hφcoord (t : ℝ) (z : Fin n → ℝ) : φ (t, z) j = t :=
      Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) j t z
    let S := steinerSymmetrization j A
    let T := toMeasurable volume S
    have hT : MeasurableSet T := measurableSet_toMeasurable volume S
    have hTA : S ⊆ T := subset_toMeasurable volume S
    have hslice (t : ℝ) (z : Fin n → ℝ) :
        coordinateSlice j A (φ (t, z)) = (fun s => φ (s, z)) ⁻¹' A := by
      ext s
      change (WithLp.toLp 2 (Function.update (j.insertNth t z) j s) ∈ A) ↔
        WithLp.toLp 2 (j.insertNth s z) ∈ A
      rw [Fin.update_insertNth]
    have hfinite (z : Fin n → ℝ) : volume ((fun t => φ (t, z)) ⁻¹' A) ≠ ∞ := by
      have hproj : IsCompact ((fun x : EuclideanSpace ℝ (Fin (n + 1)) => x j) '' A) :=
        hA.image (by fun_prop)
      have hsub : (fun t => φ (t, z)) ⁻¹' A ⊆
          (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x j) '' A := by
        intro t ht
        exact ⟨φ (t, z), ht, hφcoord t z⟩
      exact (measure_lt_top_of_subset hsub hproj.measure_lt_top.ne).ne
    calc
      volume A = volume (φ ⁻¹' A) := (hφ.measure_preimage hA.measurableSet.nullMeasurableSet).symm
      _ = ∫⁻ z : Fin n → ℝ, volume ((fun t => φ (t, z)) ⁻¹' A) :=
        Measure.prod_apply_symm (hA.measurableSet.preimage hφ.measurable)
      _ = ∫⁻ z : Fin n → ℝ, volume (centeredSlice ((fun t => φ (t, z)) ⁻¹' A)) := by
        apply lintegral_congr
        intro z
        exact (volume_centeredSlice (hfinite z)).symm
      _ ≤ ∫⁻ z : Fin n → ℝ, volume ((fun t => φ (t, z)) ⁻¹' T) := by
        apply lintegral_mono
        intro z
        apply measure_mono
        intro t ht
        apply hTA
        change φ (t, z) j ∈ centeredSlice (coordinateSlice j A (φ (t, z)))
        rw [hφcoord, hslice]
        exact ht
      _ = volume (φ ⁻¹' T) := (Measure.prod_apply_symm (hT.preimage hφ.measurable)).symm
      _ = volume T := hφ.measure_preimage hT.nullMeasurableSet
      _ = volume S := measure_toMeasurable S

noncomputable def compactSteiner {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  closure (steinerSymmetrization j A)

theorem ediam_compactSteiner_le {n : ℕ} (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) : ediam (compactSteiner j A) ≤ ediam A := by
  rw [compactSteiner, ediam_closure]
  exact ediam_steinerSymmetrization_le j A

theorem isCompact_compactSteiner {n : ℕ} (j : Fin n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    IsCompact (compactSteiner j A) := by
  apply Bornology.IsBounded.isCompact_closure
  apply isBounded_iff_ediam_ne_top.mpr
  exact ne_top_of_le_ne_top hA.isBounded.ediam_ne_top (ediam_steinerSymmetrization_le j A)

theorem volume_le_volume_compactSteiner {n : ℕ} (j : Fin n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    volume A ≤ volume (compactSteiner j A) :=
  (volume_le_volume_steinerSymmetrization j hA).trans (measure_mono subset_closure)

end DifferentialGeometry.Analysis.GeometricMeasure.Steiner
