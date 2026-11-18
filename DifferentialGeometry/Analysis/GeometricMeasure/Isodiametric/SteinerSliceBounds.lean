/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric.Basic

@[expose] public section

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
