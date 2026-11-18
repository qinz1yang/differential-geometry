/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.ContentDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.HausdorffComparison

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MetricSpace X]

private theorem hausdorff_upperDensity_superlevel_eq_zero
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hAfin : hausdorffOuterMeasure n hn A < ∞)
    {t : ℝ≥0∞} (ht : 1 < t) :
    hausdorffOuterMeasure n hn
      {x | x ∈ A ∧ t ≤ dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x} = 0 := by
  let H : OuterMeasure X := hausdorffOuterMeasure n hn
  have hH : OuterMeasure.IsBorelRegular H := hausdorffOuterMeasure_isBorelRegular hn
  let η := OuterMeasure.restrict A H
  have hη : OuterMeasure.IsBorelRegular η := hH.restrict hA hAfin
  have hopen : OuterMeasure.IsOpenSigmaFinite η := (OuterMeasure.isOpenSigmaFinite_iff η).mpr
    ⟨fun _ : ℕ => univ, fun _ => ⟨isOpen_univ, by
      simpa only [η, OuterMeasure.restrict_apply, univ_inter] using hAfin⟩,
      iUnion_const univ⟩
  let E := {x | x ∈ A ∧ t ≤ dimensionalUpperDensity H n hn A x}
  have hEA : E ⊆ A := fun _ hx => hx.1
  have hηE : η E = H E := by
    rw [OuterMeasure.restrict_apply, inter_eq_left.mpr hEA]
  have hbound : t * H E ≤ H E := calc
    t * H E ≤ ⨅ (U : Set X) (_ : E ⊆ U) (_ : IsOpen U), η U := by
      refine le_iInf fun U => le_iInf fun hEU => le_iInf fun hU => ?_
      have hcomp := mul_hausdorffOuterMeasure_le_of_le_dimensionalUpperDensity H
        hH.borel_le_caratheodory hn E (A ∩ U) t (fun x hx => by
          rw [dimensionalUpperDensity_inter_of_mem_nhds H n hn A U x (hU.mem_nhds (hEU hx))]
          exact hx.2)
      simpa only [η, OuterMeasure.restrict_apply, inter_comm U A] using hcomp
    _ = η E := (hη.measure_eq_iInf_isOpen_of_closedSetsAreGDelta hopen
      (OuterMeasure.closedSetsAreGDelta_iff.mpr fun _ h => h.isGδ) E).symm
    _ = H E := hηE
  by_contra hne
  have hfin : H E ≠ ∞ := ((H.mono hEA).trans_lt hAfin).ne
  have hlt := ENNReal.mul_lt_mul_left hne hfin ht
  rw [one_mul] at hlt
  exact hlt.not_ge hbound

theorem hausdorffOuterMeasure_upperDensity_superlevel_eq_zero
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hAfin : hausdorffOuterMeasure n hn A < ∞) :
    hausdorffOuterMeasure n hn
      {x | x ∈ A ∧ 1 < dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x} = 0 := by
  apply measure_mono_null (t := ⋃ (q : ℚ) (_ : 1 < (Real.toNNReal q : ℝ≥0∞)),
    {x | x ∈ A ∧ (Real.toNNReal q : ℝ≥0∞) ≤
      dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x})
  · intro x hx
    obtain ⟨q, _, hq, hqx⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hx.2
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hx.1, hqx.le⟩⟩
  · exact measure_iUnion_null fun _ => measure_iUnion_null fun hq =>
      hausdorff_upperDensity_superlevel_eq_zero hn hA hAfin hq

section Borel

variable [MeasurableSpace X] [BorelSpace X]

theorem ae_hausdorff_dimensionalUpperDensity_le_one
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hAfin : hausdorffOuterMeasure n hn A < ∞) :
    ∀ᵐ x ∂normalizedHausdorffMeasureReal n hn,
      x ∈ A → dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x ≤ 1 := by
  rw [ae_iff]
  change (normalizedHausdorffMeasureReal n hn).toOuterMeasure _ = 0
  rw [normalizedHausdorffMeasureReal_toOuterMeasure hn]
  simpa only [not_imp, not_le] using hausdorffOuterMeasure_upperDensity_superlevel_eq_zero hn hA hAfin

theorem hausdorffOuterMeasure_upperDensity_bounds
    {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hAfin : hausdorffOuterMeasure n hn A < ∞) :
    ∀ᵐ x ∂normalizedHausdorffMeasureReal n hn, x ∈ A →
      (2 : ℝ≥0∞) ^ (-n) ≤ dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x ∧
      dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x ≤ 1 := by
  have hfin : ∀ δ : ℝ, 0 < δ → hausdorffContentOuter n hn (ENNReal.ofReal δ) A < ∞ :=
    fun δ hδ => (hausdorffContentOuter_le_hausdorffMeasure n hn (ENNReal.ofReal_pos.mpr hδ) A).trans_lt hAfin
  filter_upwards [ae_hausdorff_dimensionalUpperDensity_le_one hn hA hAfin,
    ae_hausdorff_content_dimensionalUpperDensity_ge_two_neg hn hA hfin] with x hxupper hxlower hxA
  exact ⟨(hxlower hxA).trans (limsup_le_limsup (Eventually.of_forall fun r =>
    ENNReal.div_le_div_right (hausdorffContentOuter_le_hausdorffMeasure n hn (by simp) _) _)),
    hxupper hxA⟩

end Borel

end MeasureTheory

namespace DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

open MeasureTheory

theorem ae_dimensionalUpperDensity_hausdorff_le_one
    {X : Type*} [MetricSpace X] {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hAfin : hausdorffOuterMeasure n hn A < ∞) :
    ∀ᵐ x ∂hausdorffOuterMeasure (X := X) n hn,
      x ∈ A → dimensionalUpperDensity (hausdorffOuterMeasure n hn) n hn A x ≤ 1 := by
  rw [ae_iff]
  simpa only [not_imp, not_le] using
    hausdorffOuterMeasure_upperDensity_superlevel_eq_zero hn hA hAfin

theorem ae_two_rpow_neg_le_dimensionalUpperDensity_hausdorffContent
    {X : Type*} [MetricSpace X] {n : ℝ} (hn : 0 ≤ n) {A : Set X}
    (hA : (hausdorffOuterMeasure n hn).IsCaratheodory A)
    (hfin : ∀ δ : ℝ, 0 < δ → hausdorffContent n hn (ENNReal.ofReal δ) A < ∞) :
    ∀ᵐ x ∂hausdorffOuterMeasure (X := X) n hn,
      x ∈ A → (2 : ℝ≥0∞) ^ (-n) ≤
        dimensionalUpperDensity (hausdorffContentOuter n hn ∞) n hn A x := by
  rw [ae_iff]
  simpa only [not_imp, not_le] using
    hausdorffOuterMeasure_upperDensity_lt_two_neg_eq_zero hn hA hfin

end DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
