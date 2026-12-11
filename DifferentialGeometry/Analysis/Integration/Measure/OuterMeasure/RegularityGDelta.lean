/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.Caratheodory

@[expose] public section

section Regularity

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.OuterMeasure

universe u

variable {X : Type u} [TopologicalSpace X]

theorem IsBorelRegular.toBorelMeasure_isLocallyFinite
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) (hopen : IsOpenSigmaFinite μ) :
    @IsLocallyFiniteMeasure X (borel X) _ hμ.toBorelMeasure := by
  rcases (isOpenSigmaFinite_iff μ).mp hopen with ⟨V, hV, hcover⟩
  constructor
  intro x
  have hx : x ∈ ⋃ n, V n := by rw [hcover]; exact mem_univ x
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
  refine ⟨V n, (hV n).1.mem_nhds hxn, ?_⟩
  simpa using (hV n).2

theorem IsBorelRegular.toBorelMeasure_sigmaFinite
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) (hopen : IsOpenSigmaFinite μ) :
    @SigmaFinite X (borel X) hμ.toBorelMeasure := by
  rcases (isOpenSigmaFinite_iff μ).mp hopen with ⟨V, hV, hcover⟩
  apply sigmaFinite_iff.mpr
  refine ⟨{
    set := V
    set_mem := fun _ ↦ mem_univ _
    finite := fun n ↦ ?_
    spanning := hcover }⟩
  simpa using (hV n).2

section Metrizable

variable [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]

theorem IsBorelRegular.measure_eq_iInf_isOpen
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) (A : Set X) :
    μ A = ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : IsLocallyFiniteMeasure hμ.toBorelMeasure :=
    hμ.toBorelMeasure_isLocallyFinite hopen
  let _ : Measure.WeaklyRegular hμ.toBorelMeasure := by
    infer_instance
  simpa only [hμ.toBorelMeasure_apply_all] using
    A.measure_eq_iInf_isOpen hμ.toBorelMeasure

theorem IsBorelRegular.borel_measure_eq_iSup_isClosed
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) {A : Set X}
    (hA : @MeasurableSet X (borel X) A) :
    μ A = ⨆ (C : Set X) (_ : C ⊆ A) (_ : IsClosed C), μ C := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : IsLocallyFiniteMeasure hμ.toBorelMeasure :=
    hμ.toBorelMeasure_isLocallyFinite hopen
  let _ : SigmaFinite hμ.toBorelMeasure :=
    hμ.toBorelMeasure_sigmaFinite hopen
  let _ : Measure.WeaklyRegular hμ.toBorelMeasure := by
    infer_instance
  have hinner : Measure.InnerRegularWRT hμ.toBorelMeasure
      IsClosed (@MeasurableSet X (borel X)) :=
    Measure.InnerRegularWRT.trans
      Measure.WeaklyRegular.innerRegular_measurable
      Measure.InnerRegularWRT.of_sigmaFinite
  simpa only [hμ.toBorelMeasure_apply_all] using hinner.measure_eq_iSup hA

theorem IsBorelRegular.borel_measure_eq_iSup_isCompact
    [SigmaCompactSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) {A : Set X}
    (hA : @MeasurableSet X (borel X) A) :
    μ A = ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), μ K := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : IsLocallyFiniteMeasure hμ.toBorelMeasure :=
    hμ.toBorelMeasure_isLocallyFinite hopen
  let _ : SigmaFinite hμ.toBorelMeasure :=
    hμ.toBorelMeasure_sigmaFinite hopen
  let _ : Measure.WeaklyRegular hμ.toBorelMeasure := by
    infer_instance
  have hclosed : Measure.InnerRegularWRT hμ.toBorelMeasure
      IsClosed (@MeasurableSet X (borel X)) :=
    Measure.InnerRegularWRT.trans
      Measure.WeaklyRegular.innerRegular_measurable
      Measure.InnerRegularWRT.of_sigmaFinite
  have hcompact : Measure.InnerRegularWRT hμ.toBorelMeasure
      IsCompact (@MeasurableSet X (borel X)) :=
    (Measure.InnerRegularWRT.isCompact_isClosed
      hμ.toBorelMeasure).trans hclosed
  simpa only [hμ.toBorelMeasure_apply_all] using hcompact.measure_eq_iSup hA

end Metrizable

end MeasureTheory.OuterMeasure

end Regularity

section RegularityCompletion

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.OuterMeasure

universe u

variable {X : Type u} [TopologicalSpace X]

theorem IsBorelRegular.exists_borel_subset_mod_null_of_lt_top
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    {A : Set X} (hA : μ.IsCaratheodory A) (hAfin : μ A < ∞) :
    ∃ B : Set X, B ⊆ A ∧ @MeasurableSet X (borel X) B ∧
      μ (A \ B) = 0 ∧ μ B = μ A := by
  obtain ⟨S, hAS, hS, hμS⟩ := hμ.exists_borel_superset A
  have hSdiffA : μ (S \ A) = 0 := by
    have hsplit := hA S
    have hinter : S ∩ A = A := inter_eq_right.mpr hAS
    rw [hinter, hμS] at hsplit
    apply (ENNReal.add_right_inj (ne_of_lt hAfin)).mp
    simpa using hsplit.symm
  obtain ⟨N, hSdiffAN, hN, hμN⟩ := hμ.exists_borel_superset (S \ A)
  have hNzero : μ N = 0 := hμN.trans hSdiffA
  refine ⟨S \ N, ?_, hS.diff hN, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hxS, hxN⟩
    by_contra hxA
    exact hxN (hSdiffAN ⟨hxS, hxA⟩)
  · apply MeasureTheory.measure_mono_null _ hNzero
    intro x hx
    by_contra hxN
    exact hx.2 ⟨hAS hx.1, hxN⟩
  · rw [MeasureTheory.measure_sdiff_null hNzero, hμS]

theorem IsBorelRegular.exists_borel_subset_mod_null
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) {A : Set X} (hA : μ.IsCaratheodory A) :
    ∃ B : Set X, B ⊆ A ∧ @MeasurableSet X (borel X) B ∧
      μ (A \ B) = 0 ∧ μ B = μ A := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  rcases (isOpenSigmaFinite_iff μ).mp hopen with ⟨V, hV, hcover⟩
  have hAV : ∀ n, μ.IsCaratheodory (A ∩ V n) := fun n =>
    μ.isCaratheodory_inter hA
      (hμ.borel_le_caratheodory _ (hV n).1.measurableSet)
  have hAVfinite : ∀ n, μ (A ∩ V n) < ∞ := fun n =>
    (μ.mono inter_subset_right).trans_lt (hV n).2
  choose B hBsub hBmeas hBnull hBmeasure using fun n =>
    hμ.exists_borel_subset_mod_null_of_lt_top (hAV n) (hAVfinite n)
  let D : Set X := ⋃ n, B n
  have hDsub : D ⊆ A := by
    intro x hx
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
    exact (hBsub n hxn).1
  have hDmeas : @MeasurableSet X (borel X) D := MeasurableSet.iUnion hBmeas
  have hADsub : A \ D ⊆ ⋃ n, (A ∩ V n) \ B n := by
    intro x hx
    have hxcover : x ∈ ⋃ n, V n := by simp [hcover]
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxcover
    refine mem_iUnion.mpr ⟨n, ⟨⟨hx.1, hxn⟩, ?_⟩⟩
    intro hxB
    exact hx.2 (mem_iUnion.mpr ⟨n, hxB⟩)
  have hUnionNull : μ (⋃ n, (A ∩ V n) \ B n) = 0 :=
    MeasureTheory.measure_iUnion_null hBnull
  have hDnull : μ (A \ D) = 0 :=
    MeasureTheory.measure_mono_null hADsub hUnionNull
  refine ⟨D, hDsub, hDmeas, hDnull, ?_⟩
  have hremove := MeasureTheory.measure_sdiff_null (μ := μ) (s := A) hDnull
  have hset : A \ (A \ D) = D := by
    ext x
    simp only [Set.mem_sdiff]
    tauto
  rwa [hset] at hremove

section Metrizable

variable [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]

theorem IsBorelRegular.measure_eq_iSup_isClosed
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) {A : Set X} (hA : μ.IsCaratheodory A) :
    μ A = ⨆ (C : Set X) (_ : C ⊆ A) (_ : IsClosed C), μ C := by
  obtain ⟨B, hBA, hB, _, hμB⟩ :=
    hμ.exists_borel_subset_mod_null hopen hA
  have hinnerB := hμ.borel_measure_eq_iSup_isClosed hopen hB
  apply le_antisymm
  · rw [← hμB, hinnerB]
    refine iSup_le fun C => iSup_le fun hCB => iSup_le fun hCclosed => ?_
    exact le_iSup_of_le C <|
      le_iSup_of_le (hCB.trans hBA) <| le_iSup_of_le hCclosed le_rfl
  · refine iSup_le fun C => iSup_le fun hCA => iSup_le fun _ => ?_
    exact μ.mono hCA

theorem IsBorelRegular.measure_eq_iSup_isCompact
    [SigmaCompactSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) {A : Set X} (hA : μ.IsCaratheodory A) :
    μ A = ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), μ K := by
  obtain ⟨B, hBA, hB, _, hμB⟩ :=
    hμ.exists_borel_subset_mod_null hopen hA
  have hinnerB := hμ.borel_measure_eq_iSup_isCompact hopen hB
  apply le_antisymm
  · rw [← hμB, hinnerB]
    refine iSup_le fun K => iSup_le fun hKB => iSup_le fun hKcompact => ?_
    exact le_iSup_of_le K <|
      le_iSup_of_le (hKB.trans hBA) <| le_iSup_of_le hKcompact le_rfl
  · refine iSup_le fun K => iSup_le fun hKA => iSup_le fun _ => ?_
    exact μ.mono hKA

theorem IsBorelRegular.exists_isClosed_sdiff_lt
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) {A : Set X}
    (hA : μ.IsCaratheodory A) (hAfin : μ A ≠ ∞)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set X, C ⊆ A ∧ IsClosed C ∧ μ (A \ C) < ε := by
  obtain ⟨B, hBA, hB, hAnull, hμB⟩ :=
    hμ.exists_borel_subset_mod_null hopen hA
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let ν : Measure X := hμ.toBorelMeasure
  let _ : IsLocallyFiniteMeasure ν :=
    hμ.toBorelMeasure_isLocallyFinite hopen
  let _ : Measure.WeaklyRegular ν := by infer_instance
  obtain ⟨C, hCB, hCclosed, hBC⟩ :=
    hB.exists_isClosed_sdiff_lt (μ := ν) (by simpa [ν, hμB] using hAfin) hε
  refine ⟨C, hCB.trans hBA, hCclosed, ?_⟩
  have hsubset : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB, hx.2⟩
    · exact Or.inl ⟨hx.1, hxB⟩
  calc
    μ (A \ C) ≤ μ ((A \ B) ∪ (B \ C)) := μ.mono hsubset
    _ ≤ μ (A \ B) + μ (B \ C) := MeasureTheory.measure_union_le _ _
    _ = μ (B \ C) := by rw [hAnull, zero_add]
    _ = ν (B \ C) := by simp [ν]
    _ < ε := hBC

end Metrizable

end MeasureTheory.OuterMeasure

end RegularityCompletion

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.OuterMeasure

universe u

variable {X : Type u} [TopologicalSpace X]

def ClosedSetsAreGDelta (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ ⦃C : Set X⦄, IsClosed C → IsGδ C

theorem closedSetsAreGDelta_iff :
    ClosedSetsAreGDelta X ↔ ∀ ⦃C : Set X⦄, IsClosed C → IsGδ C :=
  Iff.rfl

theorem innerRegularWRT_isClosed_isOpen_of_closedSetsAreGDelta
    [MeasurableSpace X] (ν : Measure X) (hX : ClosedSetsAreGDelta X) :
    Measure.InnerRegularWRT ν IsClosed IsOpen := by
  intro U hU r hr
  obtain ⟨V, hVopen, hUV⟩ := (hX hU.isClosed_compl).eq_iInter_nat
  let F : ℕ → Set X := fun n => ⋃ i ∈ Finset.range n, (V i)ᶜ
  have hFclosed : ∀ n, IsClosed (F n) := by
    intro n
    exact isClosed_biUnion_finset fun i _ => (hVopen i).isClosed_compl
  have hFmono : Monotone F := by
    intro m n hmn x hx
    simp only [F, mem_iUnion, Finset.mem_range, mem_compl_iff] at hx ⊢
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨i, hi.trans_le hmn, hxi⟩
  have hFUnion : ⋃ n, F n = U := by
    rw [← compl_compl U, hUV, compl_iInter]
    ext x
    simp only [F, mem_iUnion, Finset.mem_range, mem_compl_iff]
    constructor
    · rintro ⟨n, i, hi, hxi⟩
      exact ⟨i, hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩
  rw [← hFUnion, hFmono.measure_iUnion] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  exact ⟨F n, (subset_iUnion F n).trans_eq hFUnion, hFclosed n, hn⟩

private theorem weaklyRegular_of_closedSetsAreGDelta_of_open_cover
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) (hX : ClosedSetsAreGDelta X)
    (V : ℕ → Set X) (hVopen : ∀ n, IsOpen (V n))
    (hVfinite : ∀ n, ν (V n) < ∞) (hcover : Set.univ ⊆ ⋃ n, V n) :
    Measure.WeaklyRegular ν := by
  have hrestrict : ∀ n, Measure.OuterRegular (ν.restrict (V n)) := by
    intro n
    let _ : Fact (ν (V n) < ∞) := ⟨hVfinite n⟩
    let _ : IsFiniteMeasure (ν.restrict (V n)) := by infer_instance
    exact
      ((innerRegularWRT_isClosed_isOpen_of_closedSetsAreGDelta
        (ν.restrict (V n)) hX).weaklyRegular_of_finite _).toOuterRegular
  let _ : Measure.OuterRegular ν :=
    Measure.OuterRegular.of_restrict hrestrict hVopen hcover
  exact ⟨innerRegularWRT_isClosed_isOpen_of_closedSetsAreGDelta ν hX⟩

theorem IsBorelRegular.toBorelMeasure_weaklyRegular_of_closedSetsAreGDelta
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) (hX : ClosedSetsAreGDelta X) :
    @Measure.WeaklyRegular X (borel X) _ hμ.toBorelMeasure := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨V, hV, hcover⟩ := (isOpenSigmaFinite_iff μ).mp hopen
  apply weaklyRegular_of_closedSetsAreGDelta_of_open_cover
    hμ.toBorelMeasure hX V (fun n => (hV n).1)
  · intro n
    simpa only [hμ.toBorelMeasure_apply_all] using (hV n).2
  · rw [hcover]

theorem IsBorelRegular.measure_eq_iInf_isOpen_of_closedSetsAreGDelta
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) (hX : ClosedSetsAreGDelta X) (A : Set X) :
    μ A = ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : Measure.WeaklyRegular hμ.toBorelMeasure :=
    hμ.toBorelMeasure_weaklyRegular_of_closedSetsAreGDelta hopen hX
  simpa only [hμ.toBorelMeasure_apply_all] using
    A.measure_eq_iInf_isOpen hμ.toBorelMeasure

theorem IsBorelRegular.measure_eq_iSup_isClosed_of_closedSetsAreGDelta
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) (hX : ClosedSetsAreGDelta X)
    {A : Set X} (hA : μ.IsCaratheodory A) :
    μ A = ⨆ (C : Set X) (_ : C ⊆ A) (_ : IsClosed C), μ C := by
  obtain ⟨B, hBA, hB, _, hμB⟩ :=
    hμ.exists_borel_subset_mod_null hopen hA
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : Measure.WeaklyRegular hμ.toBorelMeasure :=
    hμ.toBorelMeasure_weaklyRegular_of_closedSetsAreGDelta hopen hX
  let _ : SigmaFinite hμ.toBorelMeasure :=
    hμ.toBorelMeasure_sigmaFinite hopen
  have hinner : Measure.InnerRegularWRT hμ.toBorelMeasure
      IsClosed (@MeasurableSet X (borel X)) :=
    Measure.WeaklyRegular.innerRegular_measurable.trans
      Measure.InnerRegularWRT.of_sigmaFinite
  have hinnerB :
      μ B = ⨆ (C : Set X) (_ : C ⊆ B) (_ : IsClosed C), μ C := by
    simpa only [hμ.toBorelMeasure_apply_all] using hinner.measure_eq_iSup hB
  apply le_antisymm
  · rw [← hμB, hinnerB]
    refine iSup_le fun C => iSup_le fun hCB => iSup_le fun hCclosed => ?_
    exact le_iSup_of_le C <|
      le_iSup_of_le (hCB.trans hBA) <| le_iSup_of_le hCclosed le_rfl
  · refine iSup_le fun C => iSup_le fun hCA => iSup_le fun _ => ?_
    exact μ.mono hCA

theorem IsBorelRegular.measure_eq_isOpen_and_isClosed_of_closedSetsAreGDelta
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) (hX : ClosedSetsAreGDelta X) :
    (∀ A : Set X,
      μ A = ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U) ∧
    (∀ A : Set X, μ.IsCaratheodory A →
      μ A = ⨆ (C : Set X) (_ : C ⊆ A) (_ : IsClosed C), μ C) :=
  ⟨fun A => hμ.measure_eq_iInf_isOpen_of_closedSetsAreGDelta hopen hX A,
    fun _ hA => hμ.measure_eq_iSup_isClosed_of_closedSetsAreGDelta hopen hX hA⟩

theorem IsBorelRegular.measure_eq_iSup_isCompact_of_closedSetsAreGDelta
    [SigmaCompactSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hopen : IsOpenSigmaFinite μ) (hX : ClosedSetsAreGDelta X)
    {A : Set X} (hA : μ.IsCaratheodory A) (hAfin : μ A < ∞) :
    μ A = ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), μ K := by
  obtain ⟨B, hBA, hB, _, hμB⟩ :=
    hμ.exists_borel_subset_mod_null hopen hA
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : Measure.WeaklyRegular hμ.toBorelMeasure :=
    hμ.toBorelMeasure_weaklyRegular_of_closedSetsAreGDelta hopen hX
  let _ : SigmaFinite hμ.toBorelMeasure :=
    hμ.toBorelMeasure_sigmaFinite hopen
  have hclosed : Measure.InnerRegularWRT hμ.toBorelMeasure
      IsClosed (@MeasurableSet X (borel X)) :=
    Measure.WeaklyRegular.innerRegular_measurable.trans
      Measure.InnerRegularWRT.of_sigmaFinite
  have hcompact : Measure.InnerRegularWRT hμ.toBorelMeasure
      IsCompact (@MeasurableSet X (borel X)) :=
    (Measure.InnerRegularWRT.isCompact_isClosed
      hμ.toBorelMeasure).trans hclosed
  have hinnerB :
      μ B = ⨆ (K : Set X) (_ : K ⊆ B) (_ : IsCompact K), μ K := by
    simpa only [hμ.toBorelMeasure_apply_all] using hcompact.measure_eq_iSup hB
  have _hBfinite : μ B < ∞ := hμB.trans_lt hAfin
  apply le_antisymm
  · rw [← hμB, hinnerB]
    refine iSup_le fun K => iSup_le fun hKB => iSup_le fun hKcompact => ?_
    exact le_iSup_of_le K <|
      le_iSup_of_le (hKB.trans hBA) <| le_iSup_of_le hKcompact le_rfl
  · refine iSup_le fun K => iSup_le fun hKA => iSup_le fun _ => ?_
    exact μ.mono hKA

end MeasureTheory.OuterMeasure
