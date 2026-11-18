/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.RegularityCompletion

@[expose] public section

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
    [T2Space X] [SigmaCompactSpace X]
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
