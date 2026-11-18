/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Measure.Content
public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.RegularityGDelta

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

universe u

variable {X : Type u} [TopologicalSpace X]

structure IsRadonOuterMeasure (μ : OuterMeasure X) : Prop where
  borel_regular : OuterMeasure.IsBorelRegular μ
  finite_compacts : ∀ ⦃K : Set X⦄, IsCompact K → μ K < ∞
  outer_regular : ∀ A : Set X,
    μ A = ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U
  inner_regular : ∀ ⦃U : Set X⦄, IsOpen U →
    μ U = ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsCompact K), μ K

theorem IsRadonOuterMeasure.toBorelMeasure_regular
    {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ) :
    @Measure.Regular X (borel X) _ hμ.borel_regular.toBorelMeasure := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let ν := hμ.borel_regular.toBorelMeasure
  have hν : ∀ A : Set X, ν A = μ A := hμ.borel_regular.toBorelMeasure_apply_all
  let _ : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hν]
    exact hμ.finite_compacts hK⟩
  let _ : ν.OuterRegular := ⟨fun A _ r hr => by
    rw [hν, hμ.outer_regular] at hr
    simp only [iInf_lt_iff] at hr
    obtain ⟨U, hAU, hU, hr⟩ := hr
    exact ⟨U, hAU, hU, by rwa [hν]⟩⟩
  refine ⟨fun U hU r hr => ?_⟩
  rw [hν, hμ.inner_regular hU] at hr
  simp only [lt_iSup_iff] at hr
  obtain ⟨K, hKU, hK, hr⟩ := hr
  exact ⟨K, hKU, hK, by rwa [hν]⟩

theorem isRadonOuterMeasure_toOuterMeasure [MeasurableSpace X] [BorelSpace X]
    [T2Space X] (ν : Measure X) [ν.Regular] :
    IsRadonOuterMeasure ν.toOuterMeasure where
  borel_regular := OuterMeasure.measure_toOuterMeasure_isBorelRegular ν
  finite_compacts := fun _ hK => hK.measure_lt_top
  outer_regular := fun A => A.measure_eq_iInf_isOpen ν
  inner_regular := fun _ hU => hU.measure_eq_iSup_isCompact ν

theorem IsRadonOuterMeasure.regular_of_toOuterMeasure [MeasurableSpace X]
    {ν : Measure X} (hν : IsRadonOuterMeasure ν.toOuterMeasure) : ν.Regular := by
  let _ : IsFiniteMeasureOnCompacts ν := ⟨hν.finite_compacts⟩
  let _ : ν.OuterRegular := ⟨fun A _ r hr => by
    change ν.toOuterMeasure A < r at hr
    rw [hν.outer_regular] at hr
    simp only [iInf_lt_iff] at hr
    obtain ⟨U, hAU, hU, hr⟩ := hr
    exact ⟨U, hAU, hU, hr⟩⟩
  refine ⟨fun U hU r hr => ?_⟩
  change r < ν.toOuterMeasure U at hr
  rw [hν.inner_regular hU] at hr
  simp only [lt_iSup_iff] at hr
  obtain ⟨K, hKU, hK, hr⟩ := hr
  exact ⟨K, hKU, hK, hr⟩

theorem IsRadonOuterMeasure.measure_eq_iSup_isCompact [T2Space X]
    {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ)
    {A : Set X} (hA : μ.IsCaratheodory A) (hAfin : μ A < ∞) :
    μ A = ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), μ K := by
  obtain ⟨B, hBA, hB, _, hμB⟩ :=
    hμ.borel_regular.exists_borel_subset_mod_null_of_lt_top hA hAfin
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : Measure.Regular hμ.borel_regular.toBorelMeasure := hμ.toBorelMeasure_regular
  have hBfinite : hμ.borel_regular.toBorelMeasure B ≠ ∞ := by
    rw [hμ.borel_regular.toBorelMeasure_apply_all, hμB]
    exact hAfin.ne
  have hinner : μ B = ⨆ (K : Set X) (_ : K ⊆ B) (_ : IsCompact K), μ K := by
    simpa only [hμ.borel_regular.toBorelMeasure_apply_all] using
      hB.measure_eq_iSup_isCompact_of_ne_top hBfinite
  apply le_antisymm
  · rw [← hμB, hinner]
    refine iSup_le fun K => iSup_le fun hKB => iSup_le fun hK => ?_
    exact le_iSup_of_le K <| le_iSup_of_le (hKB.trans hBA) <|
      le_iSup_of_le hK le_rfl
  · exact iSup_le fun K => iSup_le fun hKA => iSup_le fun _ => μ.mono hKA

private noncomputable def compactContent (μ : OuterMeasure X)
    (hfin : ∀ ⦃K : Set X⦄, IsCompact K → μ K < ∞)
    (hadd : ∀ ⦃K L : Set X⦄, IsCompact K → IsCompact L → Disjoint K L →
      μ (K ∪ L) = μ K + μ L) : Content X where
  toFun := fun K => (μ K).toNNReal
  mono' := fun K L hKL => ENNReal.toNNReal_mono (hfin L.isCompact).ne (μ.mono hKL)
  sup_disjoint' := fun K L hd _ _ => by
    change (μ ((K : Set X) ∪ L)).toNNReal = _
    rw [hadd K.isCompact L.isCompact hd,
      ENNReal.toNNReal_add (hfin K.isCompact).ne (hfin L.isCompact).ne]
  sup_le' := fun K L => by
    rw [← ENNReal.toNNReal_add (hfin K.isCompact).ne (hfin L.isCompact).ne]
    exact ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hfin K.isCompact).ne, (hfin L.isCompact).ne⟩)
      (measure_union_le (K : Set X) L)

private theorem compactContent_apply (μ : OuterMeasure X)
    (hfin : ∀ ⦃K : Set X⦄, IsCompact K → μ K < ∞)
    (hadd : ∀ ⦃K L : Set X⦄, IsCompact K → IsCompact L → Disjoint K L →
      μ (K ∪ L) = μ K + μ L) (K : Compacts X) :
    compactContent μ hfin hadd K = μ K :=
  ENNReal.coe_toNNReal (hfin K.isCompact).ne

theorem isRadonOuterMeasure_of_content [T2Space X] (μ : OuterMeasure X)
    (houter : ∀ A : Set X,
      μ A = ⨅ (U : Set X) (_ : A ⊆ U) (_ : IsOpen U), μ U)
    (hinner : ∀ ⦃U : Set X⦄, IsOpen U →
      μ U = ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsCompact K), μ K)
    (haddfin : ∀ ⦃K L : Set X⦄, IsCompact K → IsCompact L → Disjoint K L →
      μ (K ∪ L) = μ K + μ L ∧ μ K + μ L < ∞) :
    IsRadonOuterMeasure μ := by
  have hfin : ∀ ⦃K : Set X⦄, IsCompact K → μ K < ∞ := by
    intro K hK
    simpa using (haddfin hK isCompact_empty (disjoint_empty K)).2
  let c := compactContent μ hfin (fun {_ _} hK hL hd => (haddfin hK hL hd).1)
  have hc : ∀ U : Opens X, c.innerContent U = μ U := by
    intro U
    rw [hinner U.isOpen, Content.innerContent]
    apply le_antisymm
    · refine iSup_le fun K => iSup_le fun hKU => ?_
      rw [compactContent_apply]
      exact le_iSup_of_le (K : Set X) <| le_iSup_of_le hKU <|
        le_iSup_of_le K.isCompact le_rfl
    · refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
      exact le_iSup_of_le (⟨K, hK⟩ : Compacts X) <| le_iSup_of_le hKU <| by
        rw [compactContent_apply]
        exact le_rfl
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hmeasure : c.measure.toOuterMeasure = μ := by
    ext A
    change c.measure A = μ A
    rw [A.measure_eq_iInf_isOpen c.measure, houter A]
    apply iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hU => ?_
    rw [c.measure_apply hU.measurableSet, c.outerMeasure_of_isOpen U hU, hc]
    rfl
  refine ⟨?_, hfin, houter, hinner⟩
  rw [← hmeasure]
  exact OuterMeasure.measure_toOuterMeasure_isBorelRegular c.measure

def OpenSetsAreSigmaCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → IsSigmaCompact U

theorem openSetsAreSigmaCompact_iff :
    OpenSetsAreSigmaCompact X ↔ ∀ ⦃U : Set X⦄, IsOpen U → IsSigmaCompact U :=
  Iff.rfl

theorem OpenSetsAreSigmaCompact.closedSetsAreGDelta [T2Space X]
    (hX : OpenSetsAreSigmaCompact X) : OuterMeasure.ClosedSetsAreGDelta X := by
  apply OuterMeasure.closedSetsAreGDelta_iff.mpr
  intro C hC
  obtain ⟨K, hK, hcover⟩ := hX hC.isOpen_compl
  have heq : C = ⋂ n, (K n)ᶜ := by
    rw [← compl_iUnion, hcover, compl_compl]
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun n => (hK n).isClosed.isOpen_compl

theorem isOpenSigmaFinite_of_finite_compacts [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] {μ : OuterMeasure X}
    (hfin : ∀ ⦃K : Set X⦄, IsCompact K → μ K < ∞) : OuterMeasure.IsOpenSigmaFinite μ := by
  obtain ⟨K, hK, hcover⟩ := isSigmaCompact_univ (X := X)
  choose V hV hKV hVc using fun n =>
    exists_isOpen_superset_and_isCompact_closure (hK n)
  apply (OuterMeasure.isOpenSigmaFinite_iff μ).2
  refine ⟨V, fun n => ⟨hV n, (μ.mono subset_closure).trans_lt (hfin (hVc n))⟩, ?_⟩
  apply subset_antisymm (subset_univ _)
  rw [← hcover]
  exact iUnion_mono hKV

theorem isRadonOuterMeasure_of_openSigmaCompact [T2Space X] [LocallyCompactSpace X]
    (hX : OpenSetsAreSigmaCompact X) {μ : OuterMeasure X}
    (hμ : OuterMeasure.IsBorelRegular μ)
    (hfin : ∀ ⦃K : Set X⦄, IsCompact K → μ K < ∞) :
    IsRadonOuterMeasure μ := by
  let _ : SigmaCompactSpace X := ⟨hX isOpen_univ⟩
  have hopen := isOpenSigmaFinite_of_finite_compacts hfin
  have hG := hX.closedSetsAreGDelta
  refine ⟨hμ, hfin, hμ.measure_eq_iInf_isOpen_of_closedSetsAreGDelta hopen hG, ?_⟩
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hinner : Measure.InnerRegularWRT hμ.toBorelMeasure IsCompact IsOpen :=
    (Measure.InnerRegularWRT.isCompact_isClosed hμ.toBorelMeasure).trans
      (OuterMeasure.innerRegularWRT_isClosed_isOpen_of_closedSetsAreGDelta
        hμ.toBorelMeasure hG)
  intro U hU
  simpa only [hμ.toBorelMeasure_apply_all] using hinner.measure_eq_iSup hU

noncomputable abbrev IsRadonOuterMeasure.toCaratheodoryMeasure
    {μ : OuterMeasure X} (_hμ : IsRadonOuterMeasure μ) :
    @Measure X μ.caratheodory :=
  @OuterMeasure.toMeasure X μ.caratheodory μ le_rfl

theorem IsRadonOuterMeasure.toCaratheodoryMeasure_apply_all
    {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ) (A : Set X) :
    hμ.toCaratheodoryMeasure A = μ A := by
  let _ : MeasurableSpace X := μ.caratheodory
  obtain ⟨B, hAB, hB, hμB⟩ := hμ.borel_regular.exists_borel_superset A
  apply le_antisymm
  · calc
      hμ.toCaratheodoryMeasure A ≤ hμ.toCaratheodoryMeasure B := measure_mono hAB
      _ = μ B := toMeasure_apply μ le_rfl (hμ.borel_regular.borel_le_caratheodory B hB)
      _ = μ A := hμB
  · exact le_toMeasure_apply μ le_rfl A

theorem IsRadonOuterMeasure.toCaratheodoryMeasure_regular
    {μ : OuterMeasure X} (hμ : IsRadonOuterMeasure μ) :
    @Measure.Regular X μ.caratheodory _ hμ.toCaratheodoryMeasure := by
  let _ : MeasurableSpace X := μ.caratheodory
  let ν := hμ.toCaratheodoryMeasure
  have hν : ∀ A : Set X, ν A = μ A := hμ.toCaratheodoryMeasure_apply_all
  let _ : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hν]
    exact hμ.finite_compacts hK⟩
  let _ : ν.OuterRegular := ⟨fun A _ r hr => by
    rw [hν, hμ.outer_regular] at hr
    simp only [iInf_lt_iff] at hr
    obtain ⟨U, hAU, hU, hr⟩ := hr
    exact ⟨U, hAU, hU, by rwa [hν]⟩⟩
  refine ⟨fun U hU r hr => ?_⟩
  rw [hν, hμ.inner_regular hU] at hr
  simp only [lt_iSup_iff] at hr
  obtain ⟨K, hKU, hK, hr⟩ := hr
  exact ⟨K, hKU, hK, by rwa [hν]⟩

end MeasureTheory
