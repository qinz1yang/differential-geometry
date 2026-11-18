/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory.OuterMeasure

universe u

variable {X : Type u}

theorem isCaratheodory_restrict {μ : OuterMeasure X} {A Y : Set X}
    (hA : μ.IsCaratheodory A) : (OuterMeasure.restrict Y μ).IsCaratheodory A := by
  apply (OuterMeasure.isCaratheodory_iff_le' (OuterMeasure.restrict Y μ)).mpr
  intro S
  simp only [OuterMeasure.restrict_apply]
  have h := (OuterMeasure.isCaratheodory_iff_le' μ).mp hA (S ∩ Y)
  simpa only [sdiff_eq, inter_assoc, inter_left_comm, inter_comm] using h

theorem isCaratheodory_iff_split_le_finite (μ : OuterMeasure X) (A : Set X) :
    μ.IsCaratheodory A ↔
      ∀ S, μ S < ∞ → μ (S \ A) + μ (S ∩ A) ≤ μ S := by
  constructor
  · intro h S _
    rw [add_comm, ← (OuterMeasure.isCaratheodory_iff μ).mp h S]
  · intro h
    apply (OuterMeasure.isCaratheodory_iff_le' μ).mpr
    intro S
    by_cases htop : μ S = ∞
    · simp [htop]
    · simpa [add_comm] using h S (lt_top_iff_ne_top.mpr htop)

theorem isCaratheodory_of_eq_zero (μ : OuterMeasure X) {A : Set X} (hA : μ A = 0) :
    μ.IsCaratheodory A := by
  apply (OuterMeasure.isCaratheodory_iff_le' μ).mpr
  intro S
  have hzero : μ (S ∩ A) = 0 := by
    apply le_antisymm
    · exact (μ.mono inter_subset_right).trans_eq hA
    · exact bot_le
  rw [hzero, zero_add]
  exact μ.mono sdiff_subset

theorem inter_iUnion_eq_tsum_of_pairwise_disjoint
    (μ : OuterMeasure X) (A : ℕ → Set X)
    (hA : ∀ n, μ.IsCaratheodory (A n))
    (hdisjoint : Pairwise (Disjoint on A)) (S : Set X) :
    μ (S ∩ ⋃ n, A n) = ∑' n, μ (S ∩ A n) := by
  have hA' : ∀ n, (OuterMeasure.restrict S μ).IsCaratheodory (A n) :=
    fun n ↦ isCaratheodory_restrict (hA n)
  simpa only [OuterMeasure.restrict_apply, inter_comm] using
    (OuterMeasure.f_iUnion (OuterMeasure.restrict S μ) hA' hdisjoint)

theorem tendsto_iUnion_atTop (μ : OuterMeasure X) (A : ℕ → Set X)
    (hA : ∀ n, μ.IsCaratheodory (A n)) (hmono : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) := by
  let _ : MeasurableSpace X := μ.caratheodory
  let ν : Measure X := μ.toMeasure le_rfl
  have hA' : ∀ n, MeasurableSet (A n) := hA
  have hν := MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hmono
  have hUnion : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hA'
  have hνA : ∀ n, ν (A n) = μ (A n) := fun n ↦
    MeasureTheory.toMeasure_apply μ le_rfl (hA' n)
  have hνUnion : ν (⋃ n, A n) = μ (⋃ n, A n) :=
    MeasureTheory.toMeasure_apply μ le_rfl hUnion
  have hfun : ν ∘ A = fun n ↦ μ (A n) := funext hνA
  rw [hfun, hνUnion] at hν
  exact hν

theorem tendsto_iInter_atTop (μ : OuterMeasure X) (A : ℕ → Set X)
    (hA : ∀ n, μ.IsCaratheodory (A n)) (hanti : Antitone A)
    (hfinite : ∃ n, μ (A n) < ∞) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) := by
  let _ : MeasurableSpace X := μ.caratheodory
  let ν : Measure X := μ.toMeasure le_rfl
  have hA' : ∀ n, MeasurableSet (A n) := hA
  have hfiniteν : ∃ n, ν (A n) ≠ ∞ := by
    obtain ⟨n, hn⟩ := hfinite
    refine ⟨n, ?_⟩
    rw [MeasureTheory.toMeasure_apply μ le_rfl (hA' n)]
    exact ne_of_lt hn
  have hν := MeasureTheory.tendsto_measure_iInter_atTop
    (μ := ν) (fun n ↦ (hA' n).nullMeasurableSet) hanti hfiniteν
  have hInter : MeasurableSet (⋂ n, A n) := MeasurableSet.iInter hA'
  have hνA : ∀ n, ν (A n) = μ (A n) := fun n ↦
    MeasureTheory.toMeasure_apply μ le_rfl (hA' n)
  have hνInter : ν (⋂ n, A n) = μ (⋂ n, A n) :=
    MeasureTheory.toMeasure_apply μ le_rfl hInter
  have hfun : ν ∘ A = fun n ↦ μ (A n) := funext hνA
  rw [hfun, hνInter] at hν
  exact hν

def IsRegular (μ : OuterMeasure X) : Prop :=
  ∀ A : Set X, ∃ B : Set X, A ⊆ B ∧ μ.IsCaratheodory B ∧ μ B = μ A

theorem IsRegular.tendsto_iUnion_atTop {μ : OuterMeasure X} (hμ : IsRegular μ)
    (A : ℕ → Set X) (hmono : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) := by
  let _ : MeasurableSpace X := μ.caratheodory
  let ν : Measure X := μ.toMeasure le_rfl
  have hνeq : ∀ S : Set X, ν S = μ S := by
    intro S
    obtain ⟨B, hSB, hB, hμB⟩ := hμ S
    apply le_antisymm
    · calc
        ν S ≤ ν B := MeasureTheory.measure_mono hSB
        _ = μ B := MeasureTheory.toMeasure_apply μ le_rfl hB
        _ = μ S := hμB
    · exact MeasureTheory.le_toMeasure_apply μ le_rfl S
  have hν := MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hmono
  have hfun : ν ∘ A = fun n ↦ μ (A n) := funext fun n ↦ hνeq (A n)
  rw [hfun, hνeq (⋃ n, A n)] at hν
  exact hν

def IsBorelRegular [TopologicalSpace X] (μ : OuterMeasure X) : Prop :=
  borel X ≤ μ.caratheodory ∧
    ∀ A : Set X, ∃ B : Set X,
      A ⊆ B ∧ @MeasurableSet X (borel X) B ∧ μ B = μ A

theorem IsBorelRegular.borel_le_caratheodory [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) : borel X ≤ μ.caratheodory :=
  hμ.1

theorem IsBorelRegular.exists_borel_superset [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) (A : Set X) :
    ∃ B : Set X, A ⊆ B ∧ @MeasurableSet X (borel X) B ∧ μ B = μ A :=
  hμ.2 A

theorem IsBorelRegular.isRegular [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) : IsRegular μ := by
  intro A
  obtain ⟨B, hAB, hB, hμB⟩ := hμ.2 A
  exact ⟨B, hAB, hμ.1 B hB, hμB⟩

noncomputable def IsBorelRegular.toBorelMeasure [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) : @Measure X (borel X) :=
  @OuterMeasure.toMeasure X (borel X) μ hμ.1

@[simp] theorem IsBorelRegular.toBorelMeasure_apply [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) {B : Set X}
    (hB : @MeasurableSet X (borel X) B) :
    hμ.toBorelMeasure B = μ B :=
  @MeasureTheory.toMeasure_apply X (borel X) μ hμ.1 B hB

@[simp] theorem IsBorelRegular.toBorelMeasure_apply_all [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) (A : Set X) :
    hμ.toBorelMeasure A = μ A := by
  obtain ⟨B, hAB, hB, hBA⟩ := hμ.2 A
  apply le_antisymm
  · calc
      hμ.toBorelMeasure A ≤ hμ.toBorelMeasure B := MeasureTheory.measure_mono hAB
      _ = μ B := hμ.toBorelMeasure_apply hB
      _ = μ A := hBA
  · exact @MeasureTheory.le_toMeasure_apply X (borel X) μ hμ.1 A

@[simp] theorem IsBorelRegular.toOuterMeasure_toBorelMeasure [TopologicalSpace X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) :
    @Measure.toOuterMeasure X (borel X) hμ.toBorelMeasure = μ := by
  ext A
  exact hμ.toBorelMeasure_apply_all A

theorem measure_toOuterMeasure_isBorelRegular
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) :
    IsBorelRegular ν.toOuterMeasure := by
  constructor
  · rw [← BorelSpace.measurable_eq]
    exact MeasureTheory.le_toOuterMeasure_caratheodory ν
  · intro A
    obtain ⟨B, hAB, hB, hνB⟩ := MeasureTheory.exists_measurable_superset ν A
    refine ⟨B, hAB, ?_, hνB⟩
    rw [← BorelSpace.measurable_eq (α := X)]
    exact hB

theorem IsBorelRegular.restrict [TopologicalSpace X] {μ : OuterMeasure X}
    (hμ : IsBorelRegular μ) {Y : Set X} (hY : μ.IsCaratheodory Y)
    (hYfinite : μ Y < ∞) :
    IsBorelRegular (OuterMeasure.restrict Y μ) := by
  constructor
  · intro B hB
    exact isCaratheodory_restrict (hμ.1 B hB)
  · intro A
    obtain ⟨B₁, hYB₁, hB₁, hμB₁⟩ := hμ.2 Y
    have hB₁Yzero : μ (B₁ \ Y) = 0 := by
      have hsplit := hY B₁
      have hinter : B₁ ∩ Y = Y := inter_eq_right.mpr hYB₁
      rw [hinter, hμB₁] at hsplit
      apply (ENNReal.add_right_inj (ne_of_lt hYfinite)).mp
      simpa using hsplit.symm
    obtain ⟨B₂, hB₁YB₂, hB₂, hμB₂⟩ := hμ.2 (B₁ \ Y)
    have hB₂zero : μ B₂ = 0 := hμB₂.trans hB₁Yzero
    obtain ⟨B₃, hAYB₃, hB₃, hμB₃⟩ := hμ.2 (A ∩ Y)
    let B : Set X := B₁ᶜ ∪ B₂ ∪ B₃
    have hAB : A ⊆ B := by
      intro x hxA
      by_cases hxY : x ∈ Y
      · exact Or.inr (hAYB₃ ⟨hxA, hxY⟩)
      · by_cases hxB₁ : x ∈ B₁
        · exact Or.inl (Or.inr (hB₁YB₂ ⟨hxB₁, hxY⟩))
        · exact Or.inl (Or.inl hxB₁)
    have hB : @MeasurableSet X (borel X) B :=
      (hB₁.compl.union hB₂).union hB₃
    refine ⟨B, hAB, hB, ?_⟩
    simp only [OuterMeasure.restrict_apply]
    apply le_antisymm
    · calc
        μ (B ∩ Y) ≤ μ (B₂ ∪ B₃) := by
          apply μ.mono
          intro x hx
          rcases hx.1 with hx₁₂ | hxB₃
          · rcases hx₁₂ with hxB₁c | hxB₂
            · exact False.elim (hxB₁c (hYB₁ hx.2))
            · exact Or.inl hxB₂
          · exact Or.inr hxB₃
        _ ≤ μ B₂ + μ B₃ := MeasureTheory.measure_union_le B₂ B₃
        _ = μ (A ∩ Y) := by rw [hB₂zero, zero_add, hμB₃]
    · exact μ.mono fun x hx ↦ ⟨Or.inr (hAYB₃ hx), hx.2⟩

def IsOpenSigmaFinite [TopologicalSpace X] (μ : OuterMeasure X) : Prop :=
  ∃ V : ℕ → Set X,
    (∀ n, IsOpen (V n) ∧ μ (V n) < ∞) ∧ ⋃ n, V n = (Set.univ : Set X)

theorem isOpenSigmaFinite_iff [TopologicalSpace X] (μ : OuterMeasure X) :
    IsOpenSigmaFinite μ ↔
      ∃ V : ℕ → Set X,
        (∀ n, IsOpen (V n) ∧ μ (V n) < ∞) ∧ ⋃ n, V n = (Set.univ : Set X) :=
  Iff.rfl

def IsOpenSigmaFiniteBorelRegular [TopologicalSpace X] (μ : OuterMeasure X) : Prop :=
  IsBorelRegular μ ∧ IsOpenSigmaFinite μ

def IsLocallyFinite [TopologicalSpace X] (μ : OuterMeasure X) : Prop :=
  ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ μ U < ∞

theorem IsBorelRegular.isOpenSigmaFinite_of_secondCountable
    [TopologicalSpace X] [SecondCountableTopology X]
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) (hloc : IsLocallyFinite μ) :
    IsOpenSigmaFinite μ := by
  let ν : @Measure X (borel X) := hμ.toBorelMeasure
  let _ : IsLocallyFiniteMeasure ν := by
    constructor
    intro x
    obtain ⟨U, hxU, hU, hμU⟩ := hloc x
    refine ⟨U, hU.mem_nhds hxU, ?_⟩
    simpa [ν] using hμU
  let S := Measure.finiteSpanningSetsInOpen' ν
  refine ⟨S.set, ⟨?_, S.spanning⟩⟩
  intro n
  refine ⟨S.set_mem n, ?_⟩
  simpa [ν] using S.finite n

theorem IsBorelRegular.isOpenSigmaFinite_of_separableSpace
    [PseudoMetricSpace X] (hsep : TopologicalSpace.IsSeparable (Set.univ : Set X))
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ) (hloc : IsLocallyFinite μ) :
    IsOpenSigmaFinite μ := by
  let _ : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.mp hsep
  let _ : SecondCountableTopology X := inferInstance
  exact hμ.isOpenSigmaFinite_of_secondCountable hloc

end MeasureTheory.OuterMeasure
