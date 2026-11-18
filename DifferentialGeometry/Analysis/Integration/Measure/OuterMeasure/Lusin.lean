/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.RegularityGDelta
public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory.OuterMeasure

universe u

variable {X : Type u} [TopologicalSpace X]

namespace SimpleFunc

private theorem exists_isClosed_continuousOn
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X)
    (hreg : ∀ ⦃S : Set X⦄, MeasurableSet S → ν S ≠ ∞ →
      ∀ ⦃δ : ℝ≥0∞⦄, δ ≠ 0 →
        ∃ F : Set X, F ⊆ S ∧ IsClosed F ∧ ν (S \ F) < δ)
    (g : MeasureTheory.SimpleFunc X ℝ) {A : Set X} (hA : MeasurableSet A)
    (hAfin : ν A ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set X, C ⊆ A ∧ IsClosed C ∧ ν (A \ C) < ε ∧ ContinuousOn g C := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX =>
      let _ : IsEmpty X := hX
      refine ⟨∅, empty_subset _, isClosed_empty, ?_, continuousOn_empty g⟩
      simpa only [Subsingleton.elim A ∅, empty_sdiff, measure_empty] using
        (pos_iff_ne_zero.mpr hε)
  | inr hX =>
      let _ : Nonempty X := hX
      have hrange : g.range.Nonempty := ⟨g (Classical.choice hX), g.mem_range_self _⟩
      obtain ⟨δ, hδpos, hδsum⟩ :=
        ENNReal.exists_pos_mul_lt
          (a := (g.range.card : ℝ≥0∞)) (b := ε) (by finiteness) hε
      have happ : ∀ y : ℝ, ∃ F : Set X,
          F ⊆ A ∩ g ⁻¹' {y} ∧ IsClosed F ∧ ν ((A ∩ g ⁻¹' {y}) \ F) < δ := by
        intro y
        have hm : MeasurableSet (A ∩ g ⁻¹' {y}) :=
          hA.inter (g.measurableSet_fiber y)
        have hfin : ν (A ∩ g ⁻¹' {y}) ≠ ∞ :=
          ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
        obtain ⟨F, hFsub, hFclosed, hFsmall⟩ := hreg hm hfin hδpos.ne'
        exact ⟨F, hFsub, hFclosed, hFsmall⟩
      choose F hFsub hFclosed hFsmall using happ
      let C : Set X := ⋃ y ∈ g.range, F y
      have hCsub : C ⊆ A := by
        rintro x hx
        simp only [C, mem_iUnion] at hx
        obtain ⟨y, _, hxy⟩ := hx
        exact (hFsub y hxy).1
      have hCclosed : IsClosed C :=
        isClosed_biUnion_finset fun y _ => hFclosed y
      have hbadsub : A \ C ⊆ ⋃ y ∈ g.range, (A ∩ g ⁻¹' {y}) \ F y := by
        rintro x ⟨hxA, hxC⟩
        refine mem_iUnion₂.mpr ⟨g x, g.mem_range_self x, ?_⟩
        refine ⟨⟨hxA, by simp⟩, ?_⟩
        intro hxF
        exact hxC (mem_iUnion₂.mpr ⟨g x, g.mem_range_self x, hxF⟩)
      have hCsmall : ν (A \ C) < ε := by
        calc
          ν (A \ C) ≤ ν (⋃ y ∈ g.range, (A ∩ g ⁻¹' {y}) \ F y) :=
            measure_mono hbadsub
          _ ≤ ∑ y ∈ g.range, ν ((A ∩ g ⁻¹' {y}) \ F y) :=
            measure_biUnion_finset_le g.range _
          _ < ∑ _y ∈ g.range, δ :=
            ENNReal.sum_lt_sum_of_nonempty hrange fun y _ => hFsmall y
          _ = δ * (g.range.card : ℝ≥0∞) := by simp [mul_comm]
          _ < ε := hδsum
      have hCcontinuous : ContinuousOn g C := by
        intro x hxC
        simp only [C, mem_iUnion] at hxC
        obtain ⟨y, hy, hxy⟩ := hxC
        have hgxy : g x = y := (hFsub y hxy).2
        let U : Set X := (⋃ z ∈ g.range.erase y, F z)ᶜ
        have hUopen : IsOpen U :=
          (isClosed_biUnion_finset fun z _ => hFclosed z).isOpen_compl
        have hxU : x ∈ U := by
          simp only [U, mem_compl_iff, mem_iUnion, not_exists]
          intro z hz hzx
          have hgz : g x = z := (hFsub z hzx).2
          exact (Finset.mem_erase.mp hz).1 (hgz.symm.trans hgxy)
        have heq : g =ᶠ[𝓝[C] x] (fun _ : X => g x) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hxU),
            self_mem_nhdsWithin] with x' hxU' hxC'
          simp only [C, mem_iUnion] at hxC'
          obtain ⟨z, hz, hxz⟩ := hxC'
          have hgz : g x' = z := (hFsub z hxz).2
          have hzy : z = y := by
            by_contra hne
            exact hxU' (mem_iUnion₂.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩, hxz⟩)
          simp [hgz, hzy, hgxy]
        exact continuousWithinAt_const.congr_of_eventuallyEq heq rfl
      exact ⟨C, hCsub, hCclosed, hCsmall, hCcontinuous⟩

end SimpleFunc

private theorem exists_isClosed_continuousOn_of_measurable
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X)
    (hreg : ∀ ⦃S : Set X⦄, MeasurableSet S → ν S ≠ ∞ →
      ∀ ⦃δ : ℝ≥0∞⦄, δ ≠ 0 →
        ∃ F : Set X, F ⊆ S ∧ IsClosed F ∧ ν (S \ F) < δ)
    {A : Set X} (hA : MeasurableSet A) (hAfin : ν A ≠ ∞)
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set X, C ⊆ A ∧ IsClosed C ∧ ν (A \ C) < ε ∧ ContinuousOn f C := by
  classical
  let hs : StronglyMeasurable f := hf.stronglyMeasurable
  let g : ℕ → X → ℝ := fun n => hs.approx n
  obtain ⟨η, hηpos, hηtotal⟩ :=
    ENNReal.exists_pos_mul_lt (a := (3 : ℝ≥0∞)) (b := ε) (by simp) hε
  have hweight : ∀ n : ℕ, (η / 2) * 2⁻¹ ^ n ≠ 0 := by
    intro n
    apply mul_ne_zero
    · exact (ENNReal.div_pos hηpos.ne' (by norm_num)).ne'
    · exact ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.2 (by norm_num)) n
  have happ : ∀ n : ℕ, ∃ D : Set X,
      D ⊆ A ∧ IsClosed D ∧ ν (A \ D) < (η / 2) * 2⁻¹ ^ n ∧
        ContinuousOn (g n) D := by
    intro n
    simpa only [g] using
      SimpleFunc.exists_isClosed_continuousOn ν hreg (hs.approx n) hA hAfin (hweight n)
  choose D hDsub hDclosed hDsmall hDcontinuous using happ
  let q : Set X := ⋃ n : ℕ, A \ D n
  have hqmeas : MeasurableSet q :=
    MeasurableSet.iUnion fun n => hA.inter (hDclosed n).isOpen_compl.measurableSet
  have hqmeasure : ν q ≤ η := by
    calc
      ν q ≤ ∑' n : ℕ, ν (A \ D n) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, (η / 2) * 2⁻¹ ^ n :=
        ENNReal.tsum_le_tsum fun n => (hDsmall n).le
      _ ≤ η := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
        exact ENNReal.mul_div_le
  obtain ⟨t, htA, htmeas, htmeasure, htuniform⟩ :=
    tendstoUniformlyOn_of_ae_tendsto
      (f := g) (g := f) (μ := ν)
      (fun n => (hs.approx n).stronglyMeasurable) hs hA hAfin
      (Filter.Eventually.of_forall fun x _ => hs.tendsto_approx x) hηpos
  let R : Set X := A \ (q ∪ t)
  have hRmeas : MeasurableSet R := hA.inter (hqmeas.union htmeas).compl
  have hRfinite : ν R ≠ ∞ :=
    ne_top_of_le_ne_top hAfin (measure_mono (sdiff_subset.trans (subset_refl A)))
  obtain ⟨C, hCR, hCclosed, hCsmall⟩ := hreg hRmeas hRfinite hηpos.ne'
  have hCA : C ⊆ A := hCR.trans sdiff_subset
  have hCD : ∀ n : ℕ, C ⊆ D n := by
    intro n x hxC
    have hxR := hCR hxC
    by_contra hxD
    exact hxR.2 (Or.inl (mem_iUnion.mpr ⟨n, hxR.1, hxD⟩))
  have hCt : C ⊆ A \ t := by
    intro x hxC
    have hxR := hCR hxC
    exact ⟨hxR.1, fun hxt => hxR.2 (Or.inr hxt)⟩
  have hCcontinuous : ContinuousOn f C := by
    apply (htuniform.mono hCt).continuousOn
    exact Filter.Frequently.of_forall fun n => (hDcontinuous n).mono (hCD n)
  have hdiscard : A \ C ⊆ q ∪ t ∪ (R \ C) := by
    rintro x ⟨hxA, hxC⟩
    by_cases hxq : x ∈ q
    · exact Or.inl (Or.inl hxq)
    by_cases hxt : x ∈ t
    · exact Or.inl (Or.inr hxt)
    · exact Or.inr ⟨⟨hxA, by simp [hxq, hxt]⟩, hxC⟩
  have hmeasure : ν (A \ C) < ε := by
    calc
      ν (A \ C) ≤ ν (q ∪ t ∪ (R \ C)) := measure_mono hdiscard
      _ ≤ ν q + ν t + ν (R \ C) :=
        (measure_union_le _ _).trans <| add_le_add (measure_union_le q t) le_rfl
      _ < ν q + ν t + η := by
        apply ENNReal.add_lt_add_left
        · exact ENNReal.add_ne_top.2
            ⟨ne_top_of_le_ne_top (ne_top_of_lt <|
                ENNReal.lt_top_of_mul_ne_top_left
                  (ne_top_of_lt (hηtotal.trans_le le_top)) (by norm_num)) hqmeasure,
              ne_top_of_le_ne_top (ne_top_of_lt <|
                ENNReal.lt_top_of_mul_ne_top_left
                  (ne_top_of_lt (hηtotal.trans_le le_top)) (by norm_num)) htmeasure⟩
        · exact hCsmall
      _ ≤ η + η + η := add_le_add (add_le_add hqmeasure htmeasure) le_rfl
      _ = η * (3 : ℝ≥0∞) := by ring
      _ < ε := hηtotal
  exact ⟨C, hCA, hCclosed, hmeasure, hCcontinuous⟩

theorem IsBorelRegular.exists_isClosed_sdiff_lt_of_finite
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hX : ClosedSetsAreGDelta X) {S : Set X}
    (hS : μ.IsCaratheodory S) (hSfinite : μ S < ∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ C : Set X, C ⊆ S ∧ IsClosed C ∧ μ (S \ C) < δ := by
  let μS : OuterMeasure X := OuterMeasure.restrict S μ
  have hμS : IsBorelRegular μS := hμ.restrict hS hSfinite
  have hopenS : IsOpenSigmaFinite μS := by
    apply (isOpenSigmaFinite_iff μS).2
    refine ⟨fun _ => Set.univ, ?_, ?_⟩
    · intro n
      refine ⟨isOpen_univ, ?_⟩
      simpa only [μS, OuterMeasure.restrict_apply, univ_inter] using hSfinite
    · exact Set.iUnion_const Set.univ
  have hSμS : μS.IsCaratheodory S := isCaratheodory_restrict hS
  have heq :=
    hμS.measure_eq_iSup_isClosed_of_closedSetsAreGDelta hopenS hX hSμS
  have hμSS : μS S ≠ ∞ := by
    simpa only [μS, OuterMeasure.restrict_apply, inter_self] using hSfinite.ne
  by_cases hsmall : μS S < δ
  · refine ⟨∅, empty_subset _, isClosed_empty, ?_⟩
    simpa only [sdiff_empty, μS, OuterMeasure.restrict_apply, inter_self] using hsmall
  · have hδle : δ ≤ μS S := le_of_not_gt hsmall
    have hμSS0 : μS S ≠ 0 :=
      fun hz => hδ (nonpos_iff_eq_zero.mp (hz ▸ hδle))
    have hlower : μS S - δ < μS S :=
      ENNReal.sub_lt_self hμSS hμSS0 hδ
    obtain ⟨r, hlower_r, hr_mass⟩ := exists_between hlower
    have hrSup : r < ⨆ (C : Set X) (_ : C ⊆ S) (_ : IsClosed C), μS C := by
      rwa [← heq]
    obtain ⟨C, hrC⟩ := lt_iSup_iff.mp hrSup
    obtain ⟨hCS, hrC⟩ := lt_iSup_iff.mp hrC
    obtain ⟨hCclosed, hrC⟩ := lt_iSup_iff.mp hrC
    have hmass_add : μS S < μS C + δ := by
      refine (ENNReal.lt_add_of_sub_lt_right (Or.inl hμSS) hlower_r).trans_le ?_
      exact add_le_add hrC.le le_rfl
    have hCborel : @MeasurableSet X (borel X) C := by
      let _ : MeasurableSpace X := borel X
      let _ : OpensMeasurableSpace X := ⟨le_rfl⟩
      exact hCclosed.measurableSet
    have hCcar : μ.IsCaratheodory C :=
      hμ.borel_le_caratheodory C hCborel
    let _ : MeasurableSpace X := μ.caratheodory
    let _ : OpensMeasurableSpace X := ⟨hμ.borel_le_caratheodory⟩
    let ν : Measure X := @OuterMeasure.toMeasure X μ.caratheodory μ le_rfl
    have hνS : ν S = μ S := MeasureTheory.toMeasure_apply μ le_rfl hS
    have hνC : ν C = μ C := MeasureTheory.toMeasure_apply μ le_rfl hCcar
    have hmass_add' : ν S < ν C + δ := by
      rw [hνS, hνC]
      simpa only [μS, OuterMeasure.restrict_apply,
        inter_self, Set.inter_eq_left.mpr hCS] using hmass_add
    have hνCfinite : ν C ≠ ∞ :=
      ne_top_of_le_ne_top (by simpa only [hνS] using hSfinite.ne)
        (measure_mono hCS)
    have hdiff := measure_sdiff_lt_of_lt_add
      hCclosed.nullMeasurableSet hCS hνCfinite hmass_add'
    have hSmeas : MeasurableSet S := hS
    have hSCmeas : MeasurableSet (S \ C) := hSmeas.diff hCcar
    have hνSC : ν (S \ C) = μ (S \ C) :=
      MeasureTheory.toMeasure_apply μ le_rfl hSCmeas
    refine ⟨C, hCS, hCclosed, ?_⟩
    rwa [hνSC] at hdiff

theorem IsBorelRegular.exists_isClosed_continuousOn
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hX : ClosedSetsAreGDelta X) {A : Set X}
    (hA : μ.IsCaratheodory A) (hAfin : μ A < ∞)
    {f : X → ℝ} (hf : @Measurable X ℝ μ.caratheodory (borel ℝ) f)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set X, C ⊆ A ∧ IsClosed C ∧ μ (A \ C) < ε ∧ ContinuousOn f C := by
  let _ : MeasurableSpace X := μ.caratheodory
  let _ : OpensMeasurableSpace X := ⟨hμ.borel_le_caratheodory⟩
  let ν : Measure X := μ.toMeasure le_rfl
  have hreg : ∀ ⦃S : Set X⦄, MeasurableSet S → ν S ≠ ∞ →
      ∀ ⦃δ : ℝ≥0∞⦄, δ ≠ 0 →
        ∃ F : Set X, F ⊆ S ∧ IsClosed F ∧ ν (S \ F) < δ := by
    intro S hS hSfinite δ hδ
    have hSouter : μ S < ∞ := by
      rw [← MeasureTheory.toMeasure_apply μ le_rfl hS]
      exact hSfinite.lt_top
    obtain ⟨F, hFS, hFclosed, hFsmall⟩ :=
      hμ.exists_isClosed_sdiff_lt_of_finite hX hS hSouter hδ
    have hFborel : @MeasurableSet X (borel X) F := by
      let _ : MeasurableSpace X := borel X
      let _ : OpensMeasurableSpace X := ⟨le_rfl⟩
      exact hFclosed.measurableSet
    have hFcar : MeasurableSet F := hμ.borel_le_caratheodory F hFborel
    refine ⟨F, hFS, hFclosed, ?_⟩
    have hνSF : ν (S \ F) = μ (S \ F) :=
      MeasureTheory.toMeasure_apply μ le_rfl (hS.diff hFcar)
    rwa [hνSF]
  have hA' : MeasurableSet A := hA
  have hAfin' : ν A ≠ ∞ := by
    rw [MeasureTheory.toMeasure_apply μ le_rfl hA']
    exact hAfin.ne
  obtain ⟨C, hCA, hCclosed, hCsmall, hCcontinuous⟩ :=
    exists_isClosed_continuousOn_of_measurable ν hreg hA' hAfin' hf hε
  have hdiff : MeasurableSet (A \ C) := hA'.diff hCclosed.measurableSet
  refine ⟨C, hCA, hCclosed, ?_, hCcontinuous⟩
  rwa [MeasureTheory.toMeasure_apply μ le_rfl hdiff] at hCsmall

theorem IsBorelRegular.lusin_theorem
    {μ : OuterMeasure X} (hμ : IsBorelRegular μ)
    (hX : ClosedSetsAreGDelta X) {A : Set X}
    (hA : μ.IsCaratheodory A) (hAfin : μ A < ∞)
    (f : A → ℝ)
    (hf : @Measurable A ℝ
      (@Subtype.instMeasurableSpace X (fun x => x ∈ A) μ.caratheodory)
      (borel ℝ) f)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C : Set X) (hCA : C ⊆ A),
      IsClosed C ∧ μ (A \ C) < ε ∧
        Continuous (fun x : C => f ⟨x.1, hCA x.2⟩) := by
  let _ : MeasurableSpace X := μ.caratheodory
  have hAmeas : MeasurableSet A := hA
  have hf' : Measurable f := hf
  let g : X → ℝ := Function.extend ((↑) : A → X) f (fun _ => 0)
  have hg : Measurable g :=
    (MeasurableEmbedding.subtype_coe hAmeas).measurable_extend hf' measurable_const
  obtain ⟨C, hCA, hCclosed, hCsmall, hCcontinuous⟩ :=
    hμ.exists_isClosed_continuousOn hX hA hAfin hg hε
  refine ⟨C, hCA, hCclosed, hCsmall, ?_⟩
  have hgC : Continuous (fun x : C => g x) := hCcontinuous.domRestrict
  convert hgC using 1
  funext x
  have hext := Subtype.val_injective.extend_apply f (fun _ : X => (0 : ℝ))
    (⟨x.1, hCA x.2⟩ : A)
  exact hext.symm

end MeasureTheory.OuterMeasure
