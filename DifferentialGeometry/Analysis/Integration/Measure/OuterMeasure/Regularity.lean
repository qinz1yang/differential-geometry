/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import DifferentialGeometry.Analysis.Integration.Measure.OuterMeasure.Caratheodory

@[expose] public section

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
