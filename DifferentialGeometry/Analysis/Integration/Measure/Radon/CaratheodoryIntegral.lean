/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.Radon.LocalDualField
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.VectorFunctionalL1
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

public section

open CompactlySupportedContinuousMap MeasureTheory Set Filter
open scoped CompactlySupported ENNReal Topology

namespace MeasureTheory

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [mX : MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.Regular]

omit [T2Space X] [μ.Regular] in
theorem opensMeasurableSpace_radonCaratheodoryMeasure :
    @OpensMeasurableSpace X _ μ.toOuterMeasure.caratheodory := by
  refine @OpensMeasurableSpace.mk X _ μ.toOuterMeasure.caratheodory ?_
  exact (@OpensMeasurableSpace.borel_le X _ mX _).trans
    (le_toOuterMeasure_caratheodory μ)

private theorem radonCaratheodoryMeasure_trim :
    (μ.toOuterMeasure.toCaratheodoryMeasure).trim
      (le_toOuterMeasure_caratheodory μ) = μ := by
  ext A hA
  rw [trim_measurableSet_eq _ hA,
    (isRadonOuterMeasure_toOuterMeasure μ).toCaratheodoryMeasure_apply_all,
    Measure.toOuterMeasure_apply]

private theorem ae_radonCaratheodoryMeasure_iff {P : X → Prop} :
    (∀ᵐ x ∂μ.toOuterMeasure.toCaratheodoryMeasure, P x) ↔
      ∀ᵐ x ∂μ, P x := by
  simp only [ae_iff, (isRadonOuterMeasure_toOuterMeasure μ).toCaratheodoryMeasure_apply_all,
    Measure.toOuterMeasure_apply]

private theorem ae_restrict_radonCaratheodoryMeasure_iff {A : Set X} (hA : MeasurableSet A)
    {P : X → Prop} :
    (∀ᵐ x ∂(μ.toOuterMeasure.toCaratheodoryMeasure).restrict A, P x) ↔
      ∀ᵐ x ∂μ.restrict A, P x := by
  rw [ae_restrict_iff' (le_toOuterMeasure_caratheodory μ A hA),
    ae_restrict_iff' hA, ae_radonCaratheodoryMeasure_iff]

theorem integral_radonCaratheodoryMeasure {E : Type v} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} (hf : StronglyMeasurable f) :
    (∫ x, f x ∂μ.toOuterMeasure.toCaratheodoryMeasure) =
      ∫ x, f x ∂μ := by
  rw [integral_trim (le_toOuterMeasure_caratheodory μ) hf,
    radonCaratheodoryMeasure_trim]

private theorem setIntegral_radonCaratheodoryMeasure {E : Type v} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} (hf : StronglyMeasurable f)
    {A : Set X} (hA : MeasurableSet A) :
    (∫ x in A, f x ∂μ.toOuterMeasure.toCaratheodoryMeasure) =
      ∫ x in A, f x ∂μ := by
  rw [setIntegral_trim (le_toOuterMeasure_caratheodory μ) hf hA,
    radonCaratheodoryMeasure_trim]

section LocalDual

variable [LocallyCompactSpace X]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [LocallyCompactSpace X] in
private theorem compactL1DualField_represents_test
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) (f : C_c(X, H)) :
    T (compactlySupportedToL1 μ f) =
      ∫ x in tsupport f, inner ℝ (f x)
        (compactL1DualField μ (tsupport f) f.hasCompactSupport T hT x) ∂μ := by
  let K : Set X := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  let _ : Fact (μ K < ∞) := ⟨hK.measure_lt_top⟩
  have hf : MemLp (f : X → H) 2 (μ.restrict K) :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hzero : zeroExtendL1Continuous μ hK.measurableSet
      ((hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) =
        compactlySupportedToL1 μ f := by
    apply Lp.ext
    refine (zeroExtendL1Continuous_coeFn_toLp μ hK.measurableSet _).trans ?_
    refine EventuallyEq.trans ?_ (compactlySupportedToL1_coeFn μ f).symm
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  rw [← hzero]
  exact (boundedFiniteRestrictedL1Field_spec μ hK.measurableSet T hT).2.2 f hf

omit [LocallyCompactSpace X] in
private theorem radon_local_L1_dual_represents_test
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) (ν : X → H)
    (hν : ∀ (C : Set X) (hC : IsCompact C),
      ν =ᵐ[μ.restrict C] compactL1DualField μ C hC T hT)
    (f : C_c(X, H)) :
    T (compactlySupportedToL1 μ f) =
      ∫ x, inner ℝ (f x) (ν x)
        ∂μ.toOuterMeasure.toCaratheodoryMeasure := by
  rw [compactL1DualField_represents_test μ T hT f]
  have hstrong : StronglyMeasurable (fun x => inner ℝ (f x)
      (compactL1DualField μ (tsupport f) f.hasCompactSupport T hT x)) :=
    (f.continuous.stronglyMeasurable_of_hasCompactSupport f.hasCompactSupport).inner
      (compactL1DualField_stronglyMeasurable μ _ f.hasCompactSupport T hT)
  rw [← setIntegral_radonCaratheodoryMeasure μ hstrong f.hasCompactSupport.measurableSet]
  calc
    _ = ∫ x in tsupport f, inner ℝ (f x) (ν x)
        ∂μ.toOuterMeasure.toCaratheodoryMeasure := by
      apply integral_congr_ae
      have hae := (ae_restrict_radonCaratheodoryMeasure_iff μ
        f.hasCompactSupport.measurableSet).mpr (hν (tsupport f) f.hasCompactSupport)
      filter_upwards [hae] with x hx
      rw [hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]

theorem exists_radon_caratheodory_L1_dual_field [MeasurableSpace H] [BorelSpace H]
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) :
    ∃ ν : X → H, @Measurable X H μ.toOuterMeasure.caratheodory _ ν ∧
      (∀ x, ‖ν x‖ ≤ 1) ∧
      (∀ (C : Set X) (hC : IsCompact C),
        ν =ᵐ[μ.restrict C] compactL1DualField μ C hC T hT) ∧
      ∀ f : C_c(X, H), T (compactlySupportedToL1 μ f) =
        ∫ x, inner ℝ (f x) (ν x)
          ∂μ.toOuterMeasure.toCaratheodoryMeasure := by
  obtain ⟨ν, hν, hνle, hνlocal⟩ := exists_radon_local_L1_dual_field μ T hT
  exact ⟨ν, hν, hνle, hνlocal, radon_local_L1_dual_represents_test μ T hT ν hνlocal⟩

end LocalDual

end MeasureTheory

open MeasureTheory
open scoped CompactlySupported NNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Radon

theorem riesz_representation_nnreal
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (Λ : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0) :
    ∃ μ : OuterMeasure X, IsRadonOuterMeasure μ ∧
      ∀ f : C_c(X, ℝ≥0), (Λ f : ℝ) =
        ∫ x, (f x : ℝ) ∂(@OuterMeasure.toMeasure X μ.caratheodory μ le_rfl) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  refine ⟨(NNRealRMK.rieszMeasure Λ).toOuterMeasure,
    isRadonOuterMeasure_toOuterMeasure _, fun f => ?_⟩
  have hf : StronglyMeasurable (fun x => (f x : ℝ)) :=
    (NNReal.continuous_coe.comp f.continuous).stronglyMeasurable
  change (Λ f : ℝ) =
    ∫ x, (f x : ℝ) ∂(NNRealRMK.rieszMeasure Λ).toOuterMeasure.toCaratheodoryMeasure
  rw [integral_radonCaratheodoryMeasure _ hf, NNRealRMK.integral_rieszMeasure]

end DifferentialGeometry.Analysis.Integration.Measure.Radon
