/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.ContinuousExtension
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.MeanCurvatureBoundary
public import DifferentialGeometry.Analysis.Integration.Measure.PolarNorm
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.PolarRepresentation

@[expose] public section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal NNReal CompactlySupported BoundedContinuousFunction
open CompactlySupportedContinuousMap

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

theorem isLocallyBoundedCcFunctional_neg_domainContinuousFirstVariation (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    MeasureTheory.IsLocallyBoundedCcFunctional (-V.domainContinuousFirstVariation hV) := by
  intro K hK
  obtain ⟨C, hC, hbound⟩ := V.domainContinuousFirstVariation_local_bound hV K hK
  refine ⟨C, ?_⟩
  rintro y ⟨f, ⟨hunit, hsupp⟩, rfl⟩
  have hnorm : ‖f.toBoundedContinuousFunction‖ ≤ 1 :=
    BoundedContinuousFunction.norm_le zero_le_one |>.mpr hunit
  have h := hbound f hsupp
  have hf : (-V.domainContinuousFirstVariation hV) f =
      -(V.domainContinuousFirstVariation hV f) := rfl
  rw [hf]
  calc -(V.domainContinuousFirstVariation hV f) ≤ |V.domainContinuousFirstVariation hV f| :=
        neg_le_abs _
    _ ≤ C * ‖f.toBoundedContinuousFunction‖ := h
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one C

def domainTotalVariationMeasure (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) : Measure U := by
  letI : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  exact MeasureTheory.vectorFunctionalEnvelopeMeasure (-V.domainContinuousFirstVariation hV)
    (V.isLocallyBoundedCcFunctional_neg_domainContinuousFirstVariation hV)

instance domainTotalVariationMeasure.instIsFiniteMeasureOnCompacts (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    IsFiniteMeasureOnCompacts (V.domainTotalVariationMeasure hV) := by
  have hinst : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  refine ⟨fun K hK => ?_⟩
  change MeasureTheory.vectorFunctionalEnvelopeMeasure (-V.domainContinuousFirstVariation hV)
    (V.isLocallyBoundedCcFunctional_neg_domainContinuousFirstVariation hV) K < ∞
  rw [← Measure.toOuterMeasure_apply]
  exact (MeasureTheory.vectorFunctionalEnvelopeMeasure_isRadon _ _).finite_compacts hK

instance domainTotalVariationMeasure.instIsLocallyFiniteMeasure (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    IsLocallyFiniteMeasure (V.domainTotalVariationMeasure hV) := by
  have hinst : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  exact isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

instance domainTotalVariationMeasure.instRegular (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    (V.domainTotalVariationMeasure hV).Regular := by
  have hinst : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  change (MeasureTheory.vectorFunctionalEnvelopeMeasure (-V.domainContinuousFirstVariation hV)
    (V.isLocallyBoundedCcFunctional_neg_domainContinuousFirstVariation hV)).Regular
  exact (MeasureTheory.vectorFunctionalEnvelopeMeasure_isRadon _ _).regular_of_toOuterMeasure

theorem exists_stronglyMeasurable_domainPolarField (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    ∃ ν : U → EuclideanSpace ℝ (Fin N), StronglyMeasurable ν ∧
      (∀ᵐ x ∂V.domainTotalVariationMeasure hV, ‖ν x‖ = 1) ∧
      ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)),
        Integrable (fun x => inner ℝ (ν x) (f x)) (V.domainTotalVariationMeasure hV) ∧
        V.domainContinuousFirstVariation hV f =
          -(∫ x, inner ℝ (ν x) (f x) ∂V.domainTotalVariationMeasure hV) := by
  classical
  have inst : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  let L : C_c(U, EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ := -V.domainContinuousFirstVariation hV
  let hL := V.isLocallyBoundedCcFunctional_neg_domainContinuousFirstVariation hV
  let μ : Measure U := MeasureTheory.vectorFunctionalEnvelopeMeasure L hL
  let μcar := (MeasureTheory.isRadonOuterMeasure_toOuterMeasure μ).toCaratheodoryMeasure
  have hμcar_apply : ∀ A : Set U, μcar A = μ A := fun A => by
    rw [MeasureTheory.IsRadonOuterMeasure.toCaratheodoryMeasure_apply_all,
      Measure.toOuterMeasure_apply]
  have hae : ∀ {P : U → Prop}, (∀ᵐ x ∂μcar, P x) ↔ ∀ᵐ x ∂μ, P x := fun {P} => by
    simp only [ae_iff, hμcar_apply]
  have hint_μ : ∀ {f : U → ℝ}, StronglyMeasurable f →
      (∫ x, f x ∂μcar) = ∫ x, f x ∂μ := fun {f} hf =>
    MeasureTheory.integral_radonCaratheodoryMeasure μ hf
  obtain ⟨T, hT, hTL⟩ := MeasureTheory.riesz_representation_l1_extension L hL
  obtain ⟨ν₀, hν₀meas, hν₀le, hν₀local, hν₀rep⟩ :=
    MeasureTheory.exists_radon_caratheodory_L1_dual_field (μ := μ) T hT
  have hrep₀ : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)),
      T (MeasureTheory.compactlySupportedToL1 μ f) = ∫ x, inner ℝ (f x) (ν₀ x) ∂μcar :=
    fun f => hν₀rep f
  have hloc (k : ℕ) : AEStronglyMeasurable ν₀ (μ.restrict (compactCovering U k)) := by
    have hsm : StronglyMeasurable (MeasureTheory.compactL1DualField μ (compactCovering U k)
        (isCompact_compactCovering U k) T hT) :=
      MeasureTheory.compactL1DualField_stronglyMeasurable μ _ _ T hT
    exact hsm.aestronglyMeasurable.congr (hν₀local _ (isCompact_compactCovering U k)).symm
  have hAE : AEMeasurable ν₀ μ := by
    have h1 : AEMeasurable ν₀ (μ.restrict (⋃ k, compactCovering U k)) :=
      AEMeasurable.iUnion fun k => (hloc k).aemeasurable
    rwa [iUnion_compactCovering, Measure.restrict_univ] at h1
  have hAEs : AEStronglyMeasurable ν₀ μ := hAE.aestronglyMeasurable
  let g : U → EuclideanSpace ℝ (Fin N) := hAEs.mk ν₀
  have hgsm : StronglyMeasurable g := hAEs.stronglyMeasurable_mk
  have hg_eq : ν₀ =ᵐ[μ] g := hAEs.ae_eq_mk
  have hgle : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := by
    filter_upwards [hg_eq, Eventually.of_forall hν₀le] with x hx hxle
    rw [← hx]
    exact hxle
  have hrep : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)), L f = ∫ x, inner ℝ (f x) (g x) ∂μ := by
    intro f
    rw [← hTL f, hrep₀ f]
    have h2 : (∫ x, inner ℝ (f x) (ν₀ x) ∂μcar) =
        ∫ x, inner ℝ (f x) (g x) ∂μcar := by
      apply integral_congr_ae
      filter_upwards [hae.mpr hg_eq] with x hx
      rw [hx]
    have h3 : (∫ x, inner ℝ (f x) (g x) ∂μcar) = ∫ x, inner ℝ (f x) (g x) ∂μ :=
      hint_μ (f.continuous.stronglyMeasurable.inner (𝕜 := ℝ) hgsm)
    exact h2.trans h3
  have henv : ∀ f : C_c(U, ℝ≥0), MeasureTheory.vectorFunctionalEnvelope L hL f =
      ∫ x, (f x : ℝ) ∂μ := fun f =>
    MeasureTheory.riesz_representation_positive_envelope L hL f
  have hnorm_one : ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
    have hlocal (K : Set U) (hK : IsCompact K) : ∀ᵐ x ∂μ, x ∈ K → ‖g x‖ = 1 := by
      obtain ⟨f0, hf0K, hf0c, -, -⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
      let gCc : C_c(U, ℝ) := ⟨f0, hf0c⟩
      let f : C_c(U, ℝ≥0) := gCc.nnrealPart
      have hfK (x : U) (hx : x ∈ K) : (f x : ℝ) = 1 := by
        simp only [f, gCc, nnrealPart_apply, Real.coe_toNNReal']
        change max (f0 x) 0 = 1
        rw [hf0K hx]
        norm_num
      have hfi : Integrable (fun x => (f x : ℝ)) μ :=
        (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
          (f.hasCompactSupport.comp_left (by simp))
      have hfν : Integrable (fun x => (f x : ℝ) * ‖g x‖) μ := by
        apply hfi.mono' (hfi.aestronglyMeasurable.mul hgsm.norm.aestronglyMeasurable)
        filter_upwards [hgle] with x hx
        change ‖(f x : ℝ) * ‖g x‖‖ ≤ (f x : ℝ)
        rw [Real.norm_of_nonneg (mul_nonneg (f x).coe_nonneg (norm_nonneg _))]
        exact mul_le_of_le_one_right (f x).coe_nonneg hx
      have hupper : (fun x => (f x : ℝ) * ‖g x‖) ≤ᵐ[μ] (fun x => (f x : ℝ)) := by
        filter_upwards [hgle] with x hx
        exact mul_le_of_le_one_right (f x).coe_nonneg hx
      have hlower : (∫ x, (f x : ℝ) ∂μ) ≤ ∫ x, (f x : ℝ) * ‖g x‖ ∂μ := by
        rw [← henv]
        apply MeasureTheory.vectorFunctionalEnvelope_le
        intro ω hω
        have hωi : Integrable (fun x => ω x) μ := by
          simpa only [coe_toContinuousMap] using
            (ω.continuous.integrable_of_hasCompactSupport (μ := μ) ω.hasCompactSupport)
        have hinner : Integrable (fun x => inner ℝ (ω x) (g x)) μ := by
          apply hωi.norm.mono' (hωi.aestronglyMeasurable.inner (𝕜 := ℝ) hgsm.aestronglyMeasurable)
          filter_upwards [hgle] with x hx
          exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
        rw [hrep]
        apply integral_mono_ae hinner hfν
        exact Eventually.of_forall fun x => (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hω x) (norm_nonneg _))
      have heq : (fun x => (f x : ℝ) * ‖g x‖) =ᵐ[μ] (fun x => (f x : ℝ)) :=
        (integral_eq_iff_of_ae_le hfν hfi hupper).mp
          (le_antisymm (integral_mono_ae hfν hfi hupper) hlower)
      filter_upwards [heq] with x hx hxK
      simpa only [hfK x hxK, one_mul] using hx
    have hcov : ∀ᵐ x ∂μ.restrict (⋃ k, compactCovering U k), ‖g x‖ = 1 := by
      rw [MeasureTheory.ae_restrict_iUnion_iff]
      intro k
      exact (ae_restrict_iff' (isCompact_compactCovering U k).measurableSet).mpr
        (hlocal (compactCovering U k) (isCompact_compactCovering U k))
    rwa [iUnion_compactCovering, Measure.restrict_univ] at hcov
  have hInt : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)),
      Integrable (fun x => inner ℝ (g x) (f x)) μ := by
    intro f
    have hfi : Integrable (fun x => ‖f x‖) μ := by
      simpa only [coe_toContinuousMap] using
        (f.continuous.norm.integrable_of_hasCompactSupport (μ := μ) f.hasCompactSupport.norm)
    refine hfi.mono' ((hgsm.inner (𝕜 := ℝ) f.continuous.stronglyMeasurable).aestronglyMeasurable) ?_
    filter_upwards [hgle] with x hx
    calc ‖inner ℝ (g x) (f x)‖ ≤ ‖g x‖ * ‖f x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖f x‖ := by gcongr
      _ = ‖f x‖ := one_mul _
  have hmain : ∀ f : C_c(U, EuclideanSpace ℝ (Fin N)),
      Integrable (fun x => inner ℝ (g x) (f x)) μ ∧
      V.domainContinuousFirstVariation hV f = -(∫ x, inner ℝ (g x) (f x) ∂μ) := by
    intro f
    refine ⟨hInt f, ?_⟩
    rw [show V.domainContinuousFirstVariation hV f = -(L f) by simp [L], hrep f]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact real_inner_comm _ _
  refine ⟨g, hgsm, ?_, ?_⟩
  · change ∀ᵐ x ∂μ, ‖g x‖ = 1
    exact hnorm_one
  · intro f
    change Integrable (fun x => inner ℝ (g x) (f x)) μ ∧
      V.domainContinuousFirstVariation hV f = -(∫ x, inner ℝ (g x) (f x) ∂μ)
    exact hmain f

def domainPolarField (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation) :
    U → EuclideanSpace ℝ (Fin N) :=
  (V.exists_stronglyMeasurable_domainPolarField hV).choose

theorem stronglyMeasurable_domainPolarField (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    StronglyMeasurable (V.domainPolarField hV) :=
  (V.exists_stronglyMeasurable_domainPolarField hV).choose_spec.1

theorem ae_norm_domainPolarField (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    ∀ᵐ x ∂V.domainTotalVariationMeasure hV, ‖V.domainPolarField hV x‖ = 1 :=
  (V.exists_stronglyMeasurable_domainPolarField hV).choose_spec.2.1

theorem domainPolarField_spec (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    (f : C_c(U, EuclideanSpace ℝ (Fin N))) :
    Integrable (fun x => inner ℝ (V.domainPolarField hV x) (f x))
        (V.domainTotalVariationMeasure hV) ∧
      V.domainContinuousFirstVariation hV f =
        -(∫ x, inner ℝ (V.domainPolarField hV x) (f x)
          ∂V.domainTotalVariationMeasure hV) :=
  (V.exists_stronglyMeasurable_domainPolarField hV).choose_spec.2.2 f

theorem domainPolarField_spec_test (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    Integrable (fun x => inner ℝ (V.domainPolarField hV x) (X x))
        (V.domainTotalVariationMeasure hV) ∧
      V.firstVariation X =
        -(∫ x, inner ℝ (V.domainPolarField hV x) (X x)
          ∂V.domainTotalVariationMeasure hV) := by
  obtain ⟨hint, hrep⟩ := V.domainPolarField_spec hV (restrictContinuousTestField X.toContinuousTestField)
  refine ⟨hint.congr (Eventually.of_forall fun x => ?_), ?_⟩
  · change inner ℝ (V.domainPolarField hV x)
      ((restrictContinuousTestField X.toContinuousTestField) x) =
      inner ℝ (V.domainPolarField hV x) (X x)
    rfl
  · rw [← V.domainContinuousFirstVariation_eq_test hV X, hrep]
    congr 1

def totalVariationMeasure (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  (V.domainTotalVariationMeasure hV).map Subtype.val

def polarField (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
  Subtype.val.extend (V.domainPolarField hV) 0

theorem measurable_polarField (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation) :
    Measurable (V.polarField hV) :=
  (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).measurable_extend
    (V.stronglyMeasurable_domainPolarField hV).measurable measurable_const

theorem polarField_apply (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation) (x : U) :
    V.polarField hV x = V.domainPolarField hV x :=
  Subtype.val_injective.extend_apply _ _ x

theorem totalVariationMeasure_comap (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    (V.totalVariationMeasure hV).comap (Subtype.val : U → EuclideanSpace ℝ (Fin N)) =
      V.domainTotalVariationMeasure hV :=
  (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).comap_map _

theorem totalVariationMeasure_compl (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) : V.totalVariationMeasure hV Uᶜ = 0 := by
  rw [totalVariationMeasure, Measure.map_apply measurable_subtype_coe
    V.isOpen_domain.measurableSet.compl]
  simp

theorem ae_polarField_norm_one (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation) :
    ∀ᵐ x ∂V.totalVariationMeasure hV, ‖V.polarField hV x‖ = 1 := by
  rw [totalVariationMeasure,
    (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).ae_map_iff]
  filter_upwards [V.ae_norm_domainPolarField hV] with x hx
  rwa [polarField_apply]

theorem totalVariationMeasure_continuous (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (f : continuousTestFields U) :
    Integrable (fun x => inner ℝ (V.polarField hV x) (f.1 x)) (V.totalVariationMeasure hV) ∧
      V.continuousFirstVariation hV f =
        -(∫ x, inner ℝ (V.polarField hV x) (f.1 x) ∂V.totalVariationMeasure hV) := by
  have hemb := MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet
  obtain ⟨hint, hrep⟩ := V.domainPolarField_spec hV (restrictContinuousTestField f)
  constructor
  · rw [totalVariationMeasure, hemb.integrable_map_iff]
    refine hint.congr (Eventually.of_forall fun x => ?_)
    rw [Function.comp_apply, polarField_apply]
    rfl
  · rw [totalVariationMeasure, hemb.integral_map]
    have hgc : (domainContinuousTestFieldEquiv V.isOpen_domain)
        (restrictContinuousTestField f) = f := by
      rw [show restrictContinuousTestField f =
        (domainContinuousTestFieldEquiv V.isOpen_domain).symm f from rfl,
        LinearEquiv.apply_symm_apply]
    rw [show V.continuousFirstVariation hV f =
      V.domainContinuousFirstVariation hV (restrictContinuousTestField f) from by
        rw [show V.domainContinuousFirstVariation hV (restrictContinuousTestField f) =
          V.continuousFirstVariation hV ((domainContinuousTestFieldEquiv V.isOpen_domain)
            (restrictContinuousTestField f)) from rfl, hgc]]
    rw [hrep]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [polarField_apply]
    rfl

theorem isFirstVariationPolarRepresentation_polarField (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    V.isFirstVariationPolarRepresentation (V.totalVariationMeasure hV) (V.polarField hV) := by
  refine ⟨(V.measurable_polarField hV).aestronglyMeasurable, V.ae_polarField_norm_one hV,
    fun X => ?_⟩
  have h := V.totalVariationMeasure_continuous hV X.toContinuousTestField
  rwa [V.continuousFirstVariation_eq_test hV] at h

theorem totalVariationMeasure_ne_top_of_relativelyCompact (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hWU : IsCompact (closure W) ∧ closure W ⊆ U) :
    V.totalVariationMeasure hV W ≠ ∞ := by
  have hfinite : V.totalVariationMeasure hV (closure W) ≠ ∞ := by
    rw [totalVariationMeasure, Measure.map_apply measurable_subtype_coe hWU.1.measurableSet]
    exact (Topology.IsInducing.subtypeVal.isCompact_preimage' hWU.1
      (by simpa using hWU.2)).measure_ne_top
  exact ne_top_of_le_ne_top hfinite (measure_mono subset_closure)

theorem totalVariationMeasure_le_norm (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (W : Set (EuclideanSpace ℝ (Fin N)))
    (hW : IsOpen W) (hWU : IsCompact (closure W) ∧ closure W ⊆ U) :
    V.totalVariationMeasure hV W ≤ V.firstVariationNormOn W := by
  let μ := V.totalVariationMeasure hV
  let η : Measure W := μ.comap Subtype.val
  let : LocallyCompactSpace W := hW.locallyCompactSpace
  have hη : η univ = μ W := by
    rw [show η = μ.comap (Subtype.val : W → EuclideanSpace ℝ (Fin N)) from rfl,
      comap_subtype_coe_apply hW.measurableSet]
    simp
  have hμW : μ W ≠ ∞ := V.totalVariationMeasure_ne_top_of_relativelyCompact hV hWU
  let : IsFiniteMeasure η := ⟨by rw [hη]; exact lt_top_iff_ne_top.mpr hμW⟩
  let : η.Regular := inferInstance
  have hunit : ∀ᵐ x : W ∂η, ‖V.polarField hV x‖ = 1 :=
    (ae_restrict_iff_subtype hW.measurableSet).mp
      (ae_restrict_of_ae (V.ae_polarField_norm_one hV))
  have hbound := DifferentialGeometry.Analysis.Integration.Measure.measureReal_univ_le_of_unit_polar_tests η
    (fun x : W => V.polarField hV x)
    ((V.measurable_polarField hV).comp measurable_subtype_coe).aestronglyMeasurable
    hunit (V.firstVariationNormOn W).toReal
  have hsmall : W ⊆ U := subset_closure.trans hWU.2
  have hfin := hV W hW hWU
  have hmass : η.real univ ≤ (V.firstVariationNormOn W).toReal := by
    apply hbound
    intro f hf
    let fW : continuousTestFields W := zeroExtendContinuousTestField hW f
    let fU : continuousTestFields U := continuousTestFieldInclusion hsmall fW
    have heq : (∫ x : W, inner ℝ (V.polarField hV x) (f x) ∂η) =
        ∫ x, inner ℝ (V.polarField hV x) (fU.1 x) ∂μ := by
      calc
        _ = ∫ x : W, inner ℝ (V.polarField hV x) (fU.1 x) ∂η := by
          apply integral_congr_ae
          filter_upwards with x
          congr 1
          exact (zeroExtendContinuousTestField_apply hW f x).symm
        _ = ∫ x in W, inner ℝ (V.polarField hV x) (fU.1 x) ∂μ :=
          integral_subtype_comap hW.measurableSet
            (fun x => inner ℝ (V.polarField hV x) (fU.1 x))
        _ = ∫ x, inner ℝ (V.polarField hV x) (fU.1 x) ∂μ := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          change inner ℝ (V.polarField hV x) ((zeroExtendContinuousTestField hW f).1 x) = 0
          rw [zeroExtendContinuousTestField_apply_of_notMem hW f hx, inner_zero_right]
    rw [heq, ← abs_neg, ← (V.totalVariationMeasure_continuous hV fU).2]
    have hb := V.continuousFirstVariation_norm_bound hV hsmall hfin fU fW.2.2
    have hnorm : ‖fU‖ ≤ 1 := by
      change ‖zeroExtendContinuousTestField hW f‖ ≤ 1
      rw [zeroExtendContinuousTestField_norm]
      exact BoundedContinuousFunction.norm_le zero_le_one |>.mpr hf
    exact hb.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hnorm (ENNReal.toReal_nonneg (a := V.firstVariationNormOn W)))
  change (η univ).toReal ≤ (V.firstVariationNormOn W).toReal at hmass
  rw [hη] at hmass
  calc
    μ W = ENNReal.ofReal (μ W).toReal := (ENNReal.ofReal_toReal hμW).symm
    _ ≤ ENNReal.ofReal (V.firstVariationNormOn W).toReal := ENNReal.ofReal_le_ofReal hmass
    _ = V.firstVariationNormOn W := ENNReal.ofReal_toReal hfin

theorem totalVariationMeasure_eq_norm (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) (W : Set (EuclideanSpace ℝ (Fin N)))
    (hW : IsOpen W) (hWU : IsCompact (closure W) ∧ closure W ⊆ U) :
    V.totalVariationMeasure hV W = V.firstVariationNormOn W :=
  le_antisymm (V.totalVariationMeasure_le_norm hV W hW hWU)
    (V.firstVariationNormOn_le_of_polarRepresentation
      (V.isFirstVariationPolarRepresentation_polarField hV) W)

theorem isFirstVariationMeasure_totalVariationMeasure (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    V.isFirstVariationMeasure (V.totalVariationMeasure hV) := by
  refine ⟨?_, V.totalVariationMeasure_compl hV, V.totalVariationMeasure_eq_norm hV⟩
  rw [V.totalVariationMeasure_comap hV]
  infer_instance

theorem exists_totalVariationMeasure_polarField (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin N)))
      (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      V.isFirstVariationMeasure μ ∧ V.isFirstVariationPolarRepresentation μ ν :=
  ⟨V.totalVariationMeasure hV, V.polarField hV,
    V.isFirstVariationMeasure_totalVariationMeasure hV,
    V.isFirstVariationPolarRepresentation_polarField hV⟩

theorem hasLocallyBoundedFirstVariation_iff_exists_measure_polar (V : Varifold n U) :
    V.hasLocallyBoundedFirstVariation ↔
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin N)))
        (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        V.isFirstVariationMeasure μ ∧ V.isFirstVariationPolarRepresentation μ ν := by
  constructor
  · exact V.exists_totalVariationMeasure_polarField
  · rintro ⟨μ, ν, hμ, _⟩
    exact hμ.hasLocallyBoundedFirstVariation

theorem totalVariationMeasure_density_spec (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    AEMeasurable (V.firstVariationDensity (V.totalVariationMeasure hV)) V.weight ∧
      ∀ᵐ x ∂V.weight,
        Tendsto (fun r : ℝ ↦ V.totalVariationMeasure hV (Metric.closedBall x r) /
          V.weight (Metric.closedBall x r)) (𝓝[>] (0 : ℝ))
          (𝓝 (V.firstVariationDensity (V.totalVariationMeasure hV) x)) ∧
        V.firstVariationDensity (V.totalVariationMeasure hV) x ≠ ∞ :=
  (V.isFirstVariationMeasure_totalVariationMeasure hV).density_spec

theorem totalVariationMeasure_integral_eq_meanCurvature_add_boundary (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    (∫ x, inner ℝ (V.polarField hV x) (X x) ∂V.totalVariationMeasure hV) =
      (∫ x, (V.firstVariationDensity (V.totalVariationMeasure hV) x).toReal *
        inner ℝ (V.polarField hV x) (X x) ∂V.weight) +
        ∫ x, inner ℝ (V.polarField hV x) (X x)
          ∂V.generalizedBoundaryMeasure (V.totalVariationMeasure hV) :=
  (V.isFirstVariationMeasure_totalVariationMeasure hV).integral_eq_meanCurvature_add_boundary
    ((V.isFirstVariationPolarRepresentation_polarField hV).2.2 X).1

theorem totalVariationMeasure_boundary_spec (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    V.generalizedBoundaryMeasure (V.totalVariationMeasure hV) =
      (V.totalVariationMeasure hV).singularPart V.weight ∧
    V.weight (V.generalizedBoundarySet (V.totalVariationMeasure hV)) = 0 ∧
    Measure.Regular ((V.generalizedBoundaryMeasure
      (V.totalVariationMeasure hV)).comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) :=
  ⟨(V.isFirstVariationMeasure_totalVariationMeasure hV).boundaryMeasure_eq_singularPart,
    (V.isFirstVariationMeasure_totalVariationMeasure hV).boundarySet_weight_zero,
    (V.isFirstVariationMeasure_totalVariationMeasure hV).boundaryMeasure_regular⟩

theorem totalVariationMeasure_integrable_meanCurvature_and_boundary (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    Integrable (fun x => (V.firstVariationDensity (V.totalVariationMeasure hV) x).toReal *
      inner ℝ (V.polarField hV x) (X x)) V.weight ∧
    Integrable (fun x => inner ℝ (V.polarField hV x) (X x))
      (V.generalizedBoundaryMeasure (V.totalVariationMeasure hV)) :=
  (V.isFirstVariationMeasure_totalVariationMeasure hV).integrable_meanCurvature_inner_and_boundary
    (V.isFirstVariationPolarRepresentation_polarField hV) X

theorem firstVariation_eq_meanCurvature_add_boundary_of_locallyBounded
    (V : Varifold n U) (hV : V.hasLocallyBoundedFirstVariation)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    V.firstVariation X =
      -(∫ x, (V.firstVariationDensity (V.totalVariationMeasure hV) x).toReal *
        inner ℝ (V.polarField hV x) (X x) ∂V.weight) -
        ∫ x in V.generalizedBoundarySet (V.totalVariationMeasure hV),
          inner ℝ (V.polarField hV x) (X x)
          ∂V.generalizedBoundaryMeasure (V.totalVariationMeasure hV) :=
  (V.isFirstVariationMeasure_totalVariationMeasure hV).firstVariation_eq_meanCurvature_add_boundary
    (V.isFirstVariationPolarRepresentation_polarField hV) X

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
