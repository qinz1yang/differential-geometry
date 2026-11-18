/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Representation
public import DifferentialGeometry.Analysis.Integration.Measure.RadonCompactness
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

def radonConverges (Vi : ℕ → Varifold n U) (V : Varifold n U) : Prop :=
  ∀ f : C_c(U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ℝ),
    Tendsto (fun i ↦ ∫ z, f z ∂(Vi i).domainMeasure) atTop
      (𝓝 (∫ z, f z ∂V.domainMeasure))

def divergenceDomainTest (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    C_c(U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))), ℝ) where
  toFun z := tangentialDivergence X z.1.1 z.1.2
  continuous_toFun := (continuous_tangentialDivergence X.contDiff).comp continuous_subtype_val
  hasCompactSupport' := by
    let F := fun z : EuclideanSpace ℝ (Fin N) ×
      Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ tangentialDivergence X z.1 z.2
    have hcompact : IsCompact (tsupport F) :=
      hasCompactSupport_tangentialDivergence X X.compactSupport
    have hsupport : tsupport F ⊆ U ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) := by
      apply (closure_minimal (support_tangentialDivergence_subset X)
        ((isClosed_tsupport X).prod isClosed_univ)).trans
      exact Set.prod_mono X.support_subset (subset_refl _)
    have hK : IsCompact ((Subtype.val :
        U ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))) →
        EuclideanSpace ℝ (Fin N) ×
          Grassmannian n (EuclideanSpace ℝ (Fin N))) ⁻¹' tsupport F) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact (by
        intro z hz
        exact ⟨⟨z, hsupport hz⟩, rfl⟩)
    exact hK.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage F continuous_subtype_val)

theorem integral_divergenceDomainTest (V : Varifold n U)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    (∫ z, divergenceDomainTest X z ∂V.domainMeasure) = V.firstVariation X := by
  rw [firstVariation, ← V.map_domainMeasure,
    (MeasurableEmbedding.subtype_coe
      (V.isOpen_domain.measurableSet.prod MeasurableSet.univ)).integral_map]
  rfl

theorem radonConverges.firstVariation_tendsto
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    Tendsto (fun i ↦ (Vi i).firstVariation X) atTop (𝓝 (V.firstVariation X)) := by
  simpa only [integral_divergenceDomainTest] using h (divergenceDomainTest X)

theorem radonConverges.firstVariationNormOn_le_liminf
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (W : Set (EuclideanSpace ℝ (Fin N))) :
    V.firstVariationNormOn W ≤ liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop := by
  classical
  change (⨆ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
    if X.unitSupportedIn W then ENNReal.ofReal |V.firstVariation X| else 0) ≤
    liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop
  refine iSup_le fun X ↦ ?_
  by_cases hX : X.unitSupportedIn W
  · rw [ite_eq_left hX]
    calc
      ENNReal.ofReal |V.firstVariation X| =
          liminf (fun i ↦ ENNReal.ofReal |(Vi i).firstVariation X|) atTop :=
        (ENNReal.tendsto_ofReal (h.firstVariation_tendsto X).abs).liminf_eq.symm
      _ ≤ liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i ↦ le_firstVariationNormOn (Vi i) W X hX)
  · rw [ite_eq_right hX]
    exact zero_le

theorem radonConverges.hasLocallyBoundedFirstVariation
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (hbound : ∀ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W →
      (IsCompact (closure W) ∧ closure W ⊆ U) →
      liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop ≠ ∞) :
    V.hasLocallyBoundedFirstVariation := by
  intro W hW hWU
  exact ne_top_of_le_ne_top (hbound W hW hWU) (h.firstVariationNormOn_le_liminf W)

theorem radonConverges.totalVariationMeasure_le_liminf
    {Vi : ℕ → Varifold n U} {V : Varifold n U} (h : radonConverges Vi V)
    (hi : ∀ i, (Vi i).hasLocallyBoundedFirstVariation)
    (hbound : ∀ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W →
      (IsCompact (closure W) ∧ closure W ⊆ U) →
      liminf (fun i ↦ (Vi i).firstVariationNormOn W) atTop ≠ ∞)
    (W : Set (EuclideanSpace ℝ (Fin N))) (hW : IsOpen W)
    (hWU : IsCompact (closure W) ∧ closure W ⊆ U) :
    V.totalVariationMeasure (h.hasLocallyBoundedFirstVariation hbound) W ≤
      liminf (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) atTop := by
  have h2 : (fun i ↦ (Vi i).totalVariationMeasure (hi i) W) =
      fun i => (Vi i).firstVariationNormOn W :=
    funext fun i => (Vi i).totalVariationMeasure_eq_norm (hi i) W hW hWU
  rw [V.totalVariationMeasure_eq_norm _ W hW hWU, h2]
  exact h.firstVariationNormOn_le_liminf W

theorem exists_radonConverges_of_uniform_mass (hU : IsOpen U) (Vi : ℕ → Varifold n U)
    (hmass : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, (Vi i).massOn K ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ V : Varifold n U, radonConverges (fun i => Vi (φ i)) V := by
  classical
  let G := Grassmannian n (EuclideanSpace ℝ (Fin N))
  let X : Set (EuclideanSpace ℝ (Fin N) × G) := U ×ˢ (univ : Set G)
  have hX : LocallyCompactSpace ↥X := (hU.prod isOpen_univ).locallyCompactSpace
  let μ : ℕ → OuterMeasure ↥X := fun i => ((Vi i).domainMeasure).toOuterMeasure
  have hμ (i : ℕ) : IsRadonOuterMeasure (μ i) := by
    have hreg : (Vi i).domainMeasure.Regular := inferInstance
    exact isRadonOuterMeasure_toOuterMeasure _
  have hbound : ∀ K : Set ↥X, IsCompact K → ⨆ k, μ k K < ∞ := by
    intro K hK
    have hK' : IsCompact ((fun z : ↥X => (z : EuclideanSpace ℝ (Fin N) × G).1) '' K) :=
      hK.image (continuous_fst.comp continuous_subtype_val)
    have hK'U : ((fun z : ↥X => (z : EuclideanSpace ℝ (Fin N) × G).1) '' K) ⊆ U := by
      rintro _ ⟨z, _, rfl⟩
      exact z.2.1
    obtain ⟨C, hC, hb⟩ := hmass _ hK' hK'U
    have hsub : (Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) '' K ⊆
        ((fun z : ↥X => (z : EuclideanSpace ℝ (Fin N) × G).1) '' K) ×ˢ (univ : Set G) := by
      rintro w ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, mem_univ _⟩
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (lt_top_iff_ne_top.mpr hC)
    change ((Vi i).domainMeasure) K ≤ C
    rw [domainMeasure_apply]
    refine (measure_mono hsub).trans ?_
    rw [← Varifold.massOn_eq (Vi i) (hK'.measurableSet)]
    exact hb i
  obtain ⟨φ, hφ, μlim, hμlim, hconv⟩ :=
    DifferentialGeometry.Analysis.Measure.radon_compactness μ hμ hbound
  have hXm : MeasurableSet X := hU.measurableSet.prod MeasurableSet.univ
  have hborel : (borel ↥X : MeasurableSpace ↥X) ≤ μlim.caratheodory :=
    hμlim.borel_regular.borel_le_caratheodory
  have hmeas : @Measurable ↥X (EuclideanSpace ℝ (Fin N) × G) μlim.caratheodory _
      (Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) :=
    Measurable.mono measurable_subtype_coe (BorelSpace.measurable_eq (α := ↥X) ▸ hborel) le_rfl
  let νcar := hμlim.toCaratheodoryMeasure
  let ν : Measure (EuclideanSpace ℝ (Fin N) × G) :=
    @Measure.map ↥X (EuclideanSpace ℝ (Fin N) × G) μlim.caratheodory _ Subtype.val νcar
  have hν : ∀ s : Set (EuclideanSpace ℝ (Fin N) × G), MeasurableSet s →
      ν s = μlim (Subtype.val ⁻¹' s) := by
    intro s hs
    rw [show ν s = νcar (Subtype.val ⁻¹' s) from Measure.map_apply hmeas hs]
    exact hμlim.toCaratheodoryMeasure_apply_all _
  let V : Varifold n U :=
    { isOpen_domain := hU
      toMeasure := ν
      supported := by
        rw [hν _ (hU.measurableSet.compl.prod MeasurableSet.univ)]
        have hempty : (Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) ⁻¹'
            (Uᶜ ×ˢ (univ : Set G)) = (∅ : Set ↥X) := by
          ext z
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          exact fun h => h.1 z.2.1
        rw [hempty, measure_empty]
      finite_on_compact := by
        intro K hK hKU
        rw [hν _ (hK.measurableSet.prod MeasurableSet.univ)]
        have hcomp : IsCompact ((Subtype.val : ↥X → EuclideanSpace ℝ (Fin N) × G) ⁻¹'
            (K ×ˢ (univ : Set G))) := by
          refine Topology.IsInducing.subtypeVal.isCompact_preimage'
            (hK.prod isCompact_univ) ?_
          rintro ⟨x, S⟩ ⟨hxK, -⟩
          exact ⟨⟨(x, S), hKU hxK, mem_univ S⟩, rfl⟩
        exact (hμlim.finite_compacts hcomp).ne }
  refine ⟨φ, hφ, V, fun f => ?_⟩
  have h1 : ∀ k, (∫ z, f z ∂(@OuterMeasure.toMeasure ↥X (μ (φ k)).caratheodory
      (μ (φ k)) le_rfl)) = ∫ z, f z ∂((Vi (φ k)).domainMeasure) := fun k =>
    MeasureTheory.integral_radonCaratheodoryMeasure ((Vi (φ k)).domainMeasure)
      f.continuous.stronglyMeasurable
  have h2 : (∫ z, f z ∂(@OuterMeasure.toMeasure ↥X μlim.caratheodory μlim le_rfl)) =
      ∫ z, f z ∂V.domainMeasure := by
    change (∫ z, f z ∂νcar) = ∫ z, f z ∂V.domainMeasure
    have hF : ∀ z : ↥X, (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ)))
        (Subtype.val z) = f z := fun z => Subtype.val_injective.extend_apply _ _ z
    have hzero : ∀ x : EuclideanSpace ℝ (Fin N) × G, x ∉ X →
        (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ))) x = 0 := by
      intro x hx
      apply Function.extend_apply'
      rintro ⟨y, rfl⟩
      exact hx y.2
    have hFmeas : Measurable (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe hXm).measurable_extend f.continuous.measurable
        measurable_const
    rw [show V.domainMeasure = ν.comap Subtype.val from rfl]
    rw [show (∫ z : ↥X, f z ∂(ν.comap Subtype.val)) =
      ∫ z : ↥X, (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ))) ↑z
        ∂(ν.comap Subtype.val) from
      integral_congr_ae (Eventually.of_forall fun z => (hF z).symm)]
    rw [integral_subtype_comap hXm (Subtype.val.extend (fun z : ↥X => f z) (fun _ => (0 : ℝ)))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    rw [show ν = @Measure.map ↥X (EuclideanSpace ℝ (Fin N) × G) μlim.caratheodory _
      Subtype.val νcar from rfl]
    rw [integral_map hmeas.aemeasurable hFmeas.stronglyMeasurable.aestronglyMeasurable]
    exact (integral_congr_ae (Eventually.of_forall fun z => hF z)).symm
  simpa only [h1, h2] using hconv f

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
