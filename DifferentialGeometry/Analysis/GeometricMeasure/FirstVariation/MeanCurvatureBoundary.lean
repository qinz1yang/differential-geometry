/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.SymmetricDensity

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace MeasureTheory

theorem ae_tendsto_measureRatio_atTop_singularPart
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [HasBesicovitchCovering E]
    (μ ν : Measure E) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ.singularPart ν,
      Tendsto (fun r : ℝ ↦ μ (closedBall x r) / ν (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 ∞) := by
  have hac := (Measure.singularPart_le μ ν).absolutelyContinuous
  filter_upwards [hac.ae_le (Besicovitch.ae_tendsto_rnDeriv ν μ),
    ν.rnDeriv_eq_zero_ae_singularPart μ,
    hac.ae_le (Besicovitch.vitaliFamily μ).ae_eventually_measure_pos]
      with x hx hzero hpos
  rw [hzero] at hx
  have hinv : Tendsto
      (fun r : ℝ ↦ (ν (closedBall x r) / μ (closedBall x r))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ∞) := by
    simpa only [ENNReal.inv_zero] using tendsto_inv_iff.mpr hx
  apply hinv.congr'
  filter_upwards [(Besicovitch.tendsto_filterAt μ x).eventually hpos,
    (Besicovitch.tendsto_filterAt μ x).eventually
      ((Besicovitch.vitaliFamily μ).eventually_measure_lt_top x)] with r hr0 hrt
  exact ENNReal.inv_div (Or.inl hrt.ne) (Or.inl hr0.ne')

end MeasureTheory

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

theorem ae_tendsto_firstVariationDensity_atTop_singularPart
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂(μ.map Subtype.val).singularPart V.weight,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
        V.weight (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 ∞) := by
  let : HasBesicovitchCovering U := MeasureTheory.hasBesicovitchCovering_subtype U
  have hemb := MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet
  have hball (ν : Measure U) (x : U) (r : ℝ) :
      ν.map Subtype.val (closedBall (x : EuclideanSpace ℝ (Fin N)) r) = ν (closedBall x r) := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_closedBall]
    rfl
  have hlocal : ∀ᵐ (x : U) ∂μ.singularPart V.domainWeight,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val)
        (closedBall (x : EuclideanSpace ℝ (Fin N)) r) /
        V.weight (closedBall (x : EuclideanSpace ℝ (Fin N)) r)) (𝓝[>] (0 : ℝ)) (𝓝 ∞) := by
    filter_upwards [MeasureTheory.ae_tendsto_measureRatio_atTop_singularPart μ V.domainWeight]
      with x hx
    simpa only [← V.map_domainWeight, hball] using hx
  have h : ∀ᵐ x ∂(μ.singularPart V.domainWeight).map Subtype.val,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
        V.weight (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 ∞) := hemb.ae_map_iff.mpr hlocal
  rwa [← hemb.singularPart_map, V.map_domainWeight] at h

def generalizedBoundarySet (V : Varifold n U)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N)) :=
  U ∩ {x | V.firstVariationDensity μ x = ∞}

theorem weight_generalizedBoundarySet
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    V.weight (V.generalizedBoundarySet (μ.map Subtype.val)) = 0 :=
  measure_mono_null inter_subset_right (V.weight_firstVariationDensity_eq_top μ)

theorem singularPart_ae_mem_generalizedBoundarySet
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂(μ.map Subtype.val).singularPart V.weight,
      x ∈ V.generalizedBoundarySet (μ.map Subtype.val) := by
  have hU : ∀ᵐ x ∂μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N)), x ∈ U := by
    rw [(MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).ae_map_iff]
    exact Filter.Eventually.of_forall fun x ↦ x.property
  filter_upwards [V.ae_tendsto_firstVariationDensity_atTop_singularPart μ,
    (Measure.singularPart_le _ _).absolutelyContinuous.ae_le hU] with x hx hxU
  exact ⟨hxU, hx.limsup_eq⟩

theorem singularPart_eq_restrict_generalizedBoundarySet
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    (μ.map Subtype.val).singularPart V.weight =
      (μ.map Subtype.val).restrict (V.generalizedBoundarySet (μ.map Subtype.val)) := by
  let : SigmaFinite (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) :=
    (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map
  exact Measure.singularPart_eq_restrict
    (V.singularPart_ae_mem_generalizedBoundarySet μ)
    (V.weight_generalizedBoundarySet μ)

theorem ae_tendsto_firstVariationDensity_numerator
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂μ.map Subtype.val,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
        V.weight (closedBall x r)) (𝓝[>] (0 : ℝ))
        (𝓝 (V.firstVariationDensity (μ.map Subtype.val) x)) := by
  let : SigmaFinite (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) :=
    (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map
  rw [show ae (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) =
    ae ((μ.map Subtype.val).singularPart V.weight +
      V.weight.withDensity ((μ.map Subtype.val).rnDeriv V.weight)) from
        congrArg ae (Measure.haveLebesgueDecomposition_add _ _), ae_add_measure_iff]
  constructor
  · filter_upwards [V.ae_tendsto_firstVariationDensity_atTop_singularPart μ] with x hx
    have hlim : V.firstVariationDensity (μ.map Subtype.val) x = ∞ := hx.limsup_eq
    rwa [hlim]
  · exact (withDensity_absolutelyContinuous _ _).ae_le
      (V.ae_tendsto_firstVariationDensity μ)

theorem nullMeasurableSet_generalizedBoundarySet
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    NullMeasurableSet (V.generalizedBoundarySet (μ.map Subtype.val))
      (μ.map Subtype.val) := by
  let : SigmaFinite (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) :=
    (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map
  let hs := Measure.mutuallySingular_singularPart (μ.map Subtype.val) V.weight
  apply hs.measurableSet_nullSet.compl.nullMeasurableSet.congr
  change ∀ᵐ x ∂μ.map Subtype.val,
    (x ∈ hs.nullSetᶜ) = (x ∈ V.generalizedBoundarySet (μ.map Subtype.val))
  rw [show ae (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) =
    ae ((μ.map Subtype.val).singularPart V.weight +
      V.weight.withDensity ((μ.map Subtype.val).rnDeriv V.weight)) from
        congrArg ae (Measure.haveLebesgueDecomposition_add _ _), ae_add_measure_iff]
  constructor
  · have hT : ∀ᵐ x ∂(μ.map Subtype.val).singularPart V.weight, x ∈ hs.nullSetᶜ :=
      measure_eq_zero_iff_ae_notMem.mp hs.measure_nullSet
    filter_upwards [hT, V.singularPart_ae_mem_generalizedBoundarySet μ] with x hx hz
    exact propext (iff_of_true hx hz)
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    have hT : ∀ᵐ x ∂V.weight, x ∉ hs.nullSetᶜ :=
      measure_eq_zero_iff_ae_notMem.mp hs.measure_compl_nullSet
    have hZ := measure_eq_zero_iff_ae_notMem.mp (V.weight_generalizedBoundarySet μ)
    filter_upwards [hT, hZ] with x hx hz
    exact propext (iff_of_false hx hz)

def generalizedBoundaryMeasure (V : Varifold n U)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Measure (EuclideanSpace ℝ (Fin N)) :=
  μ.restrict (V.generalizedBoundarySet μ)

def generalizedMeanCurvatureScalar (V : Varifold n U)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  V.firstVariationDensity μ x

def generalizedMeanCurvature (V : Varifold n U)
    (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (_hx : V.firstVariationDensity μ x ≠ ∞) :
    EuclideanSpace ℝ (Fin N) :=
  (V.firstVariationDensity μ x).toReal • ν x

theorem lebesgueDecomposition
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    μ.map Subtype.val =
      V.weight.withDensity (V.firstVariationDensity (μ.map Subtype.val)) +
        V.generalizedBoundaryMeasure (μ.map Subtype.val) := by
  let : SigmaFinite (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) :=
    (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map
  rw [withDensity_congr_ae (V.firstVariationDensity_ae_eq_rnDeriv μ),
    generalizedBoundaryMeasure,
    ← V.singularPart_eq_restrict_generalizedBoundarySet μ]
  exact (Measure.rnDeriv_add_singularPart _ _).symm

theorem integrable_density_smul_and_boundary
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin N) → F} (hf : Integrable f (μ.map Subtype.val)) :
    Integrable (fun x ↦ (V.firstVariationDensity (μ.map Subtype.val) x).toReal • f x) V.weight ∧
      Integrable f (V.generalizedBoundaryMeasure (μ.map Subtype.val)) := by
  have hs := hf
  rw [V.lebesgueDecomposition μ, integrable_add_measure] at hs
  exact ⟨(integrable_withDensity_iff_integrable_smul₀'
    (V.aemeasurable_firstVariationDensity μ)
    ((V.firstVariationDensity_ne_top_ae μ).mono fun _ hx ↦ hx.lt_top)).mp hs.1,
    hs.2⟩

theorem integral_eq_density_add_boundary
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin N) → F} (hf : Integrable f (μ.map Subtype.val)) :
    ∫ x, f x ∂μ.map Subtype.val =
      (∫ x, (V.firstVariationDensity (μ.map Subtype.val) x).toReal • f x ∂V.weight) +
        ∫ x, f x ∂V.generalizedBoundaryMeasure (μ.map Subtype.val) := by
  have hs := hf
  rw [V.lebesgueDecomposition μ, integrable_add_measure] at hs
  calc
    _ = ∫ x, f x ∂(V.weight.withDensity
        (V.firstVariationDensity (μ.map Subtype.val)) +
          V.generalizedBoundaryMeasure (μ.map Subtype.val)) := by
      rw [← V.lebesgueDecomposition μ]
    _ = _ := by
      rw [integral_add_measure hs.1 hs.2,
        integral_withDensity_eq_integral_toReal_smul₀
          (V.aemeasurable_firstVariationDensity μ)
          ((V.firstVariationDensity_ne_top_ae μ).mono fun _ hx ↦ hx.lt_top)]

theorem isFirstVariationMeasure.boundaryMeasure_eq_singularPart
    {V : Varifold n U} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : V.isFirstVariationMeasure μ) :
    V.generalizedBoundaryMeasure μ = μ.singularPart V.weight := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  have h := V.singularPart_eq_restrict_generalizedBoundarySet (μ.comap Subtype.val)
  rw [hμ.map_comap_eq] at h
  exact h.symm

theorem isFirstVariationMeasure.boundarySet_weight_zero
    {V : Varifold n U} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : V.isFirstVariationMeasure μ) :
    V.weight (V.generalizedBoundarySet μ) = 0 := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  have h := V.weight_generalizedBoundarySet (μ.comap Subtype.val)
  rwa [hμ.map_comap_eq] at h

theorem isFirstVariationMeasure.boundaryMeasure_regular
    {V : Varifold n U} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : V.isFirstVariationMeasure μ) :
    Measure.Regular ((V.generalizedBoundaryMeasure μ).comap
      (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  let : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  have hemb := MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet
  have hle : (V.generalizedBoundaryMeasure μ).comap
      (Subtype.val : U → EuclideanSpace ℝ (Fin N)) ≤ μ.comap Subtype.val := by
    intro s
    rw [hemb.comap_apply, hemb.comap_apply]
    exact Measure.restrict_le_self _
  let : IsLocallyFiniteMeasure ((V.generalizedBoundaryMeasure μ).comap
      (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := Measure.isLocallyFiniteMeasure_of_le hle
  infer_instance

theorem isFirstVariationMeasure.integrable_meanCurvature_inner_and_boundary
    {V : Varifold n U} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : V.isFirstVariationMeasure μ) {ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν : V.isFirstVariationPolarRepresentation μ ν)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    Integrable (fun x ↦ (V.firstVariationDensity μ x).toReal * inner ℝ (ν x) (X x)) V.weight ∧
      Integrable (fun x ↦ inner ℝ (ν x) (X x)) (V.generalizedBoundaryMeasure μ) := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  have h := V.integrable_density_smul_and_boundary (μ.comap Subtype.val)
    (f := fun x ↦ inner ℝ (ν x) (X x))
  rw [hμ.map_comap_eq] at h
  simpa only [real_inner_smul_left, smul_eq_mul] using h (hν.2.2 X).1

theorem isFirstVariationMeasure.integral_eq_meanCurvature_add_boundary
    {V : Varifold n U} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : V.isFirstVariationMeasure μ)
    {ν X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hint : Integrable (fun x ↦ inner ℝ (ν x) (X x)) μ) :
    (∫ x, inner ℝ (ν x) (X x) ∂μ) =
      (∫ x, (V.firstVariationDensity μ x).toReal * inner ℝ (ν x) (X x) ∂V.weight) +
        ∫ x, inner ℝ (ν x) (X x) ∂V.generalizedBoundaryMeasure μ := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  have h := V.integral_eq_density_add_boundary (μ.comap Subtype.val)
    (f := fun x ↦ inner ℝ (ν x) (X x))
  rw [hμ.map_comap_eq] at h
  simpa only [real_inner_smul_left, smul_eq_mul] using h hint

theorem isFirstVariationMeasure.firstVariation_eq_meanCurvature_add_boundary
    {V : Varifold n U} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : V.isFirstVariationMeasure μ) {ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hν : V.isFirstVariationPolarRepresentation μ ν)
    (X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U) :
    V.firstVariation X =
      -(∫ x, (V.firstVariationDensity μ x).toReal * inner ℝ (ν x) (X x) ∂V.weight) -
        ∫ x in V.generalizedBoundarySet μ, inner ℝ (ν x) (X x)
          ∂V.generalizedBoundaryMeasure μ := by
  rw [(hν.2.2 X).2,
    hμ.integral_eq_meanCurvature_add_boundary (hν.2.2 X).1,
    generalizedBoundaryMeasure, Measure.restrict_restrict_of_subset (subset_refl _)]
  ring

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
