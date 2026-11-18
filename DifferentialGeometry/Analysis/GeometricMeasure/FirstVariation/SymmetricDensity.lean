/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace MeasureTheory

theorem hasBesicovitchCovering_subtype {E : Type*} [MetricSpace E]
    [HasBesicovitchCovering E] (U : Set E) : HasBesicovitchCovering U := by
  obtain ⟨k, τ, hτ, hcfg⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  refine ⟨k, τ, hτ, ⟨fun a ↦ ?_⟩⟩
  let b : Besicovitch.SatelliteConfig E k τ :=
    { c := fun i ↦ (a.c i).1
      r := a.r
      rpos := a.rpos
      h := a.h
      hlast := a.hlast
      inter := a.inter }
  exact hcfg.false b

end MeasureTheory

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

def firstVariationDensity (V : Varifold n U)
    (μ : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  relativeUpperDensity μ V.weight x

theorem ae_tendsto_firstVariationDensity_of_domainMeasure
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂V.weight,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
        V.weight (closedBall x r)) (𝓝[>] (0 : ℝ))
        (𝓝 ((μ.map Subtype.val).rnDeriv V.weight x)) := by
  let : HasBesicovitchCovering U := MeasureTheory.hasBesicovitchCovering_subtype U
  let : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  have hemb := MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet
  have hRN := hemb.rnDeriv_map μ V.domainWeight
  rw [V.map_domainWeight] at hRN
  have hball (ν : Measure U) (x : U) (r : ℝ) :
      ν.map Subtype.val (closedBall (x : EuclideanSpace ℝ (Fin N)) r) = ν (closedBall x r) := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_closedBall]
    rfl
  have hlocal : ∀ᵐ (x : U) ∂V.domainWeight,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val)
        (closedBall (x : EuclideanSpace ℝ (Fin N)) r) /
        V.weight (closedBall (x : EuclideanSpace ℝ (Fin N)) r)) (𝓝[>] (0 : ℝ))
        (𝓝 ((μ.map Subtype.val).rnDeriv V.weight x)) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ V.domainWeight, hRN] with x hx hRNx
    rw [hRNx]
    simpa only [← V.map_domainWeight, hball] using hx
  have h : ∀ᵐ x ∂V.domainWeight.map Subtype.val,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
        V.weight (closedBall x r)) (𝓝[>] (0 : ℝ))
        (𝓝 ((μ.map Subtype.val).rnDeriv V.weight x)) := hemb.ae_map_iff.mpr hlocal
  rwa [V.map_domainWeight] at h

theorem firstVariationDensity_ae_eq_rnDeriv
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    V.firstVariationDensity (μ.map Subtype.val) =ᵐ[V.weight]
      (μ.map Subtype.val).rnDeriv V.weight := by
  filter_upwards [V.ae_tendsto_firstVariationDensity_of_domainMeasure μ] with x hx
  change limsup (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
    V.weight (closedBall x r)) (𝓝[>] (0 : ℝ)) = _
  exact hx.limsup_eq

theorem ae_tendsto_firstVariationDensity
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂V.weight,
      Tendsto (fun r : ℝ ↦ (μ.map Subtype.val) (closedBall x r) /
        V.weight (closedBall x r)) (𝓝[>] (0 : ℝ))
        (𝓝 (V.firstVariationDensity (μ.map Subtype.val) x)) := by
  filter_upwards [V.ae_tendsto_firstVariationDensity_of_domainMeasure μ,
    V.firstVariationDensity_ae_eq_rnDeriv μ] with x hx he
  rwa [he]

theorem firstVariationDensity_ne_top_ae
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂V.weight, V.firstVariationDensity (μ.map Subtype.val) x ≠ ∞ := by
  let : SigmaFinite (μ.map (Subtype.val : U → EuclideanSpace ℝ (Fin N))) :=
    (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map
  filter_upwards [V.firstVariationDensity_ae_eq_rnDeriv μ,
    Measure.rnDeriv_ne_top (μ.map Subtype.val) V.weight] with x hx hfin
  rwa [hx]

theorem aemeasurable_firstVariationDensity
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    AEMeasurable (V.firstVariationDensity (μ.map Subtype.val)) V.weight :=
  (Measure.measurable_rnDeriv _ _).aemeasurable.congr
    (V.firstVariationDensity_ae_eq_rnDeriv μ).symm

theorem weight_firstVariationDensity_eq_top
    (V : Varifold n U) (μ : Measure U) [IsLocallyFiniteMeasure μ] :
    V.weight {x | V.firstVariationDensity (μ.map Subtype.val) x = ∞} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact V.firstVariationDensity_ne_top_ae μ

end
end Varifold
end DifferentialGeometry.Analysis.GeometricMeasure

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} {V : Varifold n U}
  {μ : Measure (EuclideanSpace ℝ (Fin N))}

theorem isFirstVariationMeasure.map_comap_eq
    (hμ : V.isFirstVariationMeasure μ) :
    (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))).map Subtype.val = μ := by
  rw [map_comap_subtype_coe V.isOpen_domain.measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact hμ.2.1

theorem isFirstVariationMeasure.finite_on_compact
    (hμ : V.isFirstVariationMeasure μ) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hKU : K ⊆ U) : μ K ≠ ∞ := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  rw [← hμ.map_comap_eq,
    Measure.map_apply measurable_subtype_coe hK.measurableSet]
  apply IsCompact.measure_ne_top
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' hK
  simpa using hKU

theorem isFirstVariationMeasure.regular_comap
    (hμ : V.isFirstVariationMeasure μ) :
    Measure.Regular (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := by
  let : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  infer_instance

theorem isFirstVariationMeasure.sigmaFinite
    (hμ : V.isFirstVariationMeasure μ) : SigmaFinite μ := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  rw [← hμ.map_comap_eq]
  exact (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map

theorem isFirstVariationMeasure.hasLocallyBoundedFirstVariation
    (hμ : V.isFirstVariationMeasure μ) : V.hasLocallyBoundedFirstVariation := by
  intro W hW hWU
  rw [← hμ.2.2 W hW hWU]
  exact ne_top_of_le_ne_top (hμ.finite_on_compact hWU.1 hWU.2) (measure_mono subset_closure)

theorem isFirstVariationMeasure.density_spec
    (hμ : V.isFirstVariationMeasure μ) :
    AEMeasurable (V.firstVariationDensity μ) V.weight ∧
      ∀ᵐ x ∂V.weight,
        Tendsto (fun r : ℝ ↦ μ (closedBall x r) / V.weight (closedBall x r))
          (𝓝[>] (0 : ℝ)) (𝓝 (V.firstVariationDensity μ x)) ∧
        V.firstVariationDensity μ x ≠ ∞ := by
  let : IsLocallyFiniteMeasure (μ.comap (Subtype.val : U → EuclideanSpace ℝ (Fin N))) := hμ.1
  have hm := V.aemeasurable_firstVariationDensity (μ.comap Subtype.val)
  have ht := V.ae_tendsto_firstVariationDensity (μ.comap Subtype.val)
  have hf := V.firstVariationDensity_ne_top_ae (μ.comap Subtype.val)
  rw [hμ.map_comap_eq] at hm ht hf
  exact ⟨hm, ht.and hf⟩

end
end Varifold
end DifferentialGeometry.Analysis.GeometricMeasure
