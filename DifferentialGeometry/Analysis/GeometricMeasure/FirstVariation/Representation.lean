/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.RieszRepresentation
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.DeformationIntegral

@[expose] public section
open Set Filter MeasureTheory Function
open scoped Topology ENNReal NNReal CompactlySupported BoundedContinuousFunction

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold
noncomputable section
variable {N n : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}

theorem hasDerivAt_mass_pushforward_eq_firstVariation (V : Varifold n U)
    (φ : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (K : Set (EuclideanSpace ℝ (Fin N)))
    (X : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ (Ioo (-1 : ℝ) 1 ×ˢ U))
    (hzero : ∀ x ∈ U, φ (0, x) = x)
    (hmaps : ∀ t ∈ Ioo (-1 : ℝ) 1,
      MapsTo (fun x ↦ φ (t, x)) U U ∧ InjOn (fun x ↦ φ (t, x)) U)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ U, x ∉ K → φ (t, x) = x)
    (hX : ∀ x ∈ U, HasDerivAt (fun t ↦ φ (t, x)) (X x) 0) :
    HasDerivAt
      (fun t : ℝ ↦ (V.pushforwardMeasure (fun x ↦ φ (t, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin N)))))).toReal)
      (V.firstVariation X) 0 :=
  V.hasDerivAt_mass_pushforward_of_velocity φ hφ hzero K hK hKU
    (fun t ht => (hmaps t ht).1) (fun t ht => (hmaps t ht).2) hfix X
    (fun x hx => (hX x hx).deriv)

theorem exists_polarField_firstVariation_eq_integral (V : Varifold n U)
    (hV : V.hasLocallyBoundedFirstVariation) :
    ∃ ν : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      Measurable ν ∧
      (∀ᵐ x ∂V.totalVariationMeasure hV, ‖ν x‖ = 1) ∧
      ∀ X : TestVectorField (E := EuclideanSpace ℝ (Fin N)) U,
        Integrable (fun x ↦ inner ℝ (ν x) (X x)) (V.totalVariationMeasure hV) ∧
        V.firstVariation X =
          -(∫ x, inner ℝ (ν x) (X x) ∂V.totalVariationMeasure hV) ∧
        Integrable (fun x ↦ (V.firstVariationDensity (V.totalVariationMeasure hV) x).toReal *
          inner ℝ (ν x) (X x)) V.weight ∧
        Integrable (fun x ↦ inner ℝ (ν x) (X x))
          (V.generalizedBoundaryMeasure (V.totalVariationMeasure hV)) ∧
        V.firstVariation X =
          -(∫ x, (V.firstVariationDensity (V.totalVariationMeasure hV) x).toReal *
            inner ℝ (ν x) (X x) ∂V.weight) -
            ∫ x in V.generalizedBoundarySet (V.totalVariationMeasure hV),
              inner ℝ (ν x) (X x)
              ∂V.generalizedBoundaryMeasure (V.totalVariationMeasure hV) := by
  refine ⟨V.polarField hV, V.measurable_polarField hV, V.ae_polarField_norm_one hV,
    fun X => ?_⟩
  obtain ⟨hint, hform⟩ := (V.isFirstVariationPolarRepresentation_polarField hV).2.2 X
  obtain ⟨hHint, hσint⟩ := V.totalVariationMeasure_integrable_meanCurvature_and_boundary hV X
  refine ⟨hint, hform, hHint, hσint, ?_⟩
  rw [V.firstVariation_eq_meanCurvature_add_boundary_of_locallyBounded hV X,
    generalizedBoundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl]

end
end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
