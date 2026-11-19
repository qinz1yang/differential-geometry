/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.RectifiableOfTangentMeasure
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.ApproximateTangent

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem withDensity_finite_null_tangent :
    ∀ (n N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N) → ℝ)
      (μ : Measure (EuclideanSpace ℝ (Fin N))), IsLocallyIntegrableMultiplicity n M θ →
      μ = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M).withDensity
        (fun z ↦ ENNReal.ofReal (θ z)) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K < ∞) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin N)), μ S = 0 ↔ μHE[n] (M ∩ S) = 0) ∧
      ∀ (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))),
        HasWeightedApproximateTangentSpaceAt n M θ x P →
        HasApproxTangentPlaneWithMultiplicity n μ x P (θ x) := by
  intro n N M θ μ hθ hμ
  obtain ⟨hM, hpos, hθmeas, hθint⟩ := hθ
  subst hμ
  have hw : AEMeasurable (fun z ↦ ENNReal.ofReal (θ z))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict M) :=
    hθmeas.ennreal_ofReal
  refine ⟨fun K hK ↦ ?_, fun S ↦ ?_, fun x P hP ↦ ?_⟩
  · rw [withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_comm]
    exact Integrable.lintegral_lt_top (hθint K hK)
  · have hset : {z | ENNReal.ofReal (θ z) ≠ 0} ∩ S ∩ M = M ∩ S := by
      ext z
      exact ⟨fun hz ↦ ⟨hz.2, hz.1.2⟩,
        fun hz ↦ ⟨⟨(ENNReal.ofReal_pos.2 (hpos z hz.1)).ne', hz.2⟩, hz.1⟩⟩
    rw [withDensity_apply_eq_zero' hw, Measure.restrict_apply₀' hM, hset]
  · refine ⟨hP.1, fun f ↦ (hP.2 f).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    have hdens : ∫ y, f (blowUp x r y) ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict
        M).withDensity (fun z ↦ ENNReal.ofReal (θ z)) =
        ∫ z in M, f (blowUp x r z) * θ z ∂μHE[n] := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hw
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem₀ hM] with z hz
      rw [ENNReal.toReal_ofReal (hpos z hz).le, smul_eq_mul, mul_comm]
    have hη : ∀ z, x + r • blowUp x r z = z := fun z ↦ by
      rw [blowUp, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    rw [hdens, AreaFormula.blowup_set_integral_image N n x r M
      (fun y ↦ f y * θ (x + r • y)) hr]
    simp only [hη]

theorem countablyRectifiable_iff_ae_hasWeightedApproximateTangentSpaceAt :
    ∀ (n ℓ : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), IsLocallyIntegrableMultiplicity n M θ →
      (CountablyRectifiable n M ↔
        ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
          ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
            HasWeightedApproximateTangentSpaceAt n M θ x P) := by
  intro n ℓ M θ hθ
  constructor
  · intro hrect
    have hθU : Varifold.isLocallyIntegrableMultiplicityOn n univ M θ :=
      ⟨subset_univ M, hθ.1, hθ.2.1, hθ.2.2.1, fun K hK _ ↦ hθ.2.2.2 K hK⟩
    exact (ae_restrict_iff'₀ hθ.1).mp
      (Varifold.ae_exists_hasWeightedApproximateTangentSpaceAt isOpen_univ hrect hθU)
  · intro hae
    obtain ⟨μ, hμ⟩ : ∃ μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ))),
        μ = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
          fun z ↦ ENNReal.ofReal (θ z) := ⟨_, rfl⟩
    obtain ⟨hfin, hnull, htan⟩ := withDensity_finite_null_tangent n (n + ℓ) M θ μ hθ hμ
    have hμae : ∀ᵐ x ∂μ, ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (c : ℝ), 0 < c ∧
        HasApproxTangentPlaneWithMultiplicity n μ x P c := by
      rw [ae_iff, hnull]
      refine measure_mono_null ?_ (ae_iff.1 hae)
      rintro x ⟨hxM, hx⟩ hxP
      obtain ⟨P, hP⟩ := hxP hxM
      exact hx ⟨P, θ x, hθ.2.1 x hxM, htan x P hP⟩
    obtain ⟨R, -, ⟨R₀, hR₀, F, hF, hRcover⟩, hRc⟩ :=
      exists_countablyRectifiable_carrier_of_ae_approxTangentPlane n ℓ μ hfin hμae
    refine ⟨(M ∩ Rᶜ) ∪ R₀, measure_union_null ((hnull Rᶜ).1 hRc) hR₀, F, hF, fun x hxM ↦ ?_⟩
    by_cases hxR : x ∈ R
    · rcases hRcover hxR with hx | hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · exact Or.inl (Or.inl ⟨hxM, hxR⟩)

theorem countablyRectifiable_iff_ae_hasApproximateTangentSpaceAt :
    ∀ (n ℓ : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), NullMeasurableSet M μHE[n] →
      (∀ K : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact K → μHE[n] (M ∩ K) < ∞) →
      (CountablyRectifiable n M ↔
        ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∈ M →
          ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
            HasApproximateTangentSpaceAt n M x P) := by
  intro n ℓ M hM hfin
  have hone : IsLocallyIntegrableMultiplicity n M fun _ : EuclideanSpace ℝ (Fin (n + ℓ)) ↦ (1 : ℝ) :=
    ⟨hM, fun _ _ ↦ one_pos, aemeasurable_const, fun K hK ↦ integrableOn_const (hfin K hK).ne⟩
  have hiff : ∀ (x : EuclideanSpace ℝ (Fin (n + ℓ))) (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))),
      HasWeightedApproximateTangentSpaceAt n M (fun _ ↦ (1 : ℝ)) x P ↔
        HasApproximateTangentSpaceAt n M x P := by
    intro x P
    simp only [HasWeightedApproximateTangentSpaceAt, HasApproximateTangentSpaceAt, mul_one,
      one_mul]
  simpa only [hiff] using
    countablyRectifiable_iff_ae_hasWeightedApproximateTangentSpaceAt n ℓ M (fun _ ↦ 1) hone

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
