/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.WeakLimits

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open CurrentOn

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

private theorem slicing_theorem :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
    (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) →
    ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
    ∃ S : ℝ → CurrentOn U m,
      (∀ t, CurrentOn.IsSlice T f t (S t)) ∧
      (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧
      (CurrentOn.IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), CurrentOn.IsIntegerMultiplicity (S t)) ∧
      ∀ W, IsOpen W → W ⊆ U →
      ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
      ∀ a b : ℝ, a < b →
        ∀ R : CurrentOn U (m + 1), CurrentOn.IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R →
          ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧
            ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W := by
  intro P m U hU T hT f L hf
  choose S hS using Slicing.exists_slice P m U hU T hT f L hf
  exact ⟨S, hS, fun t => Slicing.support_slice_subset P m U hU T f L hf t (S t) (hS t),
    fun hIM => by
      filter_upwards [Slicing.integer_multiplicity_ae P m U hU T hT f L hf hIM] with t ht
      exact ht (S t) (hS t),
    Slicing.mass_bound P m U hU T hT f L hf S hS⟩

theorem CurrentOn.IsIntegerMultiplicity.boundary :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
    CurrentOn.IsIntegerMultiplicity T → (∀ W, IsCompactlyContainedOpen W U → T.boundary.massOn W < ∞) →
    CurrentOn.IsIntegerMultiplicity T.boundary := by
  intro P m U hU T hT hbd
  refine CurrentOn.isIntegerMultiplicity_of_local P m U hU T.boundary fun x₀ hx₀ => ?_
  obtain ⟨r, hr, hrU, X, hXIM, hXmass, hXbd, hXT⟩ :=
    exists_local_finite_mass_extension slicing_theorem P m U hU T hT hbd x₀ hx₀
  have hXb : CurrentOn.IsIntegerMultiplicity X.boundary :=
    CurrentOn.IsIntegerMultiplicity.boundary_of_finite_mass deformation_of_finite_mass
      Integrality.isIntegerMultiplicity_of_weaklyConvergesOn_isIntegral P m X hXIM hXmass hXbd
  refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, hrU,
    X.boundary.restrictDomain (subset_univ U),
    Integrality.isIntegerMultiplicity_restrictDomain P m univ U (subset_univ U) hU X.boundary hXb,
    fun ω hω => ?_⟩
  have hdω : tsupport (extDeriv (ω : EuclideanForm (Eucl P) m)) ⊆ ball x₀ r :=
    (tsupport_extDeriv_subset _).trans hω
  calc T.boundary ω = T (extDerivTestOn U m ω) := CurrentOn.boundary_apply T ω
    _ = X (testFormInclusion (subset_univ U) (m + 1) (extDerivTestOn U m ω)) :=
        (hXT (extDerivTestOn U m ω) hdω).symm
    _ = X.boundary.restrictDomain (subset_univ U) ω := rfl

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Compactness

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

theorem federer_fleming_compactness :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : ℕ → CurrentOn U (m + 1),
    (∀ j, CurrentOn.IsIntegerMultiplicity (T j)) →
    (∀ W, IsCompactlyContainedOpen W U → (⨆ j, ((T j).massOn W + (T j).boundary.massOn W)) < ∞) →
    ∃ (φ : ℕ → ℕ) (T₀ : CurrentOn U (m + 1)), StrictMono φ ∧
      CurrentOn.IsIntegerMultiplicity T₀ ∧ WeaklyConvergesOn (fun j => T (φ j)) T₀ := by
  intro P m U hU T hT hB
  obtain ⟨φ, T₀, hφ, hconv, -⟩ := compactness_under_mass_bounds P (m + 1) U hU T
    fun W hW => (hB W hW).trans_le' (iSup_mono fun j => le_self_add)
  have hI : ∀ j, CurrentOn.IsIntegral (T j) := fun j =>
    ⟨hT j, CurrentOn.IsIntegerMultiplicity.boundary P m U hU (T j) (hT j) fun W hW =>
      (hB W hW).trans_le' (le_add_self.trans
        (le_iSup (fun j => (T j).massOn W + (T j).boundary.massOn W) j))⟩
  exact ⟨φ, T₀, hφ, Integrality.isIntegerMultiplicity_of_weaklyConvergesOn_isIntegral P m U hU (fun j => T (φ j)) T₀
    (fun j => hI (φ j))
    (fun W hW => (hB W hW).trans_le'
      (iSup_comp_le (fun j => (T j).massOn W + (T j).boundary.massOn W) φ))
    hconv, hconv⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Compactness

end
