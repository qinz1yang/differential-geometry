/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryRectifiability

@[expose] public section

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
