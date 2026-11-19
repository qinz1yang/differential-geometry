/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.Rectifiability
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Semicontinuity
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.RadonConvergence

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Compactness

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

theorem exists_radonConverges_rectifiable_of_uniform_mass :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Vj : ℕ → Varifold n U)
      (A : ℕ → Set (EuclideanSpace ℝ (Fin N))) (hVj : ∀ j, (Vj j).hasLocallyBoundedFirstVariation),
      n ≤ N →
      (∀ W, isRelCompactOpenIn W U →
        ⨆ j, ((Vj j).weight W + (Vj j).totalVariationMeasure (hVj j) W) ≠ ∞) →
      (∀ j, ∀ x ∈ U \ A j, ∃ θ : ℝ≥0∞,
        HasDimensionalDensityAt (Vj j).weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ∧
          1 ≤ θ) →
      (∀ W, isRelCompactOpenIn W U → Tendsto (fun j ↦ (Vj j).weight (A j ∩ W)) atTop (𝓝 0)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : Varifold n U,
        radonConverges (fun j ↦ Vj (φ j)) V ∧ V.isRectifiable ∧
        ∃ hV : V.hasLocallyBoundedFirstVariation,
          (∀ᵐ x ∂V.weight, ∃ θ : ℝ≥0∞,
            HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x θ ∧
              1 ≤ θ) ∧
          ∀ W, isRelCompactOpenIn W U →
            V.totalVariationMeasure hV W ≤
              liminf (fun j ↦ (Vj (φ j)).totalVariationMeasure (hVj (φ j)) W) atTop := by
  intro N n U Vj A hVj hnN hbound hdens hA
  have hU : IsOpen U := (Vj 0).isOpen_domain
  have hmass : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ U →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j, (Vj j).massOn K ≤ C := by
    intro K hK hKU
    obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    refine ⟨_, hbound W ⟨hWo, hWc, hWU⟩, fun j ↦ ?_⟩
    exact (measure_mono hKW).trans (le_self_add.trans (le_iSup
      (fun j ↦ (Vj j).weight W + (Vj j).totalVariationMeasure (hVj j) W) j))
  obtain ⟨φ, hφ, V, hRC⟩ := exists_radonConverges_of_uniform_mass hU Vj hmass
  have hliminf : ∀ W, isRelCompactOpenIn W U →
      liminf (fun j ↦ (Vj (φ j)).totalVariationMeasure (hVj (φ j)) W) atTop ≠ ∞ := fun W hW ↦
    ne_top_of_le_ne_top (hbound W hW) (liminf_le_of_frequently_le' (Frequently.of_forall
      fun j ↦ le_add_self.trans (le_iSup
        (fun j ↦ (Vj j).weight W + (Vj j).totalVariationMeasure (hVj j) W) (φ j))))
  obtain ⟨hVbv, hVvar, hVdens⟩ :=
    Density.density_semicontinuity N n U (fun j ↦ Vj (φ j)) V (fun j ↦ A (φ j)) hRC
      (fun j ↦ hVj (φ j)) hliminf (fun j ↦ hdens (φ j))
      (fun W hW ↦ (hA W hW).comp hφ.tendsto_atTop)
  have hrect : V.isRectifiable :=
    (Allard.isRectifiable_and_ae_hasTangentPlane_of_density_pos N n U V hnN hVbv
      (hVdens.mono fun _ ⟨θ, hθ, hθ1⟩ ↦ ⟨θ, hθ, zero_lt_one.trans_le hθ1⟩)).1
  exact ⟨φ, hφ, V, hRC, hrect, hVbv, hVdens, hVvar hVbv⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Compactness
