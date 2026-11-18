/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.LinearWeighted

@[expose] public section

open Function MeasureTheory Module Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

def fiber {E F : Type*} (A : Set E) (f : E → F) (y : F) :=
  {x : E // x ∈ A ∧ f x = y}

noncomputable def multiplicity {E F : Type*}
    (A : Set E) (f : E → F) (y : F) : ℝ≥0∞ :=
  ∑' _ : fiber A f y, 1

noncomputable def weightedFiberSum {E F : Type*}
    (A : Set E) (f : E → F) (w : E → ℝ≥0∞) (y : F) : ℝ≥0∞ :=
  ∑' x : fiber A f y, w x.1

theorem weightedFiberSum_one {E F : Type*}
    (A : Set E) (f : E → F) (y : F) :
    weightedFiberSum A f (fun _ ↦ 1) y = multiplicity A f y :=
  rfl

theorem multiplicity_eq_zero_of_not_mem_image {E F : Type*}
    {A : Set E} {f : E → F} {y : F} (hy : y ∉ f '' A) :
    multiplicity A f y = 0 := by
  let _ : IsEmpty (fiber A f y) :=
    ⟨fun x ↦ hy ⟨x.1, x.2.1, x.2.2⟩⟩
  simp [multiplicity]

theorem multiplicity_eq_one_of_injective {E F : Type*}
    {A : Set E} {f : E → F} (hf : Injective f) {x : E} (hx : x ∈ A) :
    multiplicity A f (f x) = 1 := by
  let x₀ : fiber A f (f x) := ⟨x, hx, rfl⟩
  let _ : Unique (fiber A f (f x)) := {
    default := x₀
    uniq z := Subtype.ext (hf z.2.2) }
  simp [multiplicity]

theorem weightedFiberSum_eq_of_injective {E F : Type*}
    {A : Set E} {f : E → F} (hf : Injective f) (w : E → ℝ≥0∞)
    {x : E} (hx : x ∈ A) :
    weightedFiberSum A f w (f x) = w x := by
  let x₀ : fiber A f (f x) := ⟨x, hx, rfl⟩
  let _ : Unique (fiber A f (f x)) := {
    default := x₀
    uniq z := Subtype.ext (hf z.2.2) }
  unfold weightedFiberSum
  calc
    (∑' z : fiber A f (f x), w z.1) = w (default : fiber A f (f x)).1 := by
      simp
    _ = w x₀.1 := congrArg (fun z : fiber A f (f x) ↦ w z.1) (Unique.uniq _ _)
    _ = w x := rfl

theorem weighted_linear_area_formula_fiber_sum
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hL : Injective L) {A : Set E} (hA : MeasurableSet A)
    (w : E → ℝ≥0∞) :
    ∫⁻ y in L '' A, weightedFiberSum A L w y ∂μHE[finrank ℝ E] =
      ENNReal.ofReal L.normDet * ∫⁻ x in A, w x ∂μHE[finrank ℝ E] := by
  rw [weighted_linear_area_formula L hL hA]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  exact weightedFiberSum_eq_of_injective hL w hx

end DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
