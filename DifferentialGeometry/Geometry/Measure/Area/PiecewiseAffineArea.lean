/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Geometry.Measure.Area.Decomposition
import DifferentialGeometry.Geometry.Measure.Area.LocalReparametrization
import DifferentialGeometry.Geometry.Measure.Area.LocalBilipschitzArea
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Area.PiecewiseAffine

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

section Degenerate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end Degenerate

section Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

end Cells

section Degenerate2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

end Degenerate2

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

open scoped Classical in
theorem area_piecewise_affine_cells (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {V : ℂ → M} {C : ℝ≥0}
    (hV : ∀ x y, riemannianEDistOf g (V x) (V y) ≤ (C : ℝ≥0∞) * edist x y)
    {ι : Type*} [Fintype ι] {P : Set ℂ} (hP : volume P ≠ ⊤) (s : ι → Set ℂ)
    (hs : ∀ i, IsOpen (s i)) (hsP : ∀ i, s i ⊆ P)
    (hsdisj : Pairwise (fun i j => AEDisjoint volume (s i) (s j)))
    (hcover : (⋃ i, s i) =ᵐ[volume] P) {Λ : ℂ → ℂ}
    (A : ι → ℂ →L[ℝ] ℂ) (b : ι → ℂ) (hΛ : ∀ i, EqOn Λ (fun z => A i z + b i) (s i)) :
    IntegrableOn (riemannianAreaDensity g (V ∘ Λ)) P ∧
      riemannianArea g (V ∘ Λ) P =
        ∑ i with Function.Injective (A i), riemannianArea g V (Λ '' s i) := by
  exact riemannianArea_piecewise_affine_cells g hV hP s hs hsP hsdisj hcover A b hΛ

open scoped Classical in
theorem area_piecewise_affine_cells_multiplicity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {V : ℂ → M} {C : ℝ≥0}
    (hV : ∀ x y, riemannianEDistOf g (V x) (V y) ≤ (C : ℝ≥0∞) * edist x y)
    {ι : Type*} [Fintype ι] {P : Set ℂ} (hP : volume P ≠ ⊤) (s : ι → Set ℂ)
    (hs : ∀ i, IsOpen (s i)) (hsP : ∀ i, s i ⊆ P)
    (hsdisj : Pairwise (fun i j => AEDisjoint volume (s i) (s j)))
    (hcover : (⋃ i, s i) =ᵐ[volume] P) {Λ : ℂ → ℂ}
    (A : ι → ℂ →L[ℝ] ℂ) (b : ι → ℂ) (hΛ : ∀ i, EqOn Λ (fun z => A i z + b i) (s i))
    {κ : Type*} [Fintype κ] (τ : κ → Set ℂ) (σ : ι → κ)
    (hmatch : ∀ i, Function.Injective (A i) → Λ '' s i =ᵐ[volume] τ (σ i)) :
    riemannianArea g (V ∘ Λ) P =
      ∑ k, ((Finset.univ.filter fun i => Function.Injective (A i) ∧ σ i = k).card : ℝ) *
        riemannianArea g V (τ k) := by
  exact riemannianArea_piecewise_affine_cells_multiplicity g hV hP s hs hsP hsdisj hcover A b hΛ τ σ hmatch

end Assembly

end DifferentialGeometry.Geometry
