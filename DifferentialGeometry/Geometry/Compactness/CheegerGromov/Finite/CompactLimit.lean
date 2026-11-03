module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Globalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

universe u

theorem eventually_source_eq_univ_of_compactSpace
    {n K : ℕ} {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (X i)] [∀ i, T2Space (X i)]
    [∀ i, ConnectedSpace (X i)]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [CompactSpace N]
    [Nonempty N]
    (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N (X i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source) :
    ∀ᶠ i in atTop, (j i).source = univ ∧ (j i).target = univ := by
  filter_upwards [hexh univ isCompact_univ] with i hi
  have hsrc : (j i).source = univ := univ_subset_iff.mp hi
  refine ⟨hsrc, ?_⟩
  apply DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.partialDiffeomorph_target_eq_univ_of_compact_source
  · rw [hsrc]
    exact isCompact_univ
  · rw [hsrc]
    exact univ_nonempty

theorem eventually_nonempty_diffeomorph_of_compactSpace
    {n K : ℕ} {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (X i)] [∀ i, T2Space (X i)]
    [∀ i, ConnectedSpace (X i)]
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [CompactSpace N]
    [Nonempty N]
    (j : ∀ i, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N (X i) K)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source) :
    ∀ᶠ i in atTop, ∃ Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) N (X i) K, (Φ : N → X i) = j i := by
  filter_upwards [eventually_source_eq_univ_of_compactSpace j hexh] with i hi
  exact ⟨DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.globalDiffeomorphOfUniv
    (j i) hi.1 hi.2, rfl⟩

end DifferentialGeometry.CheegerGromovCompactness
