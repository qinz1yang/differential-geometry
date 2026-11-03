module

public import DifferentialGeometry.Topology.Morse.EuclideanModel

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem euclideanModelMorseModelCompat (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (𝓘(ℝ, MorseModel n)) ((morseModelEuclideanModelEquiv n).symm y) =
      (morseModelEuclideanModelEquiv n).symm ((𝓡 n) y) := rfl

@[instance_reducible]
noncomputable def euclideanModelMorseModelChartedSpace (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ChartedSpace (MorseModel n) M :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := M)
    (morseModelEuclideanModelEquiv n).symm.toHomeomorph

theorem isManifold_euclideanModelMorseModel {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    letI := euclideanModelMorseModelChartedSpace n M
    IsManifold (𝓘(ℝ, MorseModel n)) ∞ M :=
  DifferentialGeometry.Manifold.isManifold_transHomeomorph (M := M)
    (𝓡 n) (𝓘(ℝ, MorseModel n)) (morseModelEuclideanModelEquiv n).symm.toHomeomorph
    (morseModelEuclideanModelEquiv n).symm (euclideanModelMorseModelCompat n)

noncomputable def euclideanModelMorseModelDiffeomorph {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    letI := euclideanModelMorseModelChartedSpace n M
    M ≃ₘ⟮𝓘(ℝ, MorseModel n), 𝓡 n⟯ M := by
  letI := euclideanModelMorseModelChartedSpace n M
  refine ⟨Equiv.refl M, ?_, ?_⟩
  · change ContMDiff (𝓘(ℝ, MorseModel n)) (𝓡 n) ∞ (id : M → M)
    exact (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_iff
      (𝓡 n) (𝓘(ℝ, MorseModel n)) (morseModelEuclideanModelEquiv n).symm.toHomeomorph
      (morseModelEuclideanModelEquiv n).symm (euclideanModelMorseModelCompat n)
      (I₀ := 𝓘(ℝ, MorseModel n)) (f := id)).mp contMDiff_id
  · change ContMDiff (𝓡 n) (𝓘(ℝ, MorseModel n)) ∞ (id : M → M)
    exact (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_iff
      (𝓡 n) (𝓘(ℝ, MorseModel n)) (morseModelEuclideanModelEquiv n).symm.toHomeomorph
      (morseModelEuclideanModelEquiv n).symm (euclideanModelMorseModelCompat n)
      (I₀ := 𝓡 n) (f := id)).mpr contMDiff_id

theorem euclideanModelMorseModelDiffeomorph_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    letI := euclideanModelMorseModelChartedSpace n M
    (euclideanModelMorseModelDiffeomorph (n := n) (M := M) : M → M) x = x := rfl

end DifferentialGeometry.Topology.Morse
