module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.TameInterpolation

public section

noncomputable section
open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open _root_.DifferentialGeometry.Analysis.Spectral
open _root_.DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_secondOrderOperator_all_order_tame_ladder
    (g : SmoothRiemannianMetric I M) (a : ℕ)
    (ha : max 2 (Module.finrank ℝ E / 2 * 2 + 1) ≤ a)
    (K₂ : ℕ → ℝ) (hK₂ : ∀ i, 0 ≤ K₂ i)
    (k₂ : ℝ) (hk₂ : 0 ≤ k₂) :
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 3 →
      ∃ C : ℝ → ℕ → ℝ, (∀ R m, 0 ≤ C R m) ∧
        ∀ (T A : SmoothCcTensor g 0 2) (C₂ : SmoothCcTensor g 4 2) (R : ℝ),
          ‖smoothCcToTensorHs (I := I) (M := M) g ((a : ℝ) + 2) T‖ ≤ R →
          A = DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C₂
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 4 2 x (C₂.toSection x) ≤
              (k₂ * (δ / (1 - δ) ^ 2)) ^ 2) →
          (∀ i : ℕ,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C₂‖ ^ 2 ≤
              K₂ i * (1 + ∑ j ∈ Finset.range (i + 2),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2)) →
          ∀ m : ℕ,
            ‖smoothCcToTensorHs (I := I) (M := M) g (m : ℝ) A‖ ≤
              k₂ * (δ / (1 - δ) ^ 2) *
                  ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 2) T‖ +
                C R m *
                  ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℝ) + 1) T‖ := by
  classical
  intro δ hδ0 hδ3
  let η : ℝ := δ / (1 - δ) ^ 2
  have hη : 0 ≤ η := by
    dsimp only [η]
    exact div_nonneg hδ0 (sq_nonneg _)
  have heps : 0 ≤ k₂ * η := mul_nonneg hk₂ hη
  obtain ⟨Cop, hCop, hCop_spec⟩ :=
    exists_operatorFieldApplication_tame_bound (I := I) (M := M) g a ha
      (k₂ * η) heps K₂ hK₂
  refine ⟨fun R m => Cop m * (1 + max R 0), ?_, ?_⟩
  · intro R m
    exact mul_nonneg (hCop m) (by positivity)
  · intro T A C₂ R hball hA hsup hjets m
    have hmain := hCop_spec (le_max_right R 0) C₂ T
      (le_trans hball (le_max_left R 0)) hsup hjets m
    rw [hA]
    refine le_trans hmain ?_
    dsimp only [η]
    ring_nf
    exact le_rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
