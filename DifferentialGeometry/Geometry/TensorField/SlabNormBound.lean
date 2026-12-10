module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricJointSmoothness
public import DifferentialGeometry.Geometry.TensorField.Estimates

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompactSpace M]

theorem exists_normSq_bound_on_slab_of_chart {a c : ℝ} {s : Nat} (g : Real → SmoothRiemannianMetric I M)
    (A : Real → (x : M) → TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Icc a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hA : ∀ (x₀ : M) (K : Fin s → Fin (Module.finrank Real E)) {t : Real}, t ∈ Set.Icc a c →
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          A p.1 p.2 (fun i : Fin s => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x₀ (K i) p.2))
        (Set.Icc a c ×ˢ (Set.univ : Set M)) (t, x₀)) :
    ∃ B : Real, 0 ≤ B ∧
      ∀ t ∈ Set.Icc a c, ∀ x : M, normSq0S (I := I) (g t) x s (A t x) ≤ B :=
  DifferentialGeometry.Geometry.exists_normSq_bound_on_slab (I := I) g A
    ((normSq0S_jointContMDiffOn (I := I) (g := g) (J := Set.Icc a c) (s := s) A hgram hA).continuousOn)

end DifferentialGeometry.Geometry
