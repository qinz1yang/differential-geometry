module

public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.TensorField.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem contMDiffWithinAt_metricNabla_chartBasisVec
    {s : ℕ}
    (g : Real → SmoothRiemannianMetric I M)
    (A : Real → Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    {J : Set Real}
    (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hA : ∀ (L : Fin s → Fin (Module.finrank Real E)) {t : Real}, t ∈ J →
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          A p.1 p.2
            (fun a : Fin s => chartBasisVecFiber (I := I) x₀ (L a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀))
    (K : Fin (s + 1) → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (g p.1) (A p.1) p.2
          (fun a : Fin (s + 1) =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) :=
  DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) g A x₀ hgram hA K ht

end DifferentialGeometry.Geometry
