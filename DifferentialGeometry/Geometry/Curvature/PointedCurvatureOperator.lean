module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone
public import DifferentialGeometry.Geometry.Curvature.Convergence.OperatorCone
public import DifferentialGeometry.Geometry.Curvature.PointedSectionalCurvature

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle _root_.Manifold Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}

attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorLimitTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorLimitCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorLimitSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorLimitT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorLimitSigma
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorApproxTopology
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorApproxCharted
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorApproxSmooth
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorApproxT2
attribute [local instance] DifferentialGeometry.Geometry.Curvature.pointedOperatorApproxSigma

theorem curvatureOperator_nonnegative_of_canonical_metricCGConvergence
    (C : MetricConvergenceData (I := I) Phi)
    (hdomain : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k)
    (hoperator : ∀ K : Set L.M, IsCompact K →
      ∀ᶠ k in atTop, ∀ y ∈ K, y ∈ Phi.source k →
        metricAlgebraicCurvatureTensorAt (I := I)
            (X.obj (subseq k)).metric (Phi.map k y) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I)) :
    ∀ x : L.M, metricAlgebraicCurvatureTensorAt (I := I) L.metric x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  have hD : C.domain = CanonicalMetricCompactness.canonicalSourceData Phi := funext hdomain
  have hc : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn (I := I) Phi
        (CanonicalMetricCompactness.canonicalSourceData Phi) K 2 := by
    intro K hK
    have ht := C.converges K hK 2
    rw [hD] at ht
    exact ht
  exact DifferentialGeometry.Geometry.Curvature.curvatureOperator_nonnegative_of_pointed_canonical_convergence hc hoperator

end DifferentialGeometry.Geometry.Curvature

end
