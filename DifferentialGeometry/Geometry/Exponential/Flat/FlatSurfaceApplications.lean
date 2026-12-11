module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Distortion
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceTopology
public import DifferentialGeometry.Geometry.Exponential.Flat.SegmentShift

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.Flat

open Connection Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem false_of_flat_surface_of_almost_isometry_on_ball (hdim : Module.finrank ℝ E = 2) [ConnectedSpace M]
    (o : DifferentialGeometry.ManifoldOrientation I M 2)
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (leviCivitaConnection (I := I) g) x X Y Z = 0)
    {z₀ : M} {q : M → ℝ} {δ : ℝ} (hq0 : q z₀ = 0) (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hδ : δ < 5 / 3) {γ : ℝ → M} (hγ0 : γ 0 = z₀)
    (hγ : ∀ t ∈ Icc 0 5, ∀ t' ∈ Icc 0 5, dist (γ t) (γ t') = |t - t'|) : False := by
  have h5 : (2 : ℝ) * (5 / 2) = 5 := by norm_num
  obtain ⟨τ, hτ0, hτs⟩ := flat_exists_isometryEquiv_shift_segment_dist (I := I) hdim o g hEnorm hR
    (s := 5 / 2) (by norm_num) (by rw [h5]; exact hγ)
  rw [h5] at hτs
  exact DifferentialGeometry.Geometry.Collapse.false_of_translation_of_lt hq0 hqnn hdist hδ hγ0 hγ
    τ (by rw [← hγ0]; exact hτ0) hτs

end DifferentialGeometry.Geometry.Exponential.Flat

namespace DifferentialGeometry.Geometry.Exponential.Flat

theorem translation_apply_eq_add_example (c : EuclideanSpace ℝ (Fin 2)) (hc : c ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) c) y =
      y + (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) c) 0 := by
  refine apply_eq_add_of_fixedPoint_free (by simp) _ ?_ ?_ y
  · have hL : (((AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) c).linearIsometryEquiv :
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = LinearMap.id := by
      ext v : 1
      simp [AffineIsometryEquiv.linearIsometryEquiv, AffineIsometryEquiv.constVAdd]
    rw [hL, LinearMap.det_id]
    exact one_pos
  · intro z hz
    apply hc
    simpa using hz

end DifferentialGeometry.Geometry.Exponential.Flat
