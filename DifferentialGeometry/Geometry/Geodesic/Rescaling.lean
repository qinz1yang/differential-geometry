import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology Bundle

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [m : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hM : CompleteSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

noncomputable def intrinsicGeodesicWithMetric (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (@dist M m.toDist a b))
    (x : M) (w : TangentSpace I x) (t : ℝ) : M :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    isContinuousRiemannianBundle_of_smoothRiemannianMetric g
  letI : IsRiemannianManifold I M :=
    ⟨fun a b => by
      change edist a b = riemannianEDistOf g a b
      rw [edist_dist, hmetric]⟩
  intrinsicGeodesic g (isMetricNorm_of_smoothRiemannianMetric g) x w t

theorem exists_unit_speed_geodesic (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (@dist M m.toDist a b))
    (x y : M) (hxy : x ≠ y) :
    ∃ w : TangentSpace I x, g.inner x w w = 1 ∧
      intrinsicGeodesicWithMetric g hmetric x w (@dist M m.toDist x y) = y := by
  classical
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : IsRiemannianManifold I M :=
    ⟨fun a b => by
      change edist a b = riemannianEDistOf g a b
      rw [edist_dist, hmetric]⟩
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  have hfin : riemannianEDist I x y ≠ ⊤ := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨v, hv, hlen⟩ :=
    minExp_of_ne_top g hEnorm x y hfin
  have hdlen : (riemannianEDist I x y).toReal = @dist M m.toDist x y := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  rw [hdlen] at hlen
  have hdpos : 0 < @dist M m.toDist x y := dist_pos.mpr hxy
  have hvv : g.inner x v v = (@dist M m.toDist x y) ^ 2 := by
    rw [← hlen, Real.sq_sqrt (gInner_self_nonneg g x v)]
  let w : TangentSpace I x := (@dist M m.toDist x y)⁻¹ • v
  have hw : g.inner x w w = 1 := by
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv]
    field_simp
  have hgeo : intrinsicGeodesic g hEnorm x w (@dist M m.toDist x y) = y := by
    rw [← intrinsicGeodesic_smul g hEnorm x w (@dist M m.toDist x y), smul_smul,
      mul_inv_cancel₀ hdpos.ne', one_smul]
    exact hv
  exact ⟨w, hw, hgeo⟩

end DifferentialGeometry.Geometry
