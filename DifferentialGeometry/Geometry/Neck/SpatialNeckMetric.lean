module

public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Geometry.Metric.Construction.Immersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

def spatialNeckNormalizedMetric (h : SmoothRiemannianMetric I N) (p : N)
    (hscalar : 0 < metricScalarAt (I := I) h p) {epsilon : ℝ}
    {Phi : C(SpatialNeck.spatialNeckBuffer epsilon, N)}
    (hPhi : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I ∞ Phi) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (SpatialNeck.spatialNeckBuffer epsilon) :=
  scaleMetric ((SpatialNeck.spatialNeckScale h p) ^ 2)⁻¹
    (inv_pos.mpr (pow_pos (spatialNeckScale_pos h p hscalar) 2))
    (Geometry.Metric.immersionInducedMetric h hPhi.isImmersion)

omit [T2Space N] [SigmaCompactSpace N] in
theorem spatialNeckNormalizedMetric_inner (h : SmoothRiemannianMetric I N) (p : N)
    (hscalar : 0 < metricScalarAt (I := I) h p) {epsilon : ℝ}
    {Phi : C(SpatialNeck.spatialNeckBuffer epsilon, N)}
    (hPhi : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I ∞ Phi)
    (x : SpatialNeck.spatialNeckBuffer epsilon) (V W : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (spatialNeckNormalizedMetric h p hscalar hPhi).inner x V W =
      ((SpatialNeck.spatialNeckScale h p) ^ 2)⁻¹ * h.inner (Phi x)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I Phi x V)
        (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I Phi x W) := by
  rw [spatialNeckNormalizedMetric, scaleMetric_inner, Geometry.Metric.immersionInducedMetric_inner]

theorem SpatialNeck.SpatialNeckWitness.normalizedMetric_eq_canonical
    {h : SmoothRiemannianMetric I N} {yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere}
    {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon) :
    W.normalizedMetric =
      spatialNeckNormalizedMetric h p W.scalar_pos W.smooth_embedding :=
  (W.normalizedMetric_unique _
    (spatialNeckNormalizedMetric_inner h p W.scalar_pos W.smooth_embedding)).symm

def SpatialNeck.SpatialNeckWitness.ofEmbedding (h : SmoothRiemannianMetric I N)
    (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (p : N) (epsilon : ℝ)
    (hdimension : Module.finrank ℝ E = 3)
    (hcomplete : RiemannianMetricComplete (I := I) h)
    (hepsilon : 0 < epsilon) (hscalar : 0 < metricScalarAt (I := I) h p)
    (Phi : C(spatialNeckBuffer epsilon, N))
    (hPhi : IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel I ∞ Phi)
    (hmarked : Phi (spatialNeckCentralPoint epsilon hepsilon yStar) = p)
    (hclose : metricDerivNormSupOn (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (spatialNeckClosedCore epsilon) (Nat.ceil epsilon⁻¹)
      (spatialNeckNormalizedMetric h p hscalar hPhi)
      (DifferentialGeometry.Geometry.Metric.Product.unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
      (DifferentialGeometry.Geometry.Metric.Product.unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) < epsilon) :
    SpatialNeckWitness h yStar p epsilon where
  dimension_three := hdimension
  complete := hcomplete
  epsilon_pos := hepsilon
  scalar_pos := hscalar
  embedding := Phi
  smooth_embedding := hPhi
  marked := hmarked
  normalizedMetric := spatialNeckNormalizedMetric h p hscalar hPhi
  normalized_inner := spatialNeckNormalizedMetric_inner h p hscalar hPhi
  closeness := hclose

end DifferentialGeometry.Geometry.Neck

end
