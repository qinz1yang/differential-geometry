module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

def spatialNeckBuffer (epsilon : ℝ) : TopologicalSpace.Opens SpatialNeckCylinder :=
  ⟨{x | -epsilon⁻¹ - 1 < x.2 ∧ x.2 < epsilon⁻¹ + 1},
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)⟩

def spatialNeckClosedCore (epsilon : ℝ) : Set (spatialNeckBuffer epsilon) :=
  {x | -epsilon⁻¹ ≤ x.1.2 ∧ x.1.2 ≤ epsilon⁻¹}

def spatialNeckCentralDomain (epsilon : ℝ) : Set (spatialNeckBuffer epsilon) :=
  {x | x.1.2 = 0}

def spatialNeckCentralPoint (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (y : SpatialNeckSphere) : spatialNeckBuffer epsilon :=
  ⟨(y, 0), by
    have hinv : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
    constructor <;> linarith⟩

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

def spatialNeckScale (h : SmoothRiemannianMetric I N) (p : N) : ℝ :=
  Real.sqrt 2 / Real.sqrt (metricScalarAt (I := I) h p)

structure SpatialNeckWitness (h : SmoothRiemannianMetric I N)
    (yStar : SpatialNeckSphere) (p : N) (epsilon : ℝ) where
  dimension_three : Module.finrank ℝ E = 3
  complete : RiemannianMetricComplete (I := I) h
  epsilon_pos : 0 < epsilon
  scalar_pos : 0 < metricScalarAt (I := I) h p
  embedding : C(spatialNeckBuffer epsilon, N)
  smooth_embedding : IsSmoothEmbedding SpatialNeckCylinderModel I ∞ embedding
  marked : embedding (spatialNeckCentralPoint epsilon epsilon_pos yStar) = p
  normalizedMetric :
    SmoothRiemannianMetric SpatialNeckCylinderModel (spatialNeckBuffer epsilon)
  normalized_inner : ∀ (x : spatialNeckBuffer epsilon)
      (V W : TangentSpace SpatialNeckCylinderModel x),
    normalizedMetric.inner x V W = ((spatialNeckScale h p) ^ 2)⁻¹ *
      h.inner (embedding x)
        (mfderiv SpatialNeckCylinderModel I embedding x V)
        (mfderiv SpatialNeckCylinderModel I embedding x W)
  closeness : metricDerivNormSupOn (I := SpatialNeckCylinderModel)
    (spatialNeckClosedCore epsilon) (Nat.ceil epsilon⁻¹) normalizedMetric
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon))
    (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) < epsilon

def IsSpatialNeckCenter (h : SmoothRiemannianMetric I N)
    (yStar : SpatialNeckSphere) (p : N) (epsilon : ℝ) : Prop :=
  Nonempty (SpatialNeckWitness h yStar p epsilon)

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

def image : Set N := Set.range W.embedding

def core : Set N := W.embedding '' spatialNeckClosedCore epsilon

def centralSphere : Set N := W.embedding '' spatialNeckCentralDomain epsilon

def centralMap (y : SpatialNeckSphere) : N :=
  W.embedding (spatialNeckCentralPoint epsilon W.epsilon_pos y)

end SpatialNeckWitness

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

instance instSigmaCompactSpaceSpatialNeckBuffer (epsilon : ℝ) :
    SigmaCompactSpace (spatialNeckBuffer epsilon) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (_root_.DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen SpatialNeckCylinderModel
      (spatialNeckBuffer epsilon).isOpen)

end DifferentialGeometry.Geometry.Neck

end
