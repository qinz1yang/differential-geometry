import DifferentialGeometry.Geometry.Neck.SpatialNeckMetricControl
import DifferentialGeometry.Geometry.Metric.Product.UnitCylinderLength
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Geometry.Neck.CurveLength

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private local instance neckLengthSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance neckLengthC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

private theorem neck_speed_bilipschitz (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x : spatialNeckBuffer epsilon) (hx : x ∈ spatialNeckClosedCore epsilon)
    (v : TangentSpace SpatialNeckCylinderModel x) :
    let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
    (11 / 12 * spatialNeckScale h p) * Real.sqrt (gRef.inner x v v) ≤
        Real.sqrt (h.inner (W.embedding x)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)) ∧
      Real.sqrt (h.inner (W.embedding x)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)
          (mfderiv SpatialNeckCylinderModel I W.embedding x v)) ≤
        (13 / 12 * spatialNeckScale h p) * Real.sqrt (gRef.inner x v v) := by
  exact DifferentialGeometry.Geometry.spatialNeck_speed_bilipschitz W hsmall x hx v

theorem pathELength_bilipschitz (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {γ : ℝ → spatialNeckBuffer epsilon} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b))
    (hcore : ∀ t ∈ Icc a b, γ t ∈ spatialNeckClosedCore epsilon) :
    let gRef := unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p) *
        metricPathELength (I := SpatialNeckCylinderModel) gRef γ a b ≤
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) a b ∧
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) a b ≤
        ENNReal.ofReal (13 / 12 * spatialNeckScale h p) *
          metricPathELength (I := SpatialNeckCylinderModel) gRef γ a b := by
  exact DifferentialGeometry.Geometry.spatialNeck_pathLength_bilipschitz W hsmall hγ hcore

theorem axial_displacement_le_pathELength (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    {γ : ℝ → spatialNeckBuffer epsilon} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 γ (Icc a b))
    (hcore : ∀ t ∈ Icc a b, γ t ∈ spatialNeckClosedCore epsilon) :
    ENNReal.ofReal (11 / 12 * spatialNeckScale h p * |(γ b).val.2 - (γ a).val.2|) ≤
      metricPathELength (I := I) h ((W.embedding : spatialNeckBuffer epsilon → N) ∘ γ) a b := by
  exact DifferentialGeometry.Geometry.spatialNeck_axial_displacement_le_pathELength W hsmall hab hγ hcore

end SpatialNeckWitness

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
