import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.ModelChange
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

def normalizedTotalVolume_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) : ℝ≥0∞ :=
  Integral.Measure.riemannianVolumeMeasure ThreeModel s.stage.Carrier s.normalizedMetric univ

def RicciEqualsMetricMultiple_S13 {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (c : ℝ) : Prop :=
  ∀ (p : M) (v w : TangentSpace ThreeModel p),
    ricciTensor g p v w = c * g.inner p v w

def HasNormalizedSeed_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) (p : s.stage.Carrier) (a v : ℝ) : Prop :=
  (∀ q ∈ riemannianBallOf s.normalizedMetric p a,
      DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelowAt s.normalizedMetric q (-(a ^ 2)⁻¹)) ∧
    ENNReal.ofReal (v * a ^ 3) ≤ ballVolume s.normalizedMetric p a

def NormalizedRicciDefect_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) (p : s.stage.Carrier) : ℝ :=
  sSup {r : ℝ | ∃ v w : TangentSpace ThreeModel p,
    s.normalizedMetric.inner p v v ≤ 1 ∧ s.normalizedMetric.inner p w w ≤ 1 ∧
      r = |2 * ricciTensor s.normalizedMetric p v w + s.normalizedMetric.inner p v w|}

structure LatePointSequence_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) where
  slices : ℕ → RegularSlice F.observation
  times_tendsto : Tendsto (fun j => (slices j).time) atTop atTop
  point : (j : ℕ) → (slices j).stage.Carrier

namespace LatePointSequence_S13
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

def subsequence (S : LatePointSequence_S13 F) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LatePointSequence_S13 F where
  slices j := S.slices (σ j)
  times_tendsto := S.times_tendsto.comp hσ.tendsto_atTop
  point j := S.point (σ j)

def pointedSeq (S : LatePointSequence_S13 F) :
    PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel) where
  obj j :=
    { M := (S.slices j).stage.Carrier
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := S.point j
      metric := (S.slices j).normalizedMetric }

end LatePointSequence_S13

def IsWThickSequence_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (S : LatePointSequence_S13 F) (w : ℝ) : Prop :=
  ∀ j, ∃ r : ℝ, 0 < r ∧
    curvatureRadius (S.slices j).normalizedMetric (S.point j) = ENNReal.ofReal r ∧
      ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (S.slices j).normalizedMetric (S.point j) r

def modelPointed_S13 (M : FiniteVolumeHyperbolicModel.{u}) :
    PointedRiemannianManifold.{u, 0, 0} (I := ThreeModel) where
  M := M.Carrier
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := M.basepoint
  metric := M.metric

def PointedSmoothConverges_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (S : LatePointSequence_S13 F)
    (M : FiniteVolumeHyperbolicModel.{u}) : Prop :=
  ∃ Φ : PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed_S13 M) id,
    ∃ C : MetricConvergenceData Φ,
      ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k

def IsActualWThickLimit_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (w : ℝ) (M : FiniteVolumeHyperbolicModel.{u}) : Prop :=
  ∃ S : LatePointSequence_S13 F, IsWThickSequence_S13 S w ∧ PointedSmoothConverges_S13 S M

def PointedModelsConverge_S13 (models : ℕ → FiniteVolumeHyperbolicModel.{u})
    (M : FiniteVolumeHyperbolicModel.{u}) : Prop :=
  ∃ Φ : PointedRiemannianConvergenceMaps
      (⟨fun j => modelPointed_S13 (models j)⟩ : PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel))
      (modelPointed_S13 M) id,
    ∃ C : MetricConvergenceData Φ,
      ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k

def EventuallyNegativeScalar_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : Prop :=
  ∃ B : ℝ, ∀ s : RegularSlice F.observation, B < s.time → Nonempty s.stage.Carrier →
    ∃ x : s.stage.Carrier, metricScalarAt s.metric x < 0

end DifferentialGeometry.RicciFlow.LongTime
