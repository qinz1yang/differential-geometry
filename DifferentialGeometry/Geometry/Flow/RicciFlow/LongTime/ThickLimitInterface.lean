module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

def RicciEqualsMetricMultiple {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (c : ℝ) : Prop :=
  ∀ (p : M) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p),
    ricciTensor g p v w = c * g.inner p v w

def HasNormalizedSeed {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) (p : s.stage.Carrier) (a v : ℝ) : Prop :=
  (∀ q ∈ riemannianBallOf s.normalizedMetric p a,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelowAt s.normalizedMetric q (-(a ^ 2)⁻¹)) ∧
    ENNReal.ofReal (v * a ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p a

def NormalizedRicciDefect {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) (p : s.stage.Carrier) : ℝ :=
  sSup {r : ℝ | ∃ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
    s.normalizedMetric.inner p v v ≤ 1 ∧ s.normalizedMetric.inner p w w ≤ 1 ∧
      r = |2 * ricciTensor s.normalizedMetric p v w + s.normalizedMetric.inner p v w|}

structure LatePointSequence {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) where
  slices : ℕ → RegularSlice F.observation
  times_tendsto : Tendsto (fun j => (slices j).time) atTop atTop
  point : (j : ℕ) → (slices j).stage.Carrier

namespace LatePointSequence
variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

def subsequence (S : LatePointSequence F) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LatePointSequence F where
  slices j := S.slices (σ j)
  times_tendsto := S.times_tendsto.comp hσ.tendsto_atTop
  point j := S.point (σ j)

def pointedSeq (S : LatePointSequence F) :
    PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) where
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

end LatePointSequence

def IsWThickSequence {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (S : LatePointSequence F) (w : ℝ) : Prop :=
  ∀ j, ∃ r : ℝ, 0 < r ∧
    CurvatureRadius.curvatureRadius (S.slices j).normalizedMetric (S.point j) = ENNReal.ofReal r ∧
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (S.slices j).normalizedMetric (S.point j) r

def modelPointed (M : FiniteVolumeHyperbolicModel.{u}) :
    PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) where
  M := M.Carrier
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := M.basepoint
  metric := M.metric

def PointedSmoothConverges {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (S : LatePointSequence F)
    (M : FiniteVolumeHyperbolicModel.{u}) : Prop :=
  ∃ Φ : Convergence.PointedRiemannianConvergenceMaps S.pointedSeq (modelPointed M) id,
    ∃ C : Convergence.MetricConvergenceData Φ,
      ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k

def IsWThickLimit {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (w : ℝ) (M : FiniteVolumeHyperbolicModel.{u}) : Prop :=
  ∃ S : LatePointSequence F, IsWThickSequence S w ∧ PointedSmoothConverges S M

def PointedModelsConverge (models : ℕ → FiniteVolumeHyperbolicModel.{u})
    (M : FiniteVolumeHyperbolicModel.{u}) : Prop :=
  ∃ Φ : Convergence.PointedRiemannianConvergenceMaps
      (⟨fun j => modelPointed (models j)⟩ : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel))
      (modelPointed M) id,
    ∃ C : Convergence.MetricConvergenceData Φ,
      ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k

def EventuallyNegativeScalar {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : Prop :=
  ∃ B : ℝ, ∀ s : RegularSlice F.observation, B < s.time → Nonempty s.stage.Carrier →
    ∃ x : s.stage.Carrier, metricScalarAt s.metric x < 0

end DifferentialGeometry.RicciFlow.LongTime
