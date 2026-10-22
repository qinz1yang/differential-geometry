import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.ThickLimitInterface
import DifferentialGeometry.Topology.Manifold.ULift
import DifferentialGeometry.Geometry.Metric.Euclidean

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.LongTime Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

structure ActualUnscathedParabolicLimit_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace ThreeSpace Carrier]
  [smooth : IsManifold ThreeModel ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [sigmaCompact : SigmaCompactSpace Carrier]
  basepoint : Carrier
  timeInterval : Set ℝ
  interval_open : IsOpen timeInterval
  interval_pos : timeInterval ⊆ Ioi 0
  metric : ℝ → SmoothRiemannianMetric ThreeModel Carrier
  flow : ∀ s ∈ timeInterval, ∀ (x : Carrier) (v w : TangentSpace ThreeModel x),
    HasDerivAt (fun τ => (metric τ).inner x v w) (-2 * ricciTensor (metric s) x v w) s
  times : ℕ → ℝ
  times_pos : ∀ j, 0 < times j
  times_tendsto : Tendsto times atTop atTop
  slice : ℕ → ∀ s ∈ timeInterval, RegularSlice F.observation
  slice_time : ∀ j s (hs : s ∈ timeInterval), (slice j s hs).time = times j * s
  point : ∀ j, ∀ s (hs : s ∈ timeInterval), (slice j s hs).stage.Carrier
  converges : ∀ s (hs : s ∈ timeInterval),
    ∃ Φ : PointedRiemannianConvergenceMaps
        (⟨fun j =>
          { M := (slice j s hs).stage.Carrier
            topology := inferInstance
            charted := inferInstance
            smooth := inferInstance
            sigmaCompact := inferInstance
            t2 := inferInstance
            t2TangentBundle := inferInstance
            basepoint := point j s hs
            metric := scaleMetric (times j)⁻¹ (inv_pos.mpr (times_pos j))
              (slice j s hs).metric }⟩ : PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel))
        ({ M := Carrier
           topology := topology
           charted := charts
           smooth := smooth
           sigmaCompact := sigmaCompact
           t2 := hausdorff
           t2TangentBundle := inferInstance
           basepoint := basepoint
           metric := metric s } : PointedRiemannianManifold.{u, 0, 0} (I := ThreeModel)) id,
      ∃ C : MetricConvergenceData Φ,
        ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k

def ActualUnscathedParabolicLimit_S13.empty {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : ActualUnscathedParabolicLimit_S13 F :=
  letI : ChartedSpace ThreeSpace (ULift.{u} ThreeSpace) := uliftChartedSpace _ _
  haveI : IsManifold ThreeModel ∞ (ULift.{u} ThreeSpace) := isManifold_ulift _ _
  { Carrier := ULift.{u} ThreeSpace
    basepoint := ULift.up 0
    timeInterval := ∅
    interval_open := isOpen_empty
    interval_pos := empty_subset _
    metric := fun _ => Diffeomorph.pullbackMetricCross euclideanMetric
      (uliftDiffeomorph ThreeModel ThreeSpace).symm
    flow := fun s hs => absurd hs (notMem_empty s)
    times := fun j => (j : ℝ) + 1
    times_pos := fun j => by positivity
    times_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    slice := fun _ s hs => absurd hs (notMem_empty s)
    slice_time := fun _ s hs => absurd hs (notMem_empty s)
    point := fun _ s hs => absurd hs (notMem_empty s)
    converges := fun s hs => absurd hs (notMem_empty s) }

def NormalizedVolumeBounded_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ) : Prop :=
  ∃ V : ℝ, 0 < V ∧ ∀ s : RegularSlice F.observation, 1 ≤ s.time →
    normalizedTotalVolume_S13 s ≤ ENNReal.ofReal V

def VolumeDeficitHyperbolicLimit_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar_S13 F) : Prop :=
  ∀ Q : ActualUnscathedParabolicLimit_S13 F, ∀ s ∈ Q.timeInterval,
    letI : TopologicalSpace Q.Carrier := Q.topology
    letI : ChartedSpace ThreeSpace Q.Carrier := Q.charts
    letI : IsManifold ThreeModel ∞ Q.Carrier := Q.smooth
    letI : T2Space Q.Carrier := Q.hausdorff
    letI : SigmaCompactSpace Q.Carrier := Q.sigmaCompact
    RicciEqualsMetricMultiple_S13 (Q.metric s) (-(2 * s)⁻¹) ∧
      hasConstantSectionalCurvature (Q.metric s) (-(4 * s)⁻¹)

def SeedHyperbolicOnFixedBallsSeq_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar_S13 F) (S : LatePointSequence_S13 F)
    (a v L : ℝ) : Prop :=
  0 < a → 0 < v → 0 < L →
  (∀ j, HasNormalizedSeed_S13 (S.slices j) (S.point j) a v) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ q ∈ riemannianBallOf (S.slices j).normalizedMetric (S.point j) L,
        NormalizedRicciDefect_S13 (S.slices j) q < ε

def ThickSequenceHasHyperbolicSubsequence_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar_S13 F) (w : ℝ) : Prop :=
  0 < w → ∀ S : LatePointSequence_S13 F, IsWThickSequence_S13 S w →
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ M : FiniteVolumeHyperbolicModel.{u},
      PointedSmoothConverges_S13 (S.subsequence σ hσ) M

def ActualThickLimitsSequentiallyCompact_S13 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar_S13 F) (w : ℝ) : Prop :=
  0 < w → ∀ models : ℕ → FiniteVolumeHyperbolicModel.{u},
    (∀ j, IsActualWThickLimit_S13 F w (models j)) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : FiniteVolumeHyperbolicModel.{u},
      IsActualWThickLimit_S13 F w M ∧ PointedModelsConverge_S13 (fun j => models (σ j)) M

end DifferentialGeometry.RicciFlow.LongTime
