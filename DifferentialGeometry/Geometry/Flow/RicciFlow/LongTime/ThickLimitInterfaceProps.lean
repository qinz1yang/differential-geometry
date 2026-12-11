module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NormalizedTotalVolume

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

structure UnscathedParabolicLimit {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Carrier]
  [smooth : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [sigmaCompact : SigmaCompactSpace Carrier]
  basepoint : Carrier
  timeInterval : Set ℝ
  interval_open : IsOpen timeInterval
  interval_pos : timeInterval ⊆ Ioi 0
  metric : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Carrier
  flow : ∀ s ∈ timeInterval, ∀ (x : Carrier) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
    HasDerivAt (fun τ => (metric τ).inner x v w) (-2 * ricciTensor (metric s) x v w) s
  times : ℕ → ℝ
  times_pos : ∀ j, 0 < times j
  times_tendsto : Tendsto times atTop atTop
  slice : ℕ → ∀ s ∈ timeInterval, RegularSlice F.observation
  slice_time : ∀ j s (hs : s ∈ timeInterval), (slice j s hs).time = times j * s
  point : ∀ j, ∀ s (hs : s ∈ timeInterval), (slice j s hs).stage.Carrier
  converges : ∀ s (hs : s ∈ timeInterval),
    ∃ Φ : Convergence.PointedRiemannianConvergenceMaps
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
              (slice j s hs).metric }⟩ : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel))
        ({ M := Carrier
           topology := topology
           charted := charts
           smooth := smooth
           sigmaCompact := sigmaCompact
           t2 := hausdorff
           t2TangentBundle := inferInstance
           basepoint := basepoint
           metric := metric s } : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)) id,
      ∃ C : Convergence.MetricConvergenceData Φ,
        ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k

def UnscathedParabolicLimit.empty {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) : UnscathedParabolicLimit F :=
  letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := uliftChartedSpace _ _
  haveI : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := isManifold_ulift _ _
  { Carrier := ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
    basepoint := ULift.up 0
    timeInterval := ∅
    interval_open := isOpen_empty
    interval_pos := empty_subset _
    metric := fun _ => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross euclideanMetric
      (uliftDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).symm
    flow := fun s hs => absurd hs (notMem_empty s)
    times := fun j => (j : ℝ) + 1
    times_pos := fun j => by positivity
    times_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    slice := fun _ s hs => absurd hs (notMem_empty s)
    slice_time := fun _ s hs => absurd hs (notMem_empty s)
    point := fun _ s hs => absurd hs (notMem_empty s)
    converges := fun s hs => absurd hs (notMem_empty s) }

def NormalizedVolumeBounded {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ) : Prop :=
  ∃ V : ℝ, 0 < V ∧ ∀ s : RegularSlice F.observation, 1 ≤ s.time →
    normalizedTotalVolume s ≤ ENNReal.ofReal V

def VolumeDeficitHyperbolicLimit {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar F) : Prop :=
  ∀ Q : UnscathedParabolicLimit F, ∀ s ∈ Q.timeInterval,
    letI : TopologicalSpace Q.Carrier := Q.topology
    letI : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q.Carrier := Q.charts
    letI : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Q.Carrier := Q.smooth
    letI : T2Space Q.Carrier := Q.hausdorff
    letI : SigmaCompactSpace Q.Carrier := Q.sigmaCompact
    RicciEqualsMetricMultiple (Q.metric s) (-(2 * s)⁻¹) ∧
      hasConstantSectionalCurvature (Q.metric s) (-(4 * s)⁻¹)

def SeedHyperbolicOnFixedBallsSeq {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar F) (S : LatePointSequence F)
    (a v L : ℝ) : Prop :=
  0 < a → 0 < v → 0 < L →
  (∀ j, HasNormalizedSeed (S.slices j) (S.point j) a v) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ q ∈ riemannianBallOf (S.slices j).normalizedMetric (S.point j) L,
        NormalizedRicciDefect (S.slices j) q < ε

def ThickSequenceHasHyperbolicSubsequence {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (_H : AnalyticSurgeryProfile F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (_hneg : EventuallyNegativeScalar F) (w : ℝ) : Prop :=
  0 < w → ∀ S : LatePointSequence F, IsWThickSequence S w →
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ M : FiniteVolumeHyperbolicModel.{u},
      PointedSmoothConverges (S.subsequence σ hσ) M

def ThickLimitsSequentiallyCompact {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (w : ℝ) : Prop :=
  0 < w → ∀ models : ℕ → FiniteVolumeHyperbolicModel.{u},
    (∀ j, IsWThickLimit F w (models j)) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ M : FiniteVolumeHyperbolicModel.{u},
      IsWThickLimit F w M ∧ PointedModelsConverge (fun j => models (σ j)) M

end DifferentialGeometry.RicciFlow.LongTime
