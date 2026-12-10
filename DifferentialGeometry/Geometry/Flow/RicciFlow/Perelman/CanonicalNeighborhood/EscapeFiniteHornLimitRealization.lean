module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructureHonest
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornModel
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

structure CheegerGromovLimit (X : Compactness.Foundations.FlowSequence.{u}) where
  space : Type u
  [metricSpace : MetricSpace space]
  [charted : ChartedSpace ThreeSpace space]
  [smooth : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ space]
  [sigmaCompact : SigmaCompactSpace space]
  metric : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  maps : ∀ i, PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space ((X.term (subseq i)).M) ∞
  exhaustion : DifferentialGeometry.Topology.ExhaustsByOpen (fun i => (maps i).source)
  convergence : ∀ K : Set space, IsCompact K → ∀ m : ℕ, ∀ eta : ℝ, 0 < eta →
    ∀ᶠ i in Filter.atTop, K ⊆ (maps i).source ∧
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => metric)
        (fun _ => (X.term (subseq i)).S.metric 0) (maps i) K {0} m eta)

attribute [local instance] CheegerGromovLimit.metricSpace CheegerGromovLimit.charted
  CheegerGromovLimit.smooth CheegerGromovLimit.sigmaCompact

structure HornOnLimit (X : Compactness.Foundations.FlowSequence.{u}) (L : CheegerGromovLimit X) where
  horn : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn L.metric
  radii : ℕ → ℝ
  radii_mem : ∀ i, radii i ∈ Set.Ioc 0 horn.axial.length
  radii_zero : Filter.Tendsto radii Filter.atTop (nhds 0)
  directionNet : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ScaleDirectionNet L.metric horn
  separatedRays : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ScaleSeparatedEndRays L.metric horn
  coneRealization : ∀ (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles horn) (ray : Geometry.EndRay horn.endpoint) (d : ℕ → ℝ),
    (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
    DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ConeDistanceRealization horn angles d
  depth_ok : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold.{u} ≤ horn.collarDepth
  curvatureUpper : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ScaleCurvatureUpperBound horn horn.axial radii

namespace RealizedFiniteHorn

def toCheegerGromovLimit {X : Compactness.Foundations.FlowSequence.{u}} (H : RealizedFiniteHorn X) :
    CheegerGromovLimit X where
  space := H.space
  metricSpace := H.metricSpace
  charted := H.charted
  smooth := H.smooth
  sigmaCompact := H.sigmaCompact
  metric := H.metric
  subseq := H.subseq
  strictMono := H.strictMono
  maps := H.maps
  exhaustion := H.exhaustion
  convergence := H.convergence

def toHornOnLimit {X : Compactness.Foundations.FlowSequence.{u}} (H : RealizedFiniteHorn X) :
    HornOnLimit X H.toCheegerGromovLimit where
  horn := H.horn
  radii := H.radii
  radii_mem := H.radii_mem
  radii_zero := H.radii_zero
  directionNet := H.directionNet
  separatedRays := H.separatedRays
  coneRealization := H.coneRealization
  depth_ok := H.depth_ok
  curvatureUpper := H.curvatureUpper

def ofParts {X : Compactness.Foundations.FlowSequence.{u}} (L : CheegerGromovLimit X) (K : HornOnLimit X L) :
    RealizedFiniteHorn X where
  space := L.space
  metricSpace := L.metricSpace
  charted := L.charted
  smooth := L.smooth
  sigmaCompact := L.sigmaCompact
  metric := L.metric
  horn := K.horn
  subseq := L.subseq
  strictMono := L.strictMono
  maps := L.maps
  exhaustion := L.exhaustion
  convergence := L.convergence
  radii := K.radii
  radii_mem := K.radii_mem
  radii_zero := K.radii_zero
  directionNet := K.directionNet
  separatedRays := K.separatedRays
  coneRealization := K.coneRealization
  depth_ok := K.depth_ok
  curvatureUpper := K.curvatureUpper

theorem ofParts_toCheegerGromovLimit {X : Compactness.Foundations.FlowSequence.{u}} (L : CheegerGromovLimit X)
    (K : HornOnLimit X L) : (ofParts L K).toCheegerGromovLimit = L := rfl

theorem ofParts_toHornOnLimit {X : Compactness.Foundations.FlowSequence.{u}} (L : CheegerGromovLimit X)
    (K : HornOnLimit X L) :
    (ofParts L K).toHornOnLimit = K := rfl

end RealizedFiniteHorn

theorem nonempty_realizedFiniteHorn_iff_exists_cheegerGromovLimit_horn
    {X : Compactness.Foundations.FlowSequence.{u}} :
    Nonempty (RealizedFiniteHorn X) ↔
      ∃ L : CheegerGromovLimit X, Nonempty (HornOnLimit X L) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toCheegerGromovLimit, ⟨H.toHornOnLimit⟩⟩
  · rintro ⟨L, ⟨K⟩⟩
    exact ⟨RealizedFiniteHorn.ofParts L K⟩

theorem exhaustsByOpen_diffeomorphFamily_sources {X : Compactness.Foundations.FlowSequence.{u}}
    {space : Type u} [MetricSpace space] [ChartedSpace ThreeSpace space]
    (subseq : ℕ → ℕ)
    (phi : ∀ i, Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space ((X.term (subseq i)).M) ∞) :
    DifferentialGeometry.Topology.ExhaustsByOpen (fun i => ((phi i).toPartialDiffeomorph :
      PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space ((X.term (subseq i)).M) ∞).source) := by
  have hsrc : (fun i => ((phi i).toPartialDiffeomorph :
      PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space ((X.term (subseq i)).M) ∞).source) =
      fun _ : ℕ => (Set.univ : Set space) := by
    funext i
    simp [Diffeomorph.toPartialDiffeomorph]
  rw [hsrc]
  exact DifferentialGeometry.Topology.ExhaustsByOpen.univ space

theorem nonempty_cheegerGromovLimit_of_diffeomorphFamily {X : Compactness.Foundations.FlowSequence.{u}}
    {space : Type u} [MetricSpace space] [ChartedSpace ThreeSpace space]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ space] [SigmaCompactSpace space]
    (metric : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space) {subseq : ℕ → ℕ} (hmono : StrictMono subseq)
    (phi : ∀ i, Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space ((X.term (subseq i)).M) ∞)
    (hconv : ∀ K : Set space, IsCompact K → ∀ m : ℕ, ∀ eta : ℝ, 0 < eta →
      ∀ᶠ i in Filter.atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => metric)
        (fun _ => (X.term (subseq i)).S.metric 0)
        ((phi i).toPartialDiffeomorph :
          PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel space ((X.term (subseq i)).M) ∞) K {0} m eta)) :
    Nonempty (CheegerGromovLimit X) := by
  let L : CheegerGromovLimit X :=
    { space := space
      metric := metric
      subseq := subseq
      strictMono := hmono
      maps := fun i => (phi i).toPartialDiffeomorph
      exhaustion := exhaustsByOpen_diffeomorphFamily_sources subseq phi
      convergence := by
        intro K hK m eta heta
        filter_upwards [hconv K hK m eta heta] with i hi
        exact ⟨fun _ hx => Set.mem_univ _, hi⟩ }
  exact ⟨L⟩

def HornOnLimitRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      RealizedDistanceCurvatureEscape X →
        ∃ L : CheegerGromovLimit X.toFlowSequence, Nonempty (HornOnLimit X.toFlowSequence L)

theorem escapeFiniteHornRealization_iff_hornOnLimitRealization
    {kappa sigma : ℝ} {Phi : ℝ → ℝ} :
    EscapeFiniteHornRealization.{u} kappa sigma Phi ↔
      HornOnLimitRealization.{u} kappa sigma Phi := by
  constructor
  · rintro ⟨e, he, hmain⟩
    exact ⟨e, he, fun eps hp hle X hX =>
      nonempty_realizedFiniteHorn_iff_exists_cheegerGromovLimit_horn.mp
        (hmain eps hp hle X hX)⟩
  · rintro ⟨e, he, hmain⟩
    exact ⟨e, he, fun eps hp hle X hX =>
      nonempty_realizedFiniteHorn_iff_exists_cheegerGromovLimit_horn.mpr
        (hmain eps hp hle X hX)⟩

theorem not_nonempty_hornOnLimit_of_ricciTensor_eq_zero {X : Compactness.Foundations.FlowSequence.{u}}
    (L : CheegerGromovLimit X)
    (hric : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x), ricciTensor L.metric x v w = 0) :
    ¬ Nonempty (HornOnLimit X L) := by
  rintro ⟨K⟩
  exact DifferentialGeometry.Geometry.Comparison.Ends.not_nonempty_finiteHorn_of_ricciTensor_eq_zero L.metric hric ⟨K.horn⟩

theorem hornOnLimit_annularConvergence {X : Compactness.Foundations.FlowSequence.{u}} (L : CheegerGromovLimit X)
    (K : HornOnLimit X L) (angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles K.horn)
    (ray : Geometry.EndRay K.horn.endpoint) (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) :
    Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence K.horn angles ray d) :=
  (RealizedFiniteHorn.ofParts L K).cone_convergence angles ray d hd hzero

def euclideanFlowSequence : Compactness.Foundations.FlowSequence.{0} where
  interval _ := Analysis.TimeInterval.RealTimeInterval.closed (-1) 0 (by norm_num)
  term _ :=
    { M := ThreeSpace
      basepoint := 0
      S := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (euclideanMetric (E := ThreeSpace))
      isSolution := isSolutionOn_const_of_ricciTensor_eq_zero
        (euclideanMetric (E := ThreeSpace))
        (fun x v w => _root_.DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)
        (Analysis.TimeInterval.RealTimeInterval.closed (-1) 0 (by norm_num)) }

def cheegerGromovLimitEuclidean : CheegerGromovLimit euclideanFlowSequence where
  space := ThreeSpace
  metric := euclideanMetric (E := ThreeSpace)
  subseq := id
  strictMono := strictMono_id
  maps := fun _ => DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ThreeSpace
  exhaustion := DifferentialGeometry.Topology.ExhaustsByOpen.univ ThreeSpace
  convergence := by
    intro K _hK m eta heta
    filter_upwards with i
    refine ⟨Set.subset_univ K, ?_⟩
    simpa only [euclideanFlowSequence, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric] using
      (⟨DifferentialGeometry.Geometry.Metric.Convergence.metricComparisonOnRefl (fun _ => euclideanMetric (E := ThreeSpace)) K {0} m heta⟩ :
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => euclideanMetric (E := ThreeSpace))
          (fun _ => euclideanMetric (E := ThreeSpace))
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ThreeSpace) K {0} m eta))

theorem nonempty_cheegerGromovLimit_euclideanFlowSequence :
    Nonempty (CheegerGromovLimit euclideanFlowSequence) :=
  ⟨cheegerGromovLimitEuclidean⟩

@[simp] theorem cheegerGromovLimitEuclidean_metric :
    cheegerGromovLimitEuclidean.metric = euclideanMetric (E := ThreeSpace) :=
  rfl

theorem not_nonempty_hornOnLimit_euclideanFlowSequence :
    ¬ Nonempty (HornOnLimit euclideanFlowSequence cheegerGromovLimitEuclidean) := by
  rintro ⟨K⟩
  exact DifferentialGeometry.Geometry.Comparison.Ends.not_nonempty_finiteHorn_euclideanMetric ⟨K.horn⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
