module

public import DifferentialGeometry.Geometry.Curvature.CompactSectionalBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabFlowBootstrap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLimitConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtensionTerminalInputs
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Topology.Exhaustion.ConnectedExhaustion

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Operator
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def TerminalLimitCompactnessFrontier (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      BoundedAtDistance X → TerminalDerivativeBounds X →
        ∃ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
          (∀ k, P.convergence.metrics.domain k =
            CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
          ConnectedSpace P.limit.M ∧ Convergence.MetricSourceCapture P.maps ∧
          (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) ∧
          (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) ∧
          (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
            (P.maps.partialDiffeomorph (i + 1)).source) ∧
          (∃ o : TangentOrientationSection P.limit.M,
            ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
              ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
                PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                  (P.maps.partialDiffeomorph i) y hf) ∧
          (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))

def TerminalLimitScalarBoundFrontier (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      BoundedAtDistance X → TerminalDerivativeBounds X →
        ∀ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
          (∀ k, P.convergence.metrics.domain k =
            CanonicalMetricCompactness.canonicalSourceData P.maps k) →
          (hconn : ConnectedSpace P.limit.M) → Convergence.MetricSourceCapture P.maps →
          (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) →
          (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) →
          (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
            (P.maps.partialDiffeomorph (i + 1)).source) →
          (∃ o : TangentOrientationSection P.limit.M,
            ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
              ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
                PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                  (P.maps.partialDiffeomorph i) y hf) →
          (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1)) →
            ∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C

theorem terminal_limit_global_bound_of_frontiers {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hcompact : TerminalLimitCompactnessFrontier.{u} kappa sigma Phi)
    (hbounded : TerminalLimitScalarBoundFrontier.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) := by
  obtain ⟨e₁, he₁, h₁⟩ := hcompact
  obtain ⟨e₂, he₂, h₂⟩ := hbounded
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun eps heps hle X hb hd => ?_⟩
  obtain ⟨P, hcanon, hconn, hcap, hpre, hcd, hnested, hor, hnc⟩ :=
    h₁ eps heps (hle.trans (min_le_left e₁ e₂)) X hb hd
  obtain ⟨o, hor'⟩ := hor
  have hsb := h₂ eps heps (hle.trans (min_le_right e₁ e₂)) X hb hd P hcanon hconn hcap hpre
    hcd hnested ⟨o, hor'⟩ hnc
  exact terminal_limit_of_metric_compact_limit hPhi P hcanon hcap hpre hcd hnested o hor' hsb hnc
    hconn

theorem terminal_limit_compactness_frontier_of_terminal_limit_exists {kappa sigma : ℝ}
    {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X)) :
    TerminalLimitCompactnessFrontier.{u} kappa sigma Phi := by
  obtain ⟨e, he, hmain⟩ := h
  refine ⟨e, he, fun eps heps hle X hb hd => ?_⟩
  obtain ⟨L⟩ := hmain eps heps hle X hb hd
  let P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0) :=
    { subseq := L.subseq
      strictMono := L.strictMono
      limit := L.space
      limit_complete := L.complete
      maps := L.maps
      convergence := { metrics := L.converges } }
  exact ⟨P, L.canonical_domains, L.connected, L.capture, L.precompact, L.connected_domains,
    L.nested, ⟨L.orientation, L.orientation_preserved⟩, L.noncollapse⟩

def TerminalLimitCompactLimitSpaceFrontier (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      BoundedAtDistance X → TerminalDerivativeBounds X →
        ∀ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
          (∀ k, P.convergence.metrics.domain k =
            CanonicalMetricCompactness.canonicalSourceData P.maps k) →
          (hconn : ConnectedSpace P.limit.M) → Convergence.MetricSourceCapture P.maps →
          (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) →
          (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) →
          (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
            (P.maps.partialDiffeomorph (i + 1)).source) →
          (∃ o : TangentOrientationSection P.limit.M,
            ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
              ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
                PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                  (P.maps.partialDiffeomorph i) y hf) →
          (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1)) →
            CompactSpace P.limit.M

def TerminalLimitNoncompactScalarBoundFrontier (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      BoundedAtDistance X → TerminalDerivativeBounds X →
        ∀ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
          (∀ k, P.convergence.metrics.domain k =
            CanonicalMetricCompactness.canonicalSourceData P.maps k) →
          (hconn : ConnectedSpace P.limit.M) → Convergence.MetricSourceCapture P.maps →
          (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) →
          (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) →
          (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
            (P.maps.partialDiffeomorph (i + 1)).source) →
          (∃ o : TangentOrientationSection P.limit.M,
            ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
              ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
                PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                  (P.maps.partialDiffeomorph i) y hf) →
          (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1)) →
          ¬ CompactSpace P.limit.M →
            ∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C

theorem terminal_limit_scalar_bound_frontier_of_compact_limits {kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (h : TerminalLimitCompactLimitSpaceFrontier.{u} kappa sigma Phi) :
    TerminalLimitScalarBoundFrontier.{u} kappa sigma Phi := by
  obtain ⟨e, he, hmain⟩ := h
  exact ⟨e, he, fun eps heps hle X hb hd P hcanon hconn hcap hpre hcd hnested hor hnc =>
    @_root_.DifferentialGeometry.Geometry.Curvature.CompactSectionalBound.exists_metricScalarAt_upper_bound_of_compactSpace P.limit
      (hmain eps heps hle X hb hd P hcanon hconn hcap hpre hcd hnested hor hnc)⟩

theorem terminal_limit_scalar_bound_frontier_of_noncompact {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalLimitNoncompactScalarBoundFrontier.{u} kappa sigma Phi) :
    TerminalLimitScalarBoundFrontier.{u} kappa sigma Phi := by
  obtain ⟨e, he, hmain⟩ := h
  refine ⟨e, he, fun eps heps hle X hb hd P hcanon hconn hcap hpre hcd hnested hor hnc => ?_⟩
  by_cases hcompact : CompactSpace P.limit.M
  · exact @_root_.DifferentialGeometry.Geometry.Curvature.CompactSectionalBound.exists_metricScalarAt_upper_bound_of_compactSpace P.limit hcompact
  · exact hmain eps heps hle X hb hd P hcanon hconn hcap hpre hcd hnested hor hnc hcompact

theorem terminal_limit_global_bound_of_noncompact_frontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hcompact : TerminalLimitCompactnessFrontier.{u} kappa sigma Phi)
    (hnoncompact : TerminalLimitNoncompactScalarBoundFrontier.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) :=
  terminal_limit_global_bound_of_frontiers hPhi hcompact
    (terminal_limit_scalar_bound_frontier_of_noncompact hnoncompact)

def SlabLimitSpatialJets {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) (delta : ℝ) (hd : 0 < delta) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsSlabLimit L delta hd g →
    ∀ (p : L.space.M) (r : ℕ) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      ContinuousOn (fun q : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => iteratedFDeriv ℝ r
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) p i j) q.2)
        (Set.Icc (-delta) 0 ×ˢ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).target)

theorem slabLimit_isSolutionOn_of_spatialJets {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) (hjets : SlabLimitSpatialJets L delta hd) :
    SlabLimitIsFlow L delta hd :=
  fun g hlim => IsSlabLimit.isSolutionOn_of_spatialJets L hle hlim (hjets g hlim)

def TerminalSlabJetInputs (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
      ∃ (depthBound delta : ℝ) (hdepth : depthBound ≤ 2 * modelDepth eps)
        (hb : TerminalSlabBounds L depthBound) (hd : 0 < delta),
        0 < depthBound ∧ delta ≤ depthBound ∧
          SlabLimitExists (L.toStatic hdepth hb) delta ∧
          SlabLimitSpatialJets (L.toStatic hdepth hb) delta hd ∧
          SlabLimitSliceGeometry (L.toStatic hdepth hb) delta hd ∧
          SlabLimitCurvatureBound (L.toStatic hdepth hb) delta hd

theorem first_backward_slab_of_terminal_slab_jetInputs {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalSlabJetInputs.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨e, he, hI⟩ := h
  refine ⟨e, he, fun eps heps hle X L => ?_⟩
  obtain ⟨depthBound, delta, hdepth, hb, hd, hdpos, hdle, hexists, hjets, hgeom, hcurv⟩ :=
    hI eps heps hle X L
  have hflow : SlabLimitIsFlow (L.toStatic hdepth hb) delta hd :=
    slabLimit_isSolutionOn_of_spatialJets _ hdle hjets
  exact first_backward_slab_of_terminal L hdepth hb
    ⟨delta, hd, hdle, hexists, hflow, hgeom, hcurv⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem terminal_compactnessInput_of_terminalLimit_exists {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X)) :
    TerminalCompactnessInput.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  refine ⟨epsStar, hpos, fun eps heps hle X hb hd => ?_⟩
  obtain ⟨L⟩ := hmain eps heps hle X hb hd
  let P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0) :=
    { subseq := L.subseq
      strictMono := L.strictMono
      limit := L.space
      limit_complete := L.complete
      maps := L.maps
      convergence := { metrics := L.converges } }
  exact ⟨P, L.canonical_domains, L.connected, L.capture, L.precompact, L.connected_domains,
    L.nested, ⟨L.orientation, L.orientation_preserved⟩, L.scalar_bound, L.noncollapse⟩

theorem terminal_compactnessInput_iff_exists_terminalLimit {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    TerminalCompactnessInput.{u} kappa sigma Phi ↔
      (∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X)) :=
  ⟨fun h => terminal_limit_global_bound_of_compactnessInput hPhi h,
    terminal_compactnessInput_of_terminalLimit_exists⟩

def TerminalLimitMetricCompactnessInput (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
      BoundedAtDistance X → TerminalDerivativeBounds X →
      ∃ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
        (∀ k, P.convergence.metrics.domain k =
          CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
        Convergence.MetricSourceCapture P.maps ∧
        (∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source)) ∧
        (∀ i, IsConnected (P.maps.partialDiffeomorph i).source) ∧
        (∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
          (P.maps.partialDiffeomorph (i + 1)).source) ∧
        (∃ o : TangentOrientationSection P.limit.M,
          ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
            ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
              PreservesTangentOrientationAt o (X.orientation (P.subseq i))
                (P.maps.partialDiffeomorph i) y hf) ∧
        (∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C) ∧
        (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))

theorem terminalLimitMetricCompactnessInput_of_terminalCompactnessInput {kappa sigma : ℝ}
    {Phi : ℝ → ℝ} (h : TerminalCompactnessInput.{u} kappa sigma Phi) :
    TerminalLimitMetricCompactnessInput.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  refine ⟨epsStar, hpos, fun eps heps hle X hb hd => ?_⟩
  obtain ⟨P, hcanon, _hconn, hcap, hpre, hcd, hnested, hor, hsb, hnc⟩ :=
    hmain eps heps hle X hb hd
  exact ⟨P, hcanon, hcap, hpre, hcd, hnested, hor, hsb, hnc⟩

theorem terminal_compactnessInput_of_metricCompactnessInput {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (h : TerminalLimitMetricCompactnessInput.{u} kappa sigma Phi) :
    TerminalCompactnessInput.{u} kappa sigma Phi := by
  obtain ⟨epsStar, hpos, hmain⟩ := h
  refine ⟨epsStar, hpos, fun eps heps hle X hb hd => ?_⟩
  obtain ⟨P, hcanon, hcap, hpre, hcd, hnested, hor, hsb, hnc⟩ := hmain eps heps hle X hb hd
  have hconn : ConnectedSpace P.limit.M :=
    DifferentialGeometry.Topology.connectedSpace_of_exhaustsByOpen_isConnected P.maps.source_exhausts hcd
  exact ⟨P, hcanon, hconn, hcap, hpre, hcd, hnested, hor, hsb, hnc⟩

theorem terminal_limit_global_bound_of_metricCompactnessInput {kappa sigma : ℝ}
    {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (h : TerminalLimitMetricCompactnessInput.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) :=
  terminal_limit_global_bound_of_compactnessInput hPhi
    (terminal_compactnessInput_of_metricCompactnessInput h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
