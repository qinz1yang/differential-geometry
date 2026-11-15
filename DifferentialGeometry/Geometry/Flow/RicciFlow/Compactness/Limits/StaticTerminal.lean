module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SourceBallCapture
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

structure StaticTerminalLimit (X : FlowSequence.{u}) (depthBound : ℝ) where
  carrier_window : ∀ i, Set.Icc (-depthBound) 0 ⊆ (X.interval i).carrier
  regular_window : ∀ i, Set.Ioo (-depthBound) 0 ⊆ (X.interval i).regular
  space : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  maps : PointedRiemannianConvergenceMaps (X.atTime 0) space subseq
  converges : MetricConvergenceData maps
  canonical_domains : ∀ k,
    converges.domain k = CanonicalMetricCompactness.canonicalSourceData maps k
  capture : MetricSourceCapture maps
  precompact : ∀ i, IsCompact (closure (maps.partialDiffeomorph i).source)
  connected_domains : ∀ i, IsConnected (maps.partialDiffeomorph i).source
  nested : ∀ i,
    closure (maps.partialDiffeomorph i).source ⊆ (maps.partialDiffeomorph (i + 1)).source
  connected : ConnectedSpace space.M
  complete : MetricComplete space
  nonnegative : SecLower space.metric 0 Set.univ
  slab_bounds : ∀ K : Set space.M, IsCompact K → ∀ width : ℝ, 0 < width →
    width < depthBound → ∃ C : ℝ, ∀ᶠ i in Filter.atTop,
      ∀ t ∈ Set.Icc (-width) 0, ∀ y ∈ K,
        PointedFlowData.rmNormSq (X.term (subseq i)) t ((maps.partialDiffeomorph i) y) ≤ C

theorem StaticTerminalLimit.window_subset_carrier {X : FlowSequence.{u}} {depthBound : ℝ}
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} (hle : delta ≤ depthBound) (i : ℕ) :
    Set.Icc (-delta) 0 ⊆ (X.interval i).carrier :=
  (Set.Icc_subset_Icc (by linarith) le_rfl).trans (L.carrier_window i)

theorem StaticTerminalLimit.open_window_subset_regular {X : FlowSequence.{u}} {depthBound : ℝ}
    (L : StaticTerminalLimit X depthBound) {delta : ℝ} (hle : delta ≤ depthBound) (i : ℕ) :
    Set.Ioo (-delta) 0 ⊆ (X.interval i).regular :=
  (Set.Ioo_subset_Ioo (by linarith) le_rfl).trans (L.regular_window i)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
