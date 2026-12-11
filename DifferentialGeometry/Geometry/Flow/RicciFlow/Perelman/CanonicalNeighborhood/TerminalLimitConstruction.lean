module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InteriorWitnessRestriction

public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Analysis.Pinching.Admissible
@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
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

def TerminalLimit.ofMetricCompactLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (capture : Convergence.MetricSourceCapture P.maps)
    (precompact : ∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source))
    (connected_domains : ∀ i, IsConnected (P.maps.partialDiffeomorph i).source)
    (nested : ∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
      (P.maps.partialDiffeomorph (i + 1)).source)
    (orientation : TangentOrientationSection P.limit.M)
    (orientation_preserved : ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
        PreservesTangentOrientationAt orientation (X.orientation (P.subseq i))
          (P.maps.partialDiffeomorph i) y hf)
    (scalar_bound : ∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C)
    (noncollapse : ∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))
    (hconnected : ConnectedSpace P.limit.M) :
    TerminalLimit X := by
  have hscalar_one : metricScalarAt P.limit.metric P.limit.basepoint = 1 :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains
      P.convergence.metrics hcanonical
      (c := 1) (fun k => by
        have hk := X.base_one (P.subseq k)
        simp only [PointedFlowScalarAtBase, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] at hk ⊢
        exact hk)
  exact {
    space := P.limit
    subseq := P.subseq
    strictMono := P.strictMono
    maps := P.maps
    converges := P.convergence.metrics
    canonical_domains := hcanonical
    capture := capture
    precompact := precompact
    connected_domains := connected_domains
    nested := nested
    connected := hconnected
    orientation := orientation
    orientation_preserved := orientation_preserved
    complete := P.limit_complete
    nonnegative := blowup_limit_nonnegative X hPhi
      P.limit P.subseq P.strictMono P.maps P.convergence.metrics hcanonical
    scalar_one := hscalar_one
    scalar_bound := scalar_bound
    noncollapse := noncollapse }

theorem terminal_limit_of_metric_compact_limit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (capture : Convergence.MetricSourceCapture P.maps)
    (precompact : ∀ i, IsCompact (closure (P.maps.partialDiffeomorph i).source))
    (connected_domains : ∀ i, IsConnected (P.maps.partialDiffeomorph i).source)
    (nested : ∀ i, closure (P.maps.partialDiffeomorph i).source ⊆
      (P.maps.partialDiffeomorph (i + 1)).source)
    (orientation : TangentOrientationSection P.limit.M)
    (orientation_preserved : ∀ i y, y ∈ (P.maps.partialDiffeomorph i).source →
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.partialDiffeomorph i) y),
        PreservesTangentOrientationAt orientation (X.orientation (P.subseq i))
          (P.maps.partialDiffeomorph i) y hf)
    (scalar_bound : ∃ C : ℝ, ∀ x, metricScalarAt P.limit.metric x ≤ C)
    (noncollapse : ∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))
    (hconnected : ConnectedSpace P.limit.M) :
    Nonempty (TerminalLimit X) :=
  ⟨TerminalLimit.ofMetricCompactLimit hPhi P hcanonical capture precompact connected_domains nested
    orientation orientation_preserved scalar_bound noncollapse hconnected⟩

theorem terminal_limit_global_bound_of_frontier {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hcompactness : ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X →
        ∃ P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0),
          (∀ k, P.convergence.metrics.domain k =
            CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
          ConnectedSpace P.limit.M ∧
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
          (∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed P.limit kappa' (Set.Ioc 0 1))) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
        BoundedAtDistance X → TerminalDerivativeBounds X → Nonempty (TerminalLimit X) := by
  exact hcompactness.elim fun epsStar hstar =>
    ⟨epsStar, hstar.1, fun eps heps hle X hb hd =>
      (hstar.2 eps heps hle X hb hd).elim fun P hP =>
        (hP.2.2.2.2.2.2.1).elim fun o hor =>
          terminal_limit_of_metric_compact_limit hPhi P hP.1 hP.2.2.1 hP.2.2.2.1
            hP.2.2.2.2.1 hP.2.2.2.2.2.1 o hor hP.2.2.2.2.2.2.2.1
            hP.2.2.2.2.2.2.2.2 hP.2.1⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section x_descaf_design_111_11

open DifferentialGeometry.Topology.Manifold.Background

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem NormalizedSequence.eventually_orientedWitness_of_terminal_scalar_gt_two
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (K : Set P.limit.M) (hK : IsCompact K)
    (hscalar : ∀ q ∈ K, 2 < metricScalarAt P.limit.metric q) :
    ∀ᶠ i in Filter.atTop,
      K ⊆ P.maps.source i ∧
      ∀ q ∈ K,
        OrientedWitness (X.term (P.subseq i)).S (X.interval (P.subseq i))
          (X.orientation (P.subseq i)) eps kappa (P.maps.map i q) 0 := by
  by_cases hne : K.Nonempty
  · obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hne
      (metricScalar_smooth P.limit.metric).continuous.continuousOn
    let eta : ℝ := (metricScalarAt P.limit.metric q0 - 2) / 2
    have heta : 0 < eta := by
      dsimp only [eta]
      linarith [hscalar q0 hq0]
    obtain ⟨i0, hi0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_uniform_on_compact_of_canonical_domains
      P.convergence.metrics hcanonical K hK eta heta
    filter_upwards [Filter.eventually_ge_atTop i0] with i hi
    refine ⟨(hi0 i hi).1, fun q hq => ?_⟩
    have hsource : 2 < (X.term (P.subseq i)).S.scalar 0 (P.maps.map i q) := by
      have herr := (abs_lt.mp ((hi0 i hi).2 q hq)).1
      have hminq : metricScalarAt P.limit.metric q0 ≤ metricScalarAt P.limit.metric q :=
        hmin hq
      change -eta < (X.term (P.subseq i)).S.scalar 0 (P.maps.map i q) -
        metricScalarAt P.limit.metric q at herr
      dsimp only [eta] at herr
      linarith [hscalar q0 hq0]
    apply X.higher_good (P.subseq i) 0
      (show 0 ∈ Set.Icc (-X.depth (P.subseq i)) 0 from
        ⟨by linarith [X.depth_pos (P.subseq i)], le_rfl⟩)
      (P.maps.map i q)
    exact le_of_lt hsource
  · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst K
    exact Filter.Eventually.of_forall fun _ => ⟨Set.empty_subset _, by simp⟩

theorem NormalizedSequence.eventually_orientedWitness_mono_of_terminal_scalar_gt_two
    {eps epsTarget kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (P : Convergence.MetricCompactLimit (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    (heps : eps ≤ epsTarget) (hepsTarget : epsTarget < 1)
    (K : Set P.limit.M) (hK : IsCompact K)
    (hscalar : ∀ q ∈ K, 2 < metricScalarAt P.limit.metric q) :
    ∀ᶠ i in Filter.atTop,
      K ⊆ P.maps.source i ∧
      ∀ q ∈ K,
        OrientedWitness (X.term (P.subseq i)).S (X.interval (P.subseq i))
          (X.orientation (P.subseq i)) epsTarget kappa (P.maps.map i q) 0 := by
  filter_upwards [X.eventually_orientedWitness_of_terminal_scalar_gt_two
    P hcanonical K hK hscalar] with i hi
  refine ⟨hi.1, fun q hq => ?_⟩
  apply orientedWitness_mono_of_interior_regular (X.term (P.subseq i)).isSolution ?_
    (o := X.orientation (P.subseq i)) heps hepsTarget (hi.2 q hq)
  rw [X.carrier_eq, X.regular_eq, interior_Icc]

theorem NormalizedSequence.eventually_canonicalWitness_alternative_eq_neck_or_cap
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (P : Convergence.MetricCompactLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.toFlowSequence.atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      CanonicalMetricCompactness.canonicalSourceData P.maps i)
    {C2 : ℝ} (K : Set P.limit.M) (hK : IsCompact K)
    (hscalar : ∀ q ∈ K, C2 < metricScalarAt P.limit.metric q) :
    ∀ᶠ i in Filter.atTop, K ⊆ P.maps.source i ∧ ∀ q ∈ K, ∀ beta C1 : ℝ,
      ∀ W : CanonicalWitness (X.term (P.subseq i)).S (X.interval (P.subseq i)) beta C1 C2 (P.maps.map i q) 0,
        (∃ neck : LocalNeck (X.term (P.subseq i)).S (X.interval (P.subseq i)) beta (P.maps.map i q) 0
          W.domain.carrier, W.alternative = CanonicalAlternative.neck neck) ∨
        ∃ cap : LocalCap (X.term (P.subseq i)).S (X.interval (P.subseq i)) beta (P.maps.map i q) 0
          W.domain.carrier,
          ∃ hdepth : ∀ z ∈ cap.tube,
            10000 / Real.sqrt ((X.term (P.subseq i)).S.scalar 0 (P.maps.map i q)) ≤
              DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (P.subseq i)).S.metric 0) (P.maps.map i q) z,
            W.alternative = CanonicalAlternative.cap cap hdepth := by
  by_cases hne : K.Nonempty
  · obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hne
      (metricScalar_smooth (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric).continuous.continuousOn
    let eta : ℝ := (metricScalarAt P.limit.metric q0 - C2) / 2
    have heta : 0 < eta := by dsimp only [eta]; linarith [hscalar q0 hq0]
    obtain ⟨i0, hi0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_uniform_on_compact_of_canonical_domains
      P.convergence.metrics hcanonical K hK eta heta
    filter_upwards [Filter.eventually_ge_atTop i0] with i hi
    refine ⟨(hi0 i hi).1, fun q hq beta C1 W => ?_⟩
    let _ : ConnectedSpace (X.term (P.subseq i)).M := X.connected (P.subseq i)
    have hbase : (X.term (P.subseq i)).S.scalar 0 (X.term (P.subseq i)).basepoint = 1 :=
      X.base_one (P.subseq i)
    have hbound : C2 < (X.term (P.subseq i)).S.scalar 0 (P.maps.map i q) := by
      have herr := (abs_lt.mp ((hi0 i hi).2 q hq)).1
      have hminq : metricScalarAt P.limit.metric q0 ≤ metricScalarAt P.limit.metric q :=
        hmin hq
      change -eta < (X.term (P.subseq i)).S.scalar 0 (P.maps.map i q) -
        metricScalarAt P.limit.metric q at herr
      dsimp only [eta] at herr
      linarith [hscalar q0 hq0]
    apply W.alternative_eq_neck_or_cap_of_mul_scalar_lt
      (y := (X.term (P.subseq i)).basepoint)
    · have hmem (z : (X.term (P.subseq i)).M) :
          (X.term (P.subseq i)).basepoint ∈ connectedComponent z := by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ _
      exact hmem (P.maps.map i q)
    · simpa only [hbase, mul_one] using hbound
  · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst K
    exact Filter.Eventually.of_forall fun _ => ⟨Set.empty_subset _, by simp⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_11
