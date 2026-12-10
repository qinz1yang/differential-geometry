module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargerBallCanonicalSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem metricScalarAt_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {x : P.Carrier} {y : Q.Carrier} (hxy : HEq x y) :
    metricScalarAt g x = metricScalarAt h y := by
  subst hPQ
  cases hgh
  cases hxy
  rfl

theorem canonicalWitness_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {x : P.Carrier} {y : Q.Carrier} (hxy : HEq x y)
    {ε C1 C2 : ℝ} (hW : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness h ε C1 C2 y, W.capTubeHasNeckChart ε) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x, W.capTubeHasNeckChart ε := by
  subst hPQ
  cases hgh
  cases hxy
  exact hW

theorem largerBallCanonicalLateSupply_of_history {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ}
    (h : largerBallCanonicalLateSupply F ε C1 C2) :
    LargerBallCanonicalLateSupply F ε C1 C2 := by
  intro A hA
  obtain ⟨K₁, T, hK₁, hT, hbody⟩ := h A hA
  refine ⟨K₁, T, hK₁, hT, ?_⟩
  intro s hTs p r hr hsmall hvol y hy hKy
  let H := DifferentialGeometry.RicciFlow.LongTime.sliceTowerHistory s
  let cut := DifferentialGeometry.RicciFlow.LongTime.sliceTowerTime s
  let t0 : Icc (0 : ℝ) s.history.horizon := ⟨s.time, s.positive.le, le_rfl⟩
  have hsmall' := DifferentialGeometry.RicciFlow.LongTime.smallParabolicCurvature_of_restriction H cut t0 p hsmall
  have hvolume := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ballVolume_heq (H.restrict_stageAt cut t0)
    (H.restrict_sliceMetric cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq H cut t0 p).symm r
  have hv : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage (DifferentialGeometry.RicciFlow.LongTime.restrictTime H cut t0))
        (DifferentialGeometry.RicciFlow.LongTime.restrictTime H cut t0))
        (DifferentialGeometry.RicciFlow.LongTime.restrictPoint H cut t0 p) r := hvol.trans_eq hvolume
  have hy' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut t0)
    (H.restrict_sliceMetric cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq H cut t0 p).symm
    (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq H cut t0 y).symm (A * r)).mp hy
  have hR := metricScalarAt_heq (H.restrict_stageAt cut t0)
    (H.restrict_sliceMetric cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq H cut t0 y).symm
  have hW := hbody (DifferentialGeometry.RicciFlow.LongTime.sliceTowerIndex s)
    (DifferentialGeometry.RicciFlow.LongTime.restrictTime H cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint H cut t0 p)
    r hTs hr hsmall' hv (DifferentialGeometry.RicciFlow.LongTime.restrictPoint H cut t0 y) hy' (hKy.trans_eq hR)
  exact canonicalWitness_heq (H.restrict_stageAt cut t0) (H.restrict_sliceMetric cut t0)
    (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq H cut t0 y).symm hW

end DifferentialGeometry.RicciFlow.LongTime
