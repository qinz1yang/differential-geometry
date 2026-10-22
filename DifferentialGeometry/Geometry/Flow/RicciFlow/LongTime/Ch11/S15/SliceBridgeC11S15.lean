import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6StatementP6A
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SliceSeeds_CX2

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem metricScalarAt_heq_C11S15 {P Q : OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {x : P.Carrier} {y : Q.Carrier} (hxy : HEq x y) :
    metricScalarAt g x = metricScalarAt h y := by
  subst hPQ
  cases hgh
  cases hxy
  rfl

theorem canonicalWitness_heq_C11S15 {P Q : OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hPQ : P = Q) (hgh : HEq g h) {x : P.Carrier} {y : Q.Carrier} (hxy : HEq x y)
    {ε C1 C2 : ℝ} (hW : ∃ W : SpatialCanonicalWitness h ε C1 C2 y, W.capTubeHasNeckChart ε) :
    ∃ W : SpatialCanonicalWitness g ε C1 C2 x, W.capTubeHasNeckChart ε := by
  subst hPQ
  cases hgh
  cases hxy
  exact hW

theorem largerBallCanonicalLateSupply_of_history_C11S15 {P : OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ}
    (h : LargerBallCanonicalLateSupply_P6A F ε C1 C2) :
    LargerBallCanonicalLateSupply_C11E F ε C1 C2 := by
  intro A hA
  obtain ⟨K₁, T, hK₁, hT, hbody⟩ := h A hA
  refine ⟨K₁, T, hK₁, hT, ?_⟩
  intro s hTs p r hr hsmall hvol y hy hKy
  let H := DifferentialGeometry.RicciFlow.LongTime.sliceTowerHistory_CX2 s
  let cut := DifferentialGeometry.RicciFlow.LongTime.sliceTowerTime_CX2 s
  let t0 : Icc (0 : ℝ) s.history.horizon := ⟨s.time, s.positive.le, le_rfl⟩
  have hsmall' := DifferentialGeometry.RicciFlow.LongTime.smallParabolicCurvature_of_restriction_CX2 H cut t0 p hsmall
  have hvolume := DifferentialGeometry.RicciFlow.LongTime.ballVolume_heq_CX2 (H.restrict_stageAt cut t0)
    (H.restrict_sliceMetric cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq_CX2 H cut t0 p).symm r
  have hv : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      ballVolume (H.stageMetric (H.activeStage (DifferentialGeometry.RicciFlow.LongTime.restrictTime_CX2 H cut t0))
        (DifferentialGeometry.RicciFlow.LongTime.restrictTime_CX2 H cut t0))
        (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_CX2 H cut t0 p) r := hvol.trans_eq hvolume
  have hy' := (DifferentialGeometry.RicciFlow.LongTime.metricBall_heq_CX2 (H.restrict_stageAt cut t0)
    (H.restrict_sliceMetric cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq_CX2 H cut t0 p).symm
    (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq_CX2 H cut t0 y).symm (A * r)).mp hy
  have hR := metricScalarAt_heq_C11S15 (H.restrict_stageAt cut t0)
    (H.restrict_sliceMetric cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq_CX2 H cut t0 y).symm
  have hW := hbody (DifferentialGeometry.RicciFlow.LongTime.sliceTowerIndex_CX2 s)
    (DifferentialGeometry.RicciFlow.LongTime.restrictTime_CX2 H cut t0) (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_CX2 H cut t0 p)
    r hTs hr hsmall' hv (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_CX2 H cut t0 y) hy' (hKy.trans_eq hR)
  exact canonicalWitness_heq_C11S15 (H.restrict_stageAt cut t0) (H.restrict_sliceMetric cut t0)
    (DifferentialGeometry.RicciFlow.LongTime.restrictPoint_heq_CX2 H cut t0 y).symm hW

end DifferentialGeometry.RicciFlow.LongTime
