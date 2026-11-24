module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConditionalLastSlabClosedness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventPrefixBridge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TerminalSlabLateHamiltonIvey
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedDepthHamiltonIveyExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

namespace ObservedHistory

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem scalar_eq_of_extendAt (K : RetainedCoreHistory.{u})
    (hfin : K.time (Fin.last K.eventCount) < K.horizon) {T : ℝ}
    (hT : K.time (Fin.last K.eventCount) < T) (hTs : T < K.horizon) :
    let E := ((K.prefixAt (Fin.last K.eventCount)).extendAt (K.prefixAt_time_last _)
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) (K.horizon_slab_initial_metric hfin) hT
      hTs).toHistory
    ∀ (τ : Icc (0 : ℝ) E.horizon) (τ' : Icc (0 : ℝ) K.toHistory.horizon), (τ : ℝ) = τ' →
    ∀ (p : (E.stageAt τ).Carrier) (p' : (K.toHistory.stageAt τ').Carrier), HEq p p' →
      metricScalarAt (E.stageMetric (E.activeStage τ) τ) p =
        metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage τ') τ') p' := by
  intro E τ τ' hττ p p' hp
  have hidx : @Eq (Fin (K.toHistory.eventCount + 1)) (E.activeStage τ)
      (K.toHistory.activeStage τ') := K.activeStage hfin hT hTs τ τ' hττ
  have hmet : E.stageMetric (E.activeStage τ) τ' =
      K.toHistory.stageMetric (E.activeStage τ) τ' := K.stageMetric hfin hT hTs _ _
  rw [hττ]
  exact RetainedCoreHistory.scalar_congr K.toHistory hidx τ' _ hmet p p' hp

end ObservedHistory

end Topology

end Surgery

end RicciFlow

end DifferentialGeometry
