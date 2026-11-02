import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongStep
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery

universe u

theorem hstrong_of_stateStrong {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g) :
    ∀ n : ℕ, ∀ t : Icc (0 : ℝ) (S.state n).history.toHistory.horizon,
      (t : ℝ) < preparedSpatialHorizon n →
      (S.state n).history.time ((S.state n).history.toHistory.activeStage t) < (t : ℝ) →
      ∀ x : ((S.state n).history.toHistory.stageAt t).Carrier,
        ((S.state n).parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) x →
        ∃ W : SpatialCanonicalWitness ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) C.epsilon (surgeryFirstCeiling.{u} C)
            (surgerySecondCeiling.{u} C) x,
          W.capTubeHasNeckChart C.epsilon ∧
          ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ) (G : ((S.state n).history.stage
                ((S.state n).history.toHistory.activeStage t)).IncomingSlab
                ((S.state n).history.time ((S.state n).history.toHistory.activeStage t)) s'),
              (∀ τ ∈ Icc ((S.state n).history.time
                  ((S.state n).history.toHistory.activeStage t)) (t : ℝ),
                G.flow.base.metric τ = (S.state n).history.toHistory.stageMetric
                  ((S.state n).history.toHistory.activeStage t) τ) ∧
              (S.state n).history.toHistory.HistoryStrongNeckFull
                ((S.state n).history.toHistory.activeStage t) G C.epsilon x t := by
  intro n t ht hreg x hx
  have h : StrongAt (S.state n).history.toHistory C.epsilon (S.state n).spatialRadiusCoefficient
      (S.state n).spatialScalarComparison t x := (S.state n).strong t ht hreg x hx
  exact strongAtIdx_transport rfl HEq.rfl HEq.rfl
    ((S.state n).spatialRadiusCoefficient_le.trans (strongC1_le C))
    ((S.state n).spatialScalarComparison_le.trans (strongC2_le C))
    (fun s' G hagree hN => ⟨s', G, hagree, hN⟩) h

end DifferentialGeometry.RicciFlow.LongTime

end
