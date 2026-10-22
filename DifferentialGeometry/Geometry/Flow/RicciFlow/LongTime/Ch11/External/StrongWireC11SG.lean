import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongChainMainC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongStepC11SG
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongCeilingStarC11SC

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery

universe u

theorem hstrong_of_stateStrong_C11SG {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g) :
    ∀ n : ℕ, ∀ t : Icc (0 : ℝ) (S.state n).history.toHistory.horizon,
      (t : ℝ) < preparedSpatialHorizon n →
      (S.state n).history.time ((S.state n).history.toHistory.activeStage t) < (t : ℝ) →
      ∀ x : ((S.state n).history.toHistory.stageAt t).Carrier,
        ((S.state n).parameters.neckRadius t ^ 2)⁻¹ < metricScalarAt
          ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) x →
        ∃ W : SpatialCanonicalWitness ((S.state n).history.toHistory.stageMetric
            ((S.state n).history.toHistory.activeStage t) t) C.epsilon (C1ceil_C11SC.{u} C)
            (C2ceil_C11SC.{u} C) x,
          W.capTubeHasNeckChart C.epsilon ∧
          ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ) (G : ((S.state n).history.stage
                ((S.state n).history.toHistory.activeStage t)).IncomingSlab
                ((S.state n).history.time ((S.state n).history.toHistory.activeStage t)) s'),
              (∀ τ ∈ Icc ((S.state n).history.time
                  ((S.state n).history.toHistory.activeStage t)) (t : ℝ),
                G.flow.base.metric τ = (S.state n).history.toHistory.stageMetric
                  ((S.state n).history.toHistory.activeStage t) τ) ∧
              (S.state n).history.toHistory.HistoryStrongNeckFull_C12X
                ((S.state n).history.toHistory.activeStage t) G C.epsilon x t := by
  intro n t ht hreg x hx
  have h : StrongAtC11SG (S.state n).history.toHistory C.epsilon (S.state n).C1S
      (S.state n).C2S t x := (S.state n).strong t ht hreg x hx
  exact strongAtIdx_transport_C11SG rfl HEq.rfl HEq.rfl
    ((S.state n).C1S_le.trans (strongC1_le_C1ceil_C11SC C))
    ((S.state n).C2S_le.trans (strongC2_le_C2ceil_C11SC C))
    (fun s' G hagree hN => ⟨s', G, hagree, hN⟩) h

end DifferentialGeometry.RicciFlow.LongTime

end
