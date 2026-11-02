import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlabThreshold
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem event_slabs_derivative_and_scalar_lower_bound_of_horizon_separation {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (ind : ℕ → ℕ)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (σ : ∀ n, Icc (0 : ℝ) ((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory.stageAt
      (σ n)).Carrier) (R : ℕ → ℝ)
    (hRdef : ∀ n, R n = metricScalarAt
      (((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory.stageMetric
      (((F.tower.history (ind n)).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n))
      (y n))
    (hsep : ∀ n, qcanSup S (F.tower.history (ind n)).horizon <
      origScalar (F.tower.history (ind n)) (hc n) (σ n) (y n)) :
    (∀ n, (F.tower.history (ind n)).EventSlabsDerivative C.Ctime
      (qcanSup S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount))) (Fin.last _)) ∧
    (∀ n, c n * qcanSup S ((F.tower.history (ind n)).time
        (Fin.last (F.tower.history (ind n)).eventCount)) < R n) :=
  let h := eventSlabsDerivative_and_scalarScaleSeparation_at_lastEvent S εcut Dcut mcut W hshift hoffset F hTower ind c hc σ y R hRdef
    (hsepLoc_of_hsep S (fun n => F.tower.history (ind n)) hsep)
  ⟨h.1, h.2.1⟩

end DifferentialGeometry.RicciFlow.LongTime
