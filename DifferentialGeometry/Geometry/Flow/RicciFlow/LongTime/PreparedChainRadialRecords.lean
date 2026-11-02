import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedWindowsWire
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRadialCoordinates
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hradial_of_narrowTuple {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q)
    (hTower : F.tower = S.tower)
    (hstatic : q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
      q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy ∧
      q.recenterConstant = pBase.recenterConstant)
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) :
    ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      ((records n i).static b).witness.HasRadialCoordinates := by
  rcases F with ⟨K, hcontrol⟩
  change K = S.tower at hTower
  subst hTower
  intro n i
  have hs := (S.observation n).static_eq
  exact MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
    rfl rfl rfl rfl HEq.rfl (hstatic.1.trans hs.1.symm) (hstatic.2.1.trans hs.2.1.symm)
    (hstatic.2.2.1.trans hs.2.2.1.symm) (hstatic.2.2.2.1.trans hs.2.2.2.1.symm)
    ((S.observation n).records i).static (records n i).static (hbridge n i i rfl).2.2.2.2
    (fun b => (S.state (n + 1)).radial
      (Fin.castLE (Nat.le_of_lt_succ ((S.state (n + 1)).history.toHistory.activeStage
        (S.observationTime n)).isLt) i) b)

theorem exists_records_of_prepared_chain_with_radialCoordinates
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
      q.neckRadius t = (chainDiagonal S).neckRadius t) :
    ∃ (params : CutoffParameters)
      (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
        GeometricCutoffRecord (F.tower.history n).toHistory e params),
      params.modelRadius = pBase.modelRadius ∧ params.modelOrder = pBase.modelOrder ∧
      params.modelAccuracy = pBase.modelAccuracy ∧
      (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
        params.neckRadius t = q.neckRadius t) ∧
      (∀ n e b, ((records n e).static b).hasCanonicalWindow) ∧
      (∀ n e b, ((records n e).static b).hasLinkedCanonicalWindow) ∧
      (∀ n e b, ((records n e).static b).witness.HasRadialCoordinates) ∧
      (∀ n e, ((F.tower.history n).toHistory.event e).old =
        ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) ∧
      Tendsto params.delta atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
        ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
          (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
          ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t := by
  obtain ⟨F₀, params, _κ, records, hTower₀, hstatic, -, -, -, -, hpref, hbridge, -, hcan, -, -,
    hdecay, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  have hF : F₀ = F := RawSurgery.ext (hTower₀.trans hTower.symm)
  subst F₀
  have hlinked := hlink_of_narrowTuple S F params records hTower hstatic hbridge
  have hradial := hradial_of_narrowTuple S F params records hTower hstatic hbridge
  refine ⟨params, records, hstatic.2.1, hstatic.2.2.1, hstatic.2.2.2.1, ?_, hcan, hlinked,
    hradial, fun n e => (records n e).old_eq_retained, hdecay, hrecent⟩
  intro t ht
  have hp := hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩
  have hδ : params.delta t = (chainDiagonal S).delta t := hp.1
  have hnr : params.neckRadius t = (chainDiagonal S).neckRadius t := hp.2.1
  exact ⟨hδ.trans (hdiag t ht).1.symm, hnr.trans (hdiag t ht).2.symm⟩

end DifferentialGeometry.RicciFlow.LongTime

end
