import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedWindowsWire
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_linked_records_of_prepared_chain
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
      (∀ n e b, ((records n e).static b).hasLinkedCanonicalWindow) ∧
      (∀ n e, ((F.tower.history n).toHistory.event e).old =
        ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) ∧
      Tendsto params.delta atTop (𝓝 0) ∧
      ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
        ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
          (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
          ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t := by
  obtain ⟨F₀, params, _κ, records, hTower₀, hstatic, -, -, -, -, hpref, hbridge, -, -, -, -,
    hdecay, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  have hF : F₀ = F := by
    have hT := hTower₀.trans hTower.symm
    cases F₀
    cases F
    congr 1
  subst F₀
  have hlinked := hlink_of_narrowTuple S F params records hTower hstatic hbridge
  refine ⟨params, records, hstatic.2.1, hstatic.2.2.1, hstatic.2.2.2.1, ?_, hlinked,
    fun n e => (records n e).old_eq_retained, hdecay, hrecent⟩
  intro t ht
  have hp := hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩
  have hδ : params.delta t = (chainDiagonal S).delta t := hp.1
  have hnr : params.neckRadius t = (chainDiagonal S).neckRadius t := hp.2.1
  exact ⟨hδ.trans (hdiag t ht).1.symm, hnr.trans (hdiag t ht).2.symm⟩

end DifferentialGeometry.RicciFlow.LongTime
