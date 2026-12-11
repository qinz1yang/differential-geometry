module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordSplicingPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem canonicalWindowsSupply_of_heq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) (p : ℕ → CutoffParameters)
    (old : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    (hfixed : ∀ n, q.fixed = (p n).fixed ∧ q.modelRadius = (p n).modelRadius ∧
      q.modelOrder = (p n).modelOrder ∧ q.modelAccuracy = (p n).modelAccuracy)
    (hbridge : ∀ n i, HEq (records n i).static (old n i).static)
    (hwin : ∀ n i b, ((old n i).static b).hasCanonicalWindow) :
    CanonicalWindowsSupply records := fun n i =>
  EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
    rfl rfl rfl rfl HEq.rfl (hfixed n).1 (hfixed n).2.1 (hfixed n).2.2.1 (hfixed n).2.2.2
    (old n i).static (records n i).static (hbridge n i) (hwin n i)

def diagonalRecords {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (old : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    (hstatic : ∀ n, (p n).fixed = (p 0).fixed ∧ (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧ (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (htime : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).toHistory.time i.succ ≤ (n : ℝ)) :
    CutoffRecords F (CutoffParameters.diagonal p) :=
  fun n i => (old n i).diagonalParameters (hstatic n) hcompat (htime n i)

theorem canonicalWindowsSupply_of_diagonal {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (old : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    (hwin : ∀ n i b, ((old n i).static b).hasCanonicalWindow)
    (hstatic : ∀ n, (p n).fixed = (p 0).fixed ∧ (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧ (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (htime : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).toHistory.time i.succ ≤ (n : ℝ)) :
    CanonicalWindowsSupply (diagonalRecords F p old hstatic hcompat htime) :=
  fun n i =>
  EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
    rfl rfl rfl rfl HEq.rfl (hstatic n).1.symm (hstatic n).2.1.symm (hstatic n).2.2.1.symm
    (hstatic n).2.2.2.1.symm (old n i).static
    ((old n i).diagonalParameters (hstatic n) hcompat (htime n i)).static
    ((old n i).diagonalParameters_preserves (hstatic n) hcompat (htime n i)).2.2.2.2 (hwin n i)

theorem canonicalWindowsSupply_restrictModelWindow {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) (hwin : CanonicalWindowsSupply records)
    {D ε : ℝ} {m : ℕ} (hD : 0 < D) (hDq : D ≤ q.modelRadius) (hm : m ≤ q.modelOrder)
    (hε : q.modelAccuracy ≤ ε)
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1) :
    CanonicalWindowsSupply (F := F)
      (q := q.withModelWindow D m ε hD (q.modelAccuracy_pos.trans_le hε))
      (fun n i => (records n i).restrictModelWindow (hwin n i) hD hDq hm hε) :=
  fun n i b =>
    (records n i).hasCanonicalWindow_restrictModelWindow (hwin n i) hD hDq hm hε hcap b

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.hasCanonicalCutoffRecords_appendEvent_spliceAfter
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hfuture : H.horizon < s) {p₀ q : CutoffParameters} {δ₀ ρ₀ : ℝ}
    (hH : H.hasCanonicalCutoffRecords p₀ δ₀ ρ₀)
    (new : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory
      (Fin.last H.eventCount) q)
    (hstatic : q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
      q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
      q.recenterConstant = p₀.recenterConstant)
    (hnew : ∀ b, (new.static b).hasCanonicalWindow)
    (hδnew : q.delta s ≤ δ₀) (hρnew : q.neckRadius s ≤ ρ₀) :
    (H.appendEvent hs E hinit).hasCanonicalCutoffRecords p₀ δ₀ ρ₀ := by
  obtain ⟨p, old, hold⟩ :=
    (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δ₀ ρ₀).1 hH
  obtain ⟨R, hR, -⟩ :=
    H.exists_isCanonicalCutoffRecordFamily_appendEvent_spliceAfter hs E hinit hfuture
      old hold new hstatic hnew hδnew hρnew
  exact ((H.appendEvent hs E hinit
    ).hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δ₀ ρ₀).2 ⟨_, R, hR⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
