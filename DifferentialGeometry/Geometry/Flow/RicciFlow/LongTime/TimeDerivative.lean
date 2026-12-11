module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSuppliesFromAstra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.DiagonalDerivativePort

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem diagonal_neckRadius_of_prefix {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hpref : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t) :
    ∀ v : ℝ, 0 ≤ v → q.neckRadius v =
      (CutoffParameters.diagonal (fun m => (S.observation m).parameters)).neckRadius v :=
  fun v hv => hpref (Nat.ceil v) v ⟨hv, Nat.le_ceil v⟩

theorem timeDerivativeSupply_of_astra {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower)
    (q : CutoffParameters) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hdiagonal : ∀ v : ℝ, 0 ≤ v → q.neckRadius v =
      (CutoffParameters.diagonal (fun m => (S.observation m).parameters)).neckRadius v) :
    TimeDerivativeSupply F q.neckRadius C.Ctime :=
  timeDerivativeSupply_of_diagonal F q.neckRadius C.Ctime
    (History.PreparedSpatialChain.scalar_time_derivative_at_diagonal_threshold S εcut Dcut mcut W
      hshift hoffset F hTower q hanti hdiagonal)

theorem exists_w1_params_timeDerivative {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords F q) (ε C1 C2 : ℝ),
      F.tower = S.tower ∧ ε = C.epsilon ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t) ∧
      CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
      CollarWindowSupply.{u} q ∧ ModelConstraintsSupply q εProf.{u} ∧
      ConeEpsilonSupply ε ∧ TimeDerivativeSupply F q.neckRadius C.Ctime := by
  obtain ⟨F, q, κ, records, hTower, hstatic, hκ, hκanti, hδanti, hρanti, hpref, -, hcan, hwin,
    hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  obtain ⟨hfixed, hrad, hord, hacc, -⟩ := hstatic
  refine ⟨F, q, κ, records, C.epsilon, max C.C1s C.Cbirth,
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)), hTower, rfl, ⟨hfixed, hrad, hord, hacc⟩, fun t ht => ?_,
    canonicalConstantsSupply_of_closedBirthConstants C, hκ, hκanti, hδanti, hρanti,
    hcan, hwin, hnc, hδlim, hrecent, collarWindowSupply_of_static hfixed hrad hP3,
    modelConstraintsSupply_of_static hacc hord hrad hprof,
    coneEpsilonSupply_of_closedBirth C,
    timeDerivativeSupply_of_astra S εcut Dcut mcut W hshift hoffset F hTower q hρanti
      (diagonal_neckRadius_of_prefix S q (fun n t ht => (hpref n t ht).2.1))⟩
  change q.delta t = ((S.observation (Nat.ceil t)).parameters).delta t
  exact (hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩).1

end DifferentialGeometry.RicciFlow.LongTime
