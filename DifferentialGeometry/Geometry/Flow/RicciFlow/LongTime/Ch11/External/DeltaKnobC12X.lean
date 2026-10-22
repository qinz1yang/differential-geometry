import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedSuppliesFromAstraC11P2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.PBaseC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialLargerBallAccuracyPortC11P

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem chainDiagonal_delta_zero_C12X {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g) :
    (chainDiagonal_C11A S).delta 0 = (S.state 0).parameters.delta 0 := by
  change (S.state (Nat.ceil (0 : ℝ) + 1)).parameters.delta 0 = (S.state 0).parameters.delta 0
  rw [Nat.ceil_zero]
  exact ((S.successor 0).parameters_past 0 (by norm_num [preparedSpatialHorizon])).1

theorem chainDiagonal_delta_le_of_accuracy_C12X {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g) (δ₀ : ℝ) (hacc : ∀ n, S.accuracy n ≤ δ₀)
    (t : ℝ) (ht : 0 < t) : (chainDiagonal_C11A S).delta t ≤ δ₀ := by
  have hex : ∃ n : ℕ, t ≤ (3 : ℝ) ^ n :=
    ⟨Nat.ceil t, (Nat.le_ceil t).trans (nat_lt_three_pow (Nat.ceil t)).le⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, t ≤ (3 : ℝ) ^ n ∧ ∀ m : ℕ, m < n → ¬ t ≤ (3 : ℝ) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hlow : preparedSpatialHorizon n < t := by
    cases n with
    | zero => exact ht
    | succ n => exact lt_of_not_ge (hmin n (Nat.lt_succ_self n))
  exact (PreparedSpatialChain.diagonal_delta_eq_accuracy_on_block S n t hlow hn).trans_le (hacc n)

theorem eventDelta_of_accuracy_C12X {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase C P g)
    (δ₀ : ℝ) (hacc : ∀ n, S.accuracy n ≤ δ₀) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : CutoffParameters)
    (hdelta : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t) :
    ∀ n (i : Fin (F.tower.history n).eventCount),
      q.delta ((F.tower.history n).time i.succ) ≤ δ₀ := by
  intro n i
  have hpos : 0 < (F.tower.history n).time i.succ := by
    have h := (F.tower.history n).time_strictMono (Fin.succ_pos i)
    rwa [(F.tower.history n).time_zero] at h
  rw [hdelta _ hpos.le]
  exact chainDiagonal_delta_le_of_accuracy_C12X S δ₀ hacc _ hpos

theorem exists_prepared_chains_accuracy_le_C12X (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ (fixed : StaticCapScaffold) (C : ClosedBirthConstants),
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (S : PreparedSpatialChain pBase C P g),
      pBase.fixed = fixed ∧ ModelConstraintsSupply_C11E pBase εProf_C11E.{u} ∧
      capWindowRadius_C11E + 1 ≤ pBase.modelRadius ∧ ∀ n, S.accuracy n ≤ δ₀ := by
  obtain ⟨fixed, C, hex⟩ := exists_prepared_spatial_chains_from_initial_pBase_C12X.{u}
  refine ⟨fixed, C, fun P g => ?_⟩
  obtain ⟨pBase, base, hfixed, hprof, hrad, -, -, hS⟩ := hex P g
  obtain ⟨S, -, hfut⟩ := hS (fun _ _ _ _ => δ₀) (fun _ _ _ _ => hδ₀)
  refine ⟨pBase, S, hfixed, hprof, hrad, fun n => ?_⟩
  obtain ⟨_, _, -, -, -, hle⟩ := hfut n
  exact hle

theorem exists_w1_params_eventDelta_C12X {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g)
    (hP3 : CollarWindowSupply_C11E.{u} pBase)
    (hprof : ModelConstraintsSupply_C11E pBase εProf_C11E.{u})
    (δ₀ : ℝ) (hacc : ∀ n, S.accuracy n ≤ δ₀) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ),
      F.tower = S.tower ∧ ε = C.epsilon ∧
      (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
        q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t) ∧
      CanonicalConstantsSupply_C11S ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply_C11S records ∧
      CollarWindowSupply_C11E.{u} q ∧ ModelConstraintsSupply_C11E q εProf_C11E.{u} ∧
      ConeEpsilonSupply_C11E ε ∧
      ∀ n (i : Fin (F.tower.history n).eventCount),
        q.delta ((F.tower.history n).time i.succ) ≤ δ₀ := by
  obtain ⟨F, q, κ, records, ε, C1, C2, hTower, hε, hstat, hdelta, hconst, hκ, hκanti, hδanti,
    hρanti, hcan, hwin, hnc, hδlim, hrecent, hP3q, hprofq, hcone⟩ :=
    w1_params_of_preparedSpatialChain_C11P2 S hP3 hprof
  exact ⟨F, q, κ, records, ε, C1, C2, hTower, hε, hstat, hdelta, hconst, hκ, hκanti, hδanti,
    hρanti, hcan, hwin, hnc, hδlim, hrecent, hP3q, hprofq, hcone,
    eventDelta_of_accuracy_C12X S δ₀ hacc F q hdelta⟩

end DifferentialGeometry.RicciFlow.LongTime
