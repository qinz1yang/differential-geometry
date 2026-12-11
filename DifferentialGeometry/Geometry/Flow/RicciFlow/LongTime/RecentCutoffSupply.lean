module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffArith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPrefixChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecentCutoffRadius

public section

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem tail_records_bound
    {Hs : ℕ → EventData.ObservedHistory.{u}} {ps : ℕ → CutoffParameters}
    (recs : ∀ m (i : Fin (Hs m).eventCount), GeometricCutoffRecord (Hs m) i (ps m))
    (r : ℕ → ℝ) (hr_nonneg : ∀ m, 0 ≤ r m) (hr_anti : Antitone r)
    (hpref : ∀ m, (Hs m).IsPrefixOf (Hs (m + 1)))
    (hpres : ∀ m (i : Fin (Hs m).eventCount),
      HEq (recs (m + 1) (i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hpref m)))).nominalRadius
        (recs m i).nominalRadius)
    (hrecent : ∀ k (i : Fin (Hs (k + 1)).eventCount),
      (Hs k).horizon < (Hs (k + 1)).time i.succ →
      ∀ h, (recs (k + 1) i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1))
    (k m : ℕ) (hkm : k + 1 ≤ m) :
    ∀ i : Fin (Hs m).eventCount, (Hs k).horizon < (Hs m).time i.succ →
      ∀ h, (recs m i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1) := by
  have ha : Antitone (fun k : ℕ => (1 / ((k : ℝ) + 2)) * r (k + 1)) := by
    intro m n hmn
    exact mul_le_mul (cutoffFactor_antitone hmn)
      (hr_anti (Nat.succ_le_succ hmn)) (hr_nonneg _) (by positivity)
  exact DifferentialGeometry.RicciFlow.Surgery.Topology.nominalRadius_le_of_prefixChain
    recs ha hpref hpres hrecent hkm

theorem neckRadius_band (ps : ℕ → CutoffParameters) (r : ℕ → ℝ)
    (hbefore : ∀ m t, t ≤ History.PreparedSpatialChain.activation m →
      (ps (m + 1)).neckRadius t = (ps m).neckRadius t)
    (hafter : ∀ m t, History.PreparedSpatialChain.activation m < t → (ps (m + 1)).neckRadius t = r (m + 1))
    (k m : ℕ) (hkm : k + 1 ≤ m) {t : ℝ}
    (hleft : History.PreparedSpatialChain.activation k < t) (hright : t ≤ History.PreparedSpatialChain.activation (k + 1)) :
    (ps m).neckRadius t = r (k + 1) := by
  induction m, hkm using Nat.le_induction with
  | base => exact hafter k t hleft
  | succ m hkm ih =>
    exact (hbefore m t (hright.trans (History.PreparedSpatialChain.activation_strictMono.monotone hkm))).trans ih

theorem neckRadius_band_of_compat (q : CutoffParameters) (ps : ℕ → CutoffParameters)
    (r : ℕ → ℝ)
    (hbefore : ∀ m t, t ≤ History.PreparedSpatialChain.activation m →
      (ps (m + 1)).neckRadius t = (ps m).neckRadius t)
    (hafter : ∀ m t, History.PreparedSpatialChain.activation m < t → (ps (m + 1)).neckRadius t = r (m + 1))
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.neckRadius t = (ps (n + 1)).neckRadius t)
    (k : ℕ) {t : ℝ} (hleft : History.PreparedSpatialChain.activation k < t) (hright : t ≤ History.PreparedSpatialChain.activation (k + 1)) :
    q.neckRadius t = r (k + 1) := by
  have hkt : (k : ℝ) < t := (nat_le_activation k).trans_lt hleft
  have hkceil : k ≤ Nat.ceil t := by exact_mod_cast hkt.le.trans (Nat.le_ceil t)
  have ht0 : 0 ≤ t := (History.PreparedSpatialChain.activation_pos k).le.trans hleft.le
  rw [hq (Nat.ceil t) t ⟨ht0, Nat.le_ceil t⟩]
  exact neckRadius_band ps r hbefore hafter k (Nat.ceil t + 1)
    (Nat.succ_le_succ hkceil) hleft hright

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem recentCutoffSupply_of_tailBound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) (r : ℕ → ℝ) (hr_pos : ∀ k, 0 < r k)
    (hband : ∀ (k : ℕ) (t : ℝ), History.PreparedSpatialChain.activation k < t → t ≤ History.PreparedSpatialChain.activation (k + 1) →
      q.neckRadius t = r (k + 1))
    (hrec : ∀ (k n : ℕ) (i : Fin (F.tower.history n).eventCount),
      Surgery.preparedSpatialHorizon k < (F.tower.history n).time i.succ →
      ∀ h, (records n i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1)) :
    RecentCutoffSupply records := by
  intro η hη
  refine ⟨History.PreparedSpatialChain.activation (Nat.ceil η⁻¹ + 1), History.PreparedSpatialChain.activation_pos _, ?_⟩
  intro t ht n i hi h
  obtain ⟨k, hNk, hleft, hright⟩ := exists_activation_band (Nat.ceil η⁻¹) t ht
  have hafter : Surgery.preparedSpatialHorizon k < (F.tower.history n).time i.succ := by
    have hhalf : History.PreparedSpatialChain.activation k / 2 < t / 2 := by linarith
    exact ((fullHorizon_lt_half_activation k).trans hhalf).trans_le hi.1
  calc (records n i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1) := hrec k n i hafter h
    _ ≤ η * r (k + 1) :=
        mul_le_mul_of_nonneg_right (cutoffFactor_le_of_ceil_le hη hNk) (hr_pos _).le
    _ = η * q.neckRadius t := by rw [hband k t hleft hright]

theorem observationTail_of_fullTail {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q)
    (Hs : ℕ → EventData.ObservedHistory.{u}) {ps : ℕ → CutoffParameters}
    (recs : ∀ m (i : Fin (Hs m).eventCount), GeometricCutoffRecord (Hs m) i (ps m))
    (r : ℕ → ℝ) (hr_nonneg : ∀ m, 0 ≤ r m) (hr_anti : Antitone r)
    (hhor : ∀ m, (Hs m).horizon = Surgery.preparedSpatialHorizon m)
    (hpref : ∀ m, (Hs m).IsPrefixOf (Hs (m + 1)))
    (hpres : ∀ m (i : Fin (Hs m).eventCount),
      HEq (recs (m + 1) (i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hpref m)))).nominalRadius
        (recs m i).nominalRadius)
    (hrecent : ∀ k (i : Fin (Hs (k + 1)).eventCount),
      (Hs k).horizon < (Hs (k + 1)).time i.succ →
      ∀ h, (recs (k + 1) i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1))
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
      ∃ j : Fin (Hs (n + 1)).eventCount,
        ((F.tower.history n).toHistory.event i).SamePresentation ((Hs (n + 1)).event j) ∧
        HEq (records n i).nominalRadius (recs (n + 1) j).nominalRadius)
    (k n : ℕ) (i : Fin (F.tower.history n).eventCount)
    (hafter : Surgery.preparedSpatialHorizon k < (F.tower.history n).time i.succ) :
    ∀ h, (records n i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1) := by
  obtain ⟨j, R, hnom⟩ := hbridge n i
  have htime : (F.tower.history n).time i.succ = (Hs (n + 1)).time j.succ := R.eventTime_eq
  have htn : (F.tower.history n).time i.succ ≤ (n : ℝ) := by
    have h1 := (F.tower.history n).time_strictMono.monotone (Fin.le_last i.succ)
    have h2 := (F.tower.history n).time_le_horizon
    rw [F.tower.horizon_eq n] at h2
    exact h1.trans h2
  have hkn : k ≤ n := by
    have hk1 := nat_le_fullHorizon_add_one k
    have hlt : (k : ℝ) < (n : ℝ) + 1 := by linarith
    have : k < n + 1 := by exact_mod_cast hlt
    omega
  have hfull := tail_records_bound recs r hr_nonneg hr_anti hpref hpres hrecent k (n + 1)
    (Nat.succ_le_succ hkn) j (by rw [hhor k, ← htime]; exact hafter)
  exact DifferentialGeometry.RicciFlow.Surgery.Topology.nominal_bound_of_samePresentation R _ _ hnom hfull

theorem restrict_event_samePresentation (K : EventData.ObservedHistory.{u})
    (a : Icc (0 : ℝ) K.horizon) (i : Fin (K.restrict a).eventCount) :
    ((K.restrict a).event i).SamePresentation
      (K.event (Fin.castLE (Nat.le_of_lt_succ (K.activeStage a).isLt) i)) :=
  EventData.MetricCutCapEvent.SamePresentation.refl _

theorem exists_event_samePresentation_of_restrict {H K : EventData.ObservedHistory.{u}}
    (a : Icc (0 : ℝ) K.horizon) (hsame : H.SamePresentation (K.restrict a))
    (i : Fin H.eventCount) :
    ∃ j : Fin K.eventCount, (H.event i).SamePresentation (K.event j) :=
  ⟨Fin.castLE (Nat.le_of_lt_succ (K.activeStage a).isLt) (Fin.cast hsame.count_eq i),
    (hsame.event_eq i).trans (restrict_event_samePresentation K a _)⟩

theorem recentCutoffSupply_of_accuracy {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) (hranti : AntitoneOn q.neckRadius (Ici 0))
    (haccuracy : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1)) :
    RecentCutoffSupply records := fun ε hε =>
  ⟨2 / ε, by positivity, fun _ ht n i hi h =>
    ((records n i).nominalRadius_lt_mul_of_accuracy_bound hranti haccuracy hε ht hi.1 h).le⟩

theorem recentCutoffSupply_of_chain {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (ps : ℕ → CutoffParameters)
    (recs : ∀ m (i : Fin (Hs m).eventCount), GeometricCutoffRecord (Hs m) i (ps m))
    (r : ℕ → ℝ) (hr_pos : ∀ k, 0 < r k) (hr_succ : ∀ m, r (m + 1) ≤ r m)
    (hhor : ∀ m, (Hs m).horizon = Surgery.preparedSpatialHorizon m)
    (hpref : ∀ m, (Hs m).IsPrefixOf (Hs (m + 1)))
    (hpres : ∀ m (i : Fin (Hs m).eventCount),
      HEq (recs (m + 1) (i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hpref m)))).nominalRadius
        (recs m i).nominalRadius)
    (hrecent : ∀ k (i : Fin (Hs (k + 1)).eventCount),
      (Hs k).horizon < (Hs (k + 1)).time i.succ →
      ∀ h, (recs (k + 1) i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1))
    (hbefore : ∀ m t, t ≤ History.PreparedSpatialChain.activation m →
      (ps (m + 1)).neckRadius t = (ps m).neckRadius t)
    (hafter : ∀ m t, History.PreparedSpatialChain.activation m < t → (ps (m + 1)).neckRadius t = r (m + 1))
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.neckRadius t = (ps (n + 1)).neckRadius t)
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
      ∃ j : Fin (Hs (n + 1)).eventCount,
        ((F.tower.history n).toHistory.event i).SamePresentation ((Hs (n + 1)).event j) ∧
        HEq (records n i).nominalRadius (recs (n + 1) j).nominalRadius) :
    RecentCutoffSupply records :=
  recentCutoffSupply_of_tailBound records r hr_pos
    (fun k _ hl hr => neckRadius_band_of_compat q ps r hbefore hafter hq k hl hr)
    (fun k n i hk => observationTail_of_fullTail records Hs recs r
      (fun m => (hr_pos m).le) (antitone_nat_of_succ_le hr_succ) hhor hpref hpres hrecent
      hbridge k n i hk)

end DifferentialGeometry.RicciFlow.LongTime
