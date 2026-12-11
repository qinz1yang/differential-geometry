module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryExtension

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open Set DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem eventCount_le_of_isPrefixOf {H J : EventData.ObservedHistory.{u}}
    (hp : H.IsPrefixOf J) : H.eventCount ≤ J.eventCount := by
  rw [← hp.presentation.count_eq]
  exact Nat.le_of_lt_succ (J.activeStage _).isLt

theorem nominal_bound_of_samePresentation
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' bound : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F)
    (f : Nonempty E.transition.trace.tubes.Index → ℝ)
    (f' : Nonempty F.transition.trace.tubes.Index → ℝ)
    (hf : HEq f f') (hbound : ∀ h, f' h ≤ bound) :
    ∀ h, f h ≤ bound := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  cases E
  cases F
  cases R.discarded_eq
  cases R.capped_eq
  cases eq_of_heq R.transition_heq
  cases eq_of_heq hf
  exact hbound

theorem nominalRadius_le_of_prefix
    {H J : EventData.ObservedHistory.{u}} {pH pJ : CutoffParameters}
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i pH)
    (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J i pJ)
    (hp : H.IsPrefixOf J) (hn : H.eventCount ≤ J.eventCount)
    (hrecords : ∀ i : Fin H.eventCount,
      HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius)
    {cut bound : ℝ}
    (hbound : ∀ i : Fin H.eventCount, cut < H.time i.succ →
      ∀ h, (old i).nominalRadius h ≤ bound)
    (i : Fin J.eventCount) (hpast : J.time i.succ ≤ H.horizon)
    (hafter : cut < J.time i.succ) :
    ∀ h, (records i).nominalRadius h ≤ bound := by
  let a : Icc (0 : ℝ) J.horizon := ⟨H.horizon, H.horizon_nonneg, hp.horizon_le⟩
  have hi : i.val < (J.restrict a).eventCount :=
    (J.event_reached_iff a i).mp hpast
  let iR : Fin (J.restrict a).eventCount := ⟨i.val, hi⟩
  let j : Fin H.eventCount := Fin.cast hp.presentation.count_eq iR
  have hj : j.castLE hn = i := Fin.ext rfl
  have hE : (J.event i).SamePresentation (H.event j) :=
    hp.presentation.event_eq iR
  have hnom : HEq (records i).nominalRadius (old j).nominalRadius := by
    have key : ∀ i' : Fin J.eventCount, i' = j.castLE hn →
        HEq (records i').nominalRadius (old j).nominalRadius := by
      intro i' h
      subst h
      exact hrecords j
    exact key i hj.symm
  exact nominal_bound_of_samePresentation hE _ _ hnom
    (hbound j (by rw [← hE.eventTime_eq]; exact hafter))

theorem nominalRadius_le_of_prefixChain
    {Hs : ℕ → EventData.ObservedHistory.{u}} {ps : ℕ → CutoffParameters}
    (recs : ∀ m (i : Fin (Hs m).eventCount), GeometricCutoffRecord (Hs m) i (ps m))
    {a : ℕ → ℝ} (ha : Antitone a)
    (hpref : ∀ m, (Hs m).IsPrefixOf (Hs (m + 1)))
    (hpres : ∀ m (i : Fin (Hs m).eventCount),
      HEq (recs (m + 1) (i.castLE (eventCount_le_of_isPrefixOf (hpref m)))).nominalRadius
        (recs m i).nominalRadius)
    (hnew : ∀ k (i : Fin (Hs (k + 1)).eventCount),
      (Hs k).horizon < (Hs (k + 1)).time i.succ →
      ∀ h, (recs (k + 1) i).nominalRadius h ≤ a k)
    {k m : ℕ} (hkm : k + 1 ≤ m) :
    ∀ i : Fin (Hs m).eventCount, (Hs k).horizon < (Hs m).time i.succ →
      ∀ h, (recs m i).nominalRadius h ≤ a k := by
  induction m, hkm using Nat.le_induction with
  | base => exact hnew k
  | succ m hkm ih =>
    intro i hafter
    by_cases hpast : (Hs (m + 1)).time i.succ ≤ (Hs m).horizon
    · exact nominalRadius_le_of_prefix (recs m) (recs (m + 1)) (hpref m)
        (eventCount_le_of_isPrefixOf (hpref m)) (hpres m) ih i hpast hafter
    · intro h
      have hnew' := hnew m i (lt_of_not_ge hpast) h
      have hkm' : k ≤ m := (Nat.le_succ k).trans hkm
      exact hnew'.trans (ha hkm')

end DifferentialGeometry.RicciFlow.Surgery.Topology
