module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CompactPatchHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory

public section

section

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regularCrossing_samePresentation {P Q P' Q' : ThreeManifold.EventData.OrientedThreeStage.{u}}
    {a s a' s' : ℝ} {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F) {p : P.Carrier} {q : Q.Carrier} (h : E.RegularCrossing p q) :
    F.RegularCrossing (carrierHomeo R.incomingStage_eq p)
      (carrierHomeo R.outgoingStage_eq q) := by
  obtain ⟨hP, hQ, ha, hs, hd, hc, ht, -, -, -, -, hold, hch, -, hout⟩ := R
  subst hP hQ ha hs
  cases E
  cases F
  dsimp only at hd hc ht hold hch hout
  subst hd hc
  have ht' := eq_of_heq ht
  subst ht'
  have hold' := eq_of_heq hold
  subst hold'
  have hout' := eq_of_heq hout
  subst hout'
  have hch' := eq_of_heq hch
  subst hch'
  exact h

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem carrierHomeo_trans {A B C : ThreeManifold.EventData.OrientedThreeStage.{u}} (h1 : A = B) (h2 : B = C)
    (a : A.Carrier) :
    carrierHomeo (h1.trans h2) a = carrierHomeo h2 (carrierHomeo h1 a) := by
  subst h1; subst h2; rfl

namespace HistEmb

protected theorem trans {H K L : EventData.ObservedHistory.{u}} (E1 : HistEmb H K) (E2 : HistEmb K L) :
    HistEmb H L where
  le := E1.le.trans E2.le
  stage_eq j := (E1.stage_eq j).trans (E2.stage_eq (embIdx E1.le j))
  crossing i p q h := by
    have h2 := E2.crossing (Fin.castLE E1.le i) _ _ (E1.crossing i p q h)
    have e1 := carrierHomeo_trans (E1.stage_eq i.castSucc)
      (E2.stage_eq (embIdx E1.le i.castSucc)) p
    have e2 := carrierHomeo_trans (E1.stage_eq i.succ)
      (E2.stage_eq (embIdx E1.le i.succ)) q
    exact Eq.mpr (congrArg₂ (fun a b => (L.event (Fin.castLE (E1.le.trans E2.le) i)).RegularCrossing
      a b) e1 e2) h2
  time_eq j := (E1.time_eq j).trans (E2.time_eq (embIdx E1.le j))
  horizon_le := E1.horizon_le.trans E2.horizon_le
  beyond k hk := by
    by_cases hkk : k.val ≤ K.eventCount
    · have := E1.beyond ⟨k.val, Nat.lt_succ_of_le hkk⟩ hk
      rw [E2.time_eq] at this
      exact this
    · exact E1.horizon_le.trans_lt (E2.beyond k (by omega))

end HistEmb

theorem HistEmb.of_samePresentation {H K : EventData.ObservedHistory.{u}} (R : H.SamePresentation K) :
    HistEmb H K where
  le := R.count_eq.le
  stage_eq j := R.stage_eq j
  crossing i p q h := regularCrossing_samePresentation (R.event_eq i) h
  time_eq j := R.time_eq j
  horizon_le := R.horizon_eq.le
  beyond k hk := by
    have := k.isLt
    have h2 := R.count_eq
    omega

theorem HistEmb.restrict (K : EventData.ObservedHistory.{u}) (a : Icc (0 : ℝ) K.horizon) :
    HistEmb (K.restrict a) K where
  le := Nat.le_of_lt_succ (K.activeStage a).isLt
  stage_eq _ := rfl
  crossing _ _ _ h := h
  time_eq _ := rfl
  horizon_le := a.2.2
  beyond k hk := by
    by_contra hcon
    have h1 : K.time k ≤ a.1 := not_lt.mp hcon
    have h2 := K.le_activeStage a k h1
    have h3 : (K.restrict a).eventCount = (K.activeStage a).val := rfl
    rw [Fin.le_iff_val_le_val] at h2
    omega

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem HistEmb.tower (T : ObservationTower P g) (n N : ℕ) (hnN : n ≤ N) :
    HistEmb (T.history n) (T.history N) :=
  (HistEmb.of_samePresentation (T.integer_restrict n N hnN).symm).trans
    (HistEmb.restrict (T.history N) ⟨(n : ℝ), Nat.cast_nonneg n, by
      rw [T.horizon_eq]; exact_mod_cast hnN⟩)

theorem HistEmb.activeStage {H K : EventData.ObservedHistory.{u}} (E : HistEmb H K)
    (t : Icc (0 : ℝ) H.horizon) :
    embIdx E.le (H.activeStage t) =
      K.activeStage ⟨t.1, t.2.1, t.2.2.trans E.horizon_le⟩ := by
  symm
  apply K.activeStage_eq_of_maximal
  · rw [← E.time_eq]; exact H.activeStage_time_le t
  · intro k hk
    by_cases hkk : H.eventCount < k.val
    · have := E.beyond k hkk
      exact absurd (this.trans_le hk) (not_lt.mpr t.2.2)
    · let k0 : Fin (H.eventCount + 1) := ⟨k.val, Nat.lt_succ_of_le (not_lt.mp hkk)⟩
      have hk0 : embIdx E.le k0 = k := Fin.ext rfl
      have : H.time k0 ≤ t.1 := by rw [E.time_eq k0, hk0]; exact hk
      have := H.le_activeStage t k0 this
      rw [← hk0]
      exact (Fin.castLE_le_castLE_iff (Nat.succ_le_succ E.le)).mpr this

end DifferentialGeometry.RicciFlow.LongTime
