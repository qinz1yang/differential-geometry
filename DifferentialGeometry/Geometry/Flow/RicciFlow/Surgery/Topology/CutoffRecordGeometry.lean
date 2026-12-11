module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Analysis.Calculus.PrefixCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordSplicingPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import Mathlib.MeasureTheory.Measure.Continuity
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LipschitzImagePort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventRetainedVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffCollapseBands
public import DifferentialGeometry.Geometry.Neck.StaticCapDistance
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingRoom
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventRetainedInterior

@[expose] public section

section CutoffAccuracyGluingPortSource

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters

theorem diagonal_delta_antitone (p : ℕ → CutoffParameters)
    (hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p n).delta t)
    (hanti : ∀ n : ℕ, AntitoneOn (p n).delta (Icc (0 : ℝ) (n : ℝ))) :
    AntitoneOn (diagonal p).delta (Ici 0) :=
  DifferentialGeometry.Analysis.Calculus.antitoneOn_diagonal
    (p := fun n => (p n).delta) hcompat hanti

theorem spliceAfter_delta_antitone (p q : CutoffParameters) (T : ℝ)
    (hp : AntitoneOn p.delta (Icc 0 T))
    (hq : AntitoneOn q.delta (Ici T))
    (hjoin : q.delta T ≤ p.delta T) :
    AntitoneOn (p.spliceAfter q T).delta (Ici 0) := by
  intro s hs t ht hst
  change (if t ≤ T then p.delta t else q.delta t) ≤
    if s ≤ T then p.delta s else q.delta s
  by_cases hsT : s ≤ T
  · by_cases htT : t ≤ T
    · rw [ite_eq_left htT, ite_eq_left hsT]
      exact hp ⟨hs, hsT⟩ ⟨ht, htT⟩ hst
    · rw [ite_eq_right htT, ite_eq_left hsT]
      have hTt : T ≤ t := (lt_of_not_ge htT).le
      exact (hq (show T ∈ Ici T from le_refl T) hTt hTt).trans
        (hjoin.trans (hp ⟨hs, hsT⟩ ⟨hs.trans hsT, le_rfl⟩ hsT))
  · have hTt : T < t := (lt_of_not_ge hsT).trans_le hst
    rw [ite_eq_right (not_le.mpr hTt), ite_eq_right hsT]
    exact hq (lt_of_not_ge hsT).le hTt.le hst

end DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem affine_future_delta_budget
    {H K J : RetainedCoreHistory.{u}}
    (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
      (Fin.last K.eventCount))
    (pH pK : CutoffParameters) {d : ℝ}
    (hcut : ∀ i : Fin K.eventCount, pK.delta (K.time i.succ) ≤ d) :
    let q := pH.spliceAfter
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
    ∀ j : Fin J.eventCount, H.horizon < J.time j.succ →
      q.delta (J.time j.succ) ≤ d := by
  dsimp only
  intro j hfuture
  have hcount := A.count_eq
  have hboundary : H.eventCount < J.eventCount + 1 := by omega
  have hzero : J.time ⟨H.eventCount, hboundary⟩ = H.time (Fin.last H.eventCount) := by
    have h := A.time_eq 0
    change J.time ⟨H.eventCount, hboundary⟩ =
      K.time 0 + H.time (Fin.last H.eventCount) at h
    simpa only [K.time_zero, zero_add] using h
  have hj : H.eventCount ≤ j.val := by
    by_contra h
    have hle : j.succ ≤ (⟨H.eventCount, hboundary⟩ : Fin (J.eventCount + 1)) := by
      change j.val + 1 ≤ H.eventCount
      omega
    have hpast := (J.time_strictMono.monotone hle).trans
      (hzero.trans_le H.time_le_horizon)
    exact (not_le_of_gt hfuture) hpast
  let i : Fin K.eventCount := ⟨j.val - H.eventCount, by omega⟩
  have he : A.eventIndex i = j := by
    apply Fin.ext
    change H.eventCount + (j.val - H.eventCount) = j.val
    omega
  have htime : J.time j.succ = K.time i.succ + H.time (Fin.last H.eventCount) := by
    rw [← he]
    exact A.time_eq i.succ
  rw [(pH.spliceAfter_eval_of_lt
    (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) hfuture).1,
    htime]
  exact ((translateCutoffParameters_eval pK (H.time (Fin.last H.eventCount))
    (K.time i.succ) (K.toHistory.time_nonneg _)).1).trans_le (hcut i)

theorem exists_prescribed_accuracy_records_at_join
    {H K J : RetainedCoreHistory.{u}}
    (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
      (Fin.last K.eventCount))
    (pH pK : CutoffParameters) {d : ℝ} (hd : 0 < d) (hdone : d < 1)
    (hanti : AntitoneOn pH.delta (Icc 0 H.horizon))
    (hjoin : d ≤ pH.delta H.horizon)
    (hcut : ∀ i : Fin K.eventCount, pK.delta (K.time i.succ) ≤ d) :
    let q := pH.spliceAfter
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
    let p := q.spliceAfter { q with delta := fun _ => d,
                                    delta_pos := fun _ _ => hd,
                                    delta_lt_one := fun _ _ => hdone } H.horizon
    AntitoneOn p.delta (Ici 0) ∧ p.neckRadius = q.neckRadius ∧
      p.protectedRadius = q.protectedRadius ∧
      (∀ t : ℝ, t ≤ H.horizon → p.delta t = pH.delta t ∧
        p.neckRadius t = pH.neckRadius t ∧ p.protectedRadius t = pH.protectedRadius t) ∧
      (∀ t : ℝ, H.horizon < t → p.delta t = d) ∧
      ∀ R : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q,
        (∀ i b, ((R i).static b).hasCanonicalWindow) →
        ∃ S : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i p,
          (∀ i, (S i).nominalRadius = (R i).nominalRadius ∧
            (S i).delta = (R i).delta ∧ (S i).order = (R i).order ∧
            HEq (S i).neck (R i).neck ∧ HEq (S i).backward (R i).backward ∧
            HEq (S i).static (R i).static) ∧
          ∀ i b, ((S i).static b).hasCanonicalWindow := by
  classical
  dsimp only
  let q := pH.spliceAfter
    (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
  let future : CutoffParameters := { q with delta := fun _ => d,
                                            delta_pos := fun _ _ => hd,
                                            delta_lt_one := fun _ _ => hdone }
  let p := q.spliceAfter future H.horizon
  have hneck : p.neckRadius = q.neckRadius := by
    funext t
    simp only [p, future, CutoffParameters.spliceAfter, ite_self]
  have hprotected : p.protectedRadius = q.protectedRadius := by
    funext t
    simp only [p, future, CutoffParameters.spliceAfter, ite_self]
  have hpast := fun t (ht : t ≤ H.horizon) =>
    pH.spliceAfter_eval_of_le
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) ht
  have hqanti : AntitoneOn q.delta (Icc 0 H.horizon) := by
    intro s hs t ht hst
    rw [(hpast t ht.2).1, (hpast s hs.2).1]
    exact hanti hs ht hst
  have hboundary : future.delta H.horizon ≤ q.delta H.horizon := by
    rw [(hpast H.horizon le_rfl).1]
    exact hjoin
  refine ⟨q.spliceAfter_delta_antitone future H.horizon hqanti
    (fun _ _ _ _ _ => le_rfl) hboundary, hneck, hprotected, ?_, ?_, ?_⟩
  · intro t ht
    have h := q.spliceAfter_eval_of_le future ht
    exact ⟨h.1.trans (hpast t ht).1, h.2.1.trans (hpast t ht).2.1,
      h.2.2.trans (hpast t ht).2.2⟩
  · intro t ht
    exact (q.spliceAfter_eval_of_lt future ht).1
  · intro R hwin
    have hbudget : ∀ i : Fin J.eventCount,
        q.delta (J.time i.succ) ≤ p.delta (J.time i.succ) := by
      intro i
      by_cases hi : J.time i.succ ≤ H.horizon
      · exact ((q.spliceAfter_eval_of_le future hi).1).symm.le
      · have hfuture := lt_of_not_ge hi
        rw [(q.spliceAfter_eval_of_lt future hfuture).1]
        exact affine_future_delta_budget A pH pK hcut i hfuture
    have hnew := fun i => (R i).exists_of_delta_le_of_neckRadius_le (q := p)
      (hbudget i) (congrFun hneck _).symm.le (congrFun hprotected _).symm
      rfl rfl rfl rfl rfl
    choose S hS using hnew
    refine ⟨S, hS, ?_⟩
    intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
      rfl rfl rfl rfl HEq.rfl rfl rfl rfl rfl
      (R i).static (S i).static (hS i).2.2.2.2.2 (hwin i)

end DifferentialGeometry.RicciFlow.Surgery
end
end CutoffAccuracyGluingPortSource

section CutoffRecordCanonicalRadiusPortSource

set_option autoImplicit false
noncomputable section
open Set
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem affine_future_neckRadius_budget
    {H K J : RetainedCoreHistory.{u}}
    (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
      (Fin.last K.eventCount))
    (pH pK : CutoffParameters) {ρ : ℝ}
    (hcut : ∀ i : Fin K.eventCount, pK.neckRadius (K.time i.succ) ≤ ρ) :
    let q := pH.spliceAfter
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
    ∀ j : Fin J.eventCount, H.horizon < J.time j.succ →
      q.neckRadius (J.time j.succ) ≤ ρ := by
  dsimp only
  intro j hfuture
  have hcount := A.count_eq
  have hboundary : H.eventCount < J.eventCount + 1 := by omega
  have hzero : J.time ⟨H.eventCount, hboundary⟩ = H.time (Fin.last H.eventCount) := by
    have h := A.time_eq 0
    change J.time ⟨H.eventCount, hboundary⟩ =
      K.time 0 + H.time (Fin.last H.eventCount) at h
    simpa only [K.time_zero, zero_add] using h
  have hj : H.eventCount ≤ j.val := by
    by_contra h
    have hle : j.succ ≤ (⟨H.eventCount, hboundary⟩ : Fin (J.eventCount + 1)) := by
      change j.val + 1 ≤ H.eventCount
      omega
    have hpast := (J.time_strictMono.monotone hle).trans
      (hzero.trans_le H.time_le_horizon)
    exact (not_le_of_gt hfuture) hpast
  let i : Fin K.eventCount := ⟨j.val - H.eventCount, by omega⟩
  have he : A.eventIndex i = j := by
    apply Fin.ext
    change H.eventCount + (j.val - H.eventCount) = j.val
    omega
  have htime : J.time j.succ = K.time i.succ + H.time (Fin.last H.eventCount) := by
    rw [← he]
    exact A.time_eq i.succ
  rw [(pH.spliceAfter_eval_of_lt
    (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) hfuture).2.1,
    htime]
  exact ((translateCutoffParameters_eval pK (H.time (Fin.last H.eventCount))
    (K.time i.succ) (K.toHistory.time_nonneg _)).2.1).trans_le (hcut i)

theorem exists_canonical_radius_records_at_join
    {H K J : RetainedCoreHistory.{u}}
    (A : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
      (Fin.last K.eventCount))
    (pH pK : CutoffParameters) {ρ : ℝ} (hρ : 0 < ρ)
    (hanti : AntitoneOn pH.neckRadius (Icc 0 H.horizon))
    (hjoin : ρ ≤ pH.neckRadius H.horizon)
    (hcut : ∀ i : Fin K.eventCount, pK.neckRadius (K.time i.succ) ≤ ρ) :
    let q := pH.spliceAfter
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
    let p := q.spliceAfter
      { q with neckRadius := fun _ => ρ, neckRadius_pos := fun _ _ => hρ } H.horizon
    AntitoneOn p.neckRadius (Ici 0) ∧ p.delta = q.delta ∧
      p.protectedRadius = q.protectedRadius ∧
      (∀ t : ℝ, t ≤ H.horizon → p.delta t = pH.delta t ∧
        p.neckRadius t = pH.neckRadius t ∧ p.protectedRadius t = pH.protectedRadius t) ∧
      (∀ t : ℝ, H.horizon < t → p.neckRadius t = ρ) ∧
      ∀ R : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q,
        (∀ i b, ((R i).static b).hasCanonicalWindow) →
        ∃ S : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i p,
          (∀ i, (S i).nominalRadius = (R i).nominalRadius ∧
            (S i).delta = (R i).delta ∧ (S i).order = (R i).order ∧
            HEq (S i).neck (R i).neck ∧ HEq (S i).backward (R i).backward ∧
            HEq (S i).static (R i).static) ∧
          ∀ i b, ((S i).static b).hasCanonicalWindow := by
  classical
  dsimp only
  let q := pH.spliceAfter
    (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon
  let future : CutoffParameters :=
    { q with neckRadius := fun _ => ρ, neckRadius_pos := fun _ _ => hρ }
  let p := q.spliceAfter future H.horizon
  have hδ : p.delta = q.delta := by
    funext t
    simp only [p, future, CutoffParameters.spliceAfter, ite_self]
  have hprotected : p.protectedRadius = q.protectedRadius := by
    funext t
    simp only [p, future, CutoffParameters.spliceAfter, ite_self]
  have hpast := fun t (ht : t ≤ H.horizon) =>
    pH.spliceAfter_eval_of_le
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) ht
  have hqanti : AntitoneOn q.neckRadius (Icc 0 H.horizon) := by
    intro s hs t ht hst
    rw [(hpast t ht.2).2.1, (hpast s hs.2).2.1]
    exact hanti hs ht hst
  have hboundary : future.neckRadius H.horizon ≤ q.neckRadius H.horizon := by
    rw [(hpast H.horizon le_rfl).2.1]
    exact hjoin
  refine ⟨q.spliceAfter_neckRadius_antitone future H.horizon hqanti
    (fun _ _ _ _ _ => le_rfl) hboundary, hδ, hprotected, ?_, ?_, ?_⟩
  · intro t ht
    have h := q.spliceAfter_eval_of_le future ht
    exact ⟨h.1.trans (hpast t ht).1, h.2.1.trans (hpast t ht).2.1,
      h.2.2.trans (hpast t ht).2.2⟩
  · intro t ht
    exact (q.spliceAfter_eval_of_lt future ht).2.1
  · intro R hwin
    have hbudget : ∀ i : Fin J.eventCount,
        q.neckRadius (J.time i.succ) ≤ p.neckRadius (J.time i.succ) := by
      intro i
      by_cases hi : J.time i.succ ≤ H.horizon
      · exact ((q.spliceAfter_eval_of_le future hi).2.1).symm.le
      · have hfuture := lt_of_not_ge hi
        rw [(q.spliceAfter_eval_of_lt future hfuture).2.1]
        exact affine_future_neckRadius_budget A pH pK hcut i hfuture
    have hnew := fun i => (R i).exists_of_delta_le_of_neckRadius_le (q := p)
      (congrFun hδ _).symm.le (hbudget i) (congrFun hprotected _).symm
      rfl rfl rfl rfl rfl
    choose S hS using hnew
    refine ⟨S, hS, ?_⟩
    intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
      rfl rfl rfl rfl HEq.rfl rfl rfl rfl rfl
      (R i).static (S i).static (hS i).2.2.2.2.2 (hwin i)

end DifferentialGeometry.RicciFlow.Surgery
end
end CutoffRecordCanonicalRadiusPortSource

section BasicSource

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace CutoffParameters

def withModelWindow (p : CutoffParameters) (D : ℝ) (m : ℕ) (ε : ℝ)
    (hD : 0 < D) (hε : 0 < ε) : CutoffParameters := {
  p with
  modelRadius := D
  modelRadius_pos := hD
  modelOrder := m
  modelAccuracy := ε
  modelAccuracy_pos := hε }

variable (p : CutoffParameters) (D : ℝ) (m : ℕ) (ε : ℝ) (hD : 0 < D) (hε : 0 < ε)

@[simp] theorem withModelWindow_delta :
    (p.withModelWindow D m ε hD hε).delta = p.delta := rfl

@[simp] theorem withModelWindow_neckRadius :
    (p.withModelWindow D m ε hD hε).neckRadius = p.neckRadius := rfl

@[simp] theorem withModelWindow_protectedRadius :
    (p.withModelWindow D m ε hD hε).protectedRadius = p.protectedRadius := rfl

@[simp] theorem withModelWindow_fixed :
    (p.withModelWindow D m ε hD hε).fixed = p.fixed := rfl

@[simp] theorem withModelWindow_modelRadius :
    (p.withModelWindow D m ε hD hε).modelRadius = D := rfl

@[simp] theorem withModelWindow_modelOrder :
    (p.withModelWindow D m ε hD hε).modelOrder = m := rfl

@[simp] theorem withModelWindow_modelAccuracy :
    (p.withModelWindow D m ε hD hε).modelAccuracy = ε := rfl

@[simp] theorem withModelWindow_recenterConstant :
    (p.withModelWindow D m ε hD hε).recenterConstant = p.recenterConstant := rfl

end CutoffParameters

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
  {D ε : ℝ} {m : ℕ}

def restrictModelWindow (R : GeometricCutoffRecord H i p)
    (hR : ∀ b, (R.static b).hasCanonicalWindow)
    (hD : 0 < D) (hDp : D ≤ p.modelRadius) (hm : m ≤ p.modelOrder)
    (hε : p.modelAccuracy ≤ ε) :
    GeometricCutoffRecord H i
      (p.withModelWindow D m ε hD (p.modelAccuracy_pos.trans_le hε)) := {
  R with
  order_lower := fun α =>
    (max_le_max (Nat.add_le_add_right hm 6)
      (le_refl (2 * ⌊(R.delta α)⁻¹⌋₊ + 4))).trans (R.order_lower α)
  static := fun b => (R.static b).restrictCanonicalWindow (hR b) hD hDp hm hε }

variable (R : GeometricCutoffRecord H i p)
  (hR : ∀ b, (R.static b).hasCanonicalWindow)
  (hD : 0 < D) (hDp : D ≤ p.modelRadius) (hm : m ≤ p.modelOrder)
  (hε : p.modelAccuracy ≤ ε)

@[simp] theorem restrictModelWindow_nominalRadius :
    (R.restrictModelWindow hR hD hDp hm hε).nominalRadius = R.nominalRadius := rfl

@[simp] theorem restrictModelWindow_delta :
    (R.restrictModelWindow hR hD hDp hm hε).delta = R.delta := rfl

@[simp] theorem restrictModelWindow_order :
    (R.restrictModelWindow hR hD hDp hm hε).order = R.order := rfl

@[simp] theorem restrictModelWindow_neck :
    (R.restrictModelWindow hR hD hDp hm hε).neck = R.neck := rfl

@[simp] theorem restrictModelWindow_backward :
    (R.restrictModelWindow hR hD hDp hm hε).backward = R.backward := rfl

@[simp] theorem restrictModelWindow_static (b : (H.event i).RetainedBoundaryIndex) :
    (R.restrictModelWindow hR hD hDp hm hε).static b =
      (R.static b).restrictCanonicalWindow (hR b) hD hDp hm hε := rfl

@[simp] theorem restrictModelWindow_static_neck (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).neck = (R.static b).neck := rfl

@[simp] theorem restrictModelWindow_static_Output (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.Output =
      (R.static b).witness.Output := rfl

@[simp] theorem restrictModelWindow_static_metric (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.metric =
      (R.static b).witness.metric := rfl

@[simp] theorem restrictModelWindow_static_inclusion (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).inclusion =
      (R.static b).inclusion := rfl

@[simp] theorem restrictModelWindow_static_cap (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.cap =
      (R.static b).witness.cap := rfl

@[simp] theorem restrictModelWindow_static_retained (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.retained =
      (R.static b).witness.retained := rfl

@[simp] theorem restrictModelWindow_static_collapse (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.collapse =
      (R.static b).witness.collapse := rfl

theorem restrictModelWindow_static_window
    (b : (H.event i).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).window x =
      (R.static b).window
        ⟨x.val, x.property.trans_le (add_le_add hDp (le_refl 1))⟩ := rfl

@[simp] theorem restrictModelWindow_static_windowMetric
    (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.windowMetric =
      (R.static b).witness.windowMetric.restrictOpenOfSubset
        (fun _ hx => hx.trans_le (add_le_add hDp (le_refl 1)) :
          DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D ≤ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius) := rfl

theorem hasCanonicalWindow_restrictModelWindow
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1) (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).hasCanonicalWindow :=
  (R.static b).hasCanonicalWindow_restrictCanonicalWindow (hR b) hD hDp hm hε hcap

end GeometricCutoffRecord

namespace RetainedCoreHistory

theorem IsCanonicalCutoffRecordFamily.restrictModelWindow
    {H : RetainedCoreHistory.{u}} {p₀ p : CutoffParameters} {δbound ρbound : ℝ}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (hrec : H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records)
    {D ε : ℝ} {m : ℕ} (hD : 0 < D) (hDp : D ≤ p.modelRadius)
    (hm : m ≤ p.modelOrder) (hε : p.modelAccuracy ≤ ε)
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1) :
    H.IsCanonicalCutoffRecordFamily
      (p₀.withModelWindow D m ε hD (p.modelAccuracy_pos.trans_le hε)) δbound ρbound
      (fun i => (records i).restrictModelWindow (hrec.2.2.2.2.2.1 i) hD hDp hm hε) := by
  refine ⟨hrec.1, rfl, rfl, rfl, hrec.2.2.2.2.1, ?_,
    hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2⟩
  intro i b
  exact (records i).hasCanonicalWindow_restrictModelWindow
    (hrec.2.2.2.2.2.1 i) hD hDp hm hε hcap b

end RetainedCoreHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end BasicSource

section CanonicalCutoffRecordSplicingSource

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.exists_isCanonicalCutoffRecordFamily_appendEvent_spliceAfter
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hfuture : H.horizon < s)
    {p₀ p q : CutoffParameters} {δbound ρbound : ℝ}
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hold : H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound old)
    (new : GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory
      (Fin.last H.eventCount) q)
    (hstatic : q.fixed = p₀.fixed ∧ q.modelRadius = p₀.modelRadius ∧
      q.modelOrder = p₀.modelOrder ∧ q.modelAccuracy = p₀.modelAccuracy ∧
      q.recenterConstant = p₀.recenterConstant)
    (hnew : ∀ b, (new.static b).hasCanonicalWindow)
    (hδnew : q.delta s ≤ δbound) (hρnew : q.neckRadius s ≤ ρbound) :
    ∃ R : ∀ i : Fin (H.appendEvent hs E hinit).eventCount,
        GeometricCutoffRecord (H.appendEvent hs E hinit).toHistory i
          (p.spliceAfter q H.horizon),
      (H.appendEvent hs E hinit).IsCanonicalCutoffRecordFamily p₀ δbound ρbound R ∧
      (∀ i : Fin H.eventCount,
        HEq (R i.castSucc).nominalRadius (old i).nominalRadius ∧
        HEq (R i.castSucc).delta (old i).delta ∧
        HEq (R i.castSucc).order (old i).order ∧
        HEq (R i.castSucc).neck (old i).neck ∧
        HEq (R i.castSucc).static (old i).static) ∧
      HEq (R (Fin.last H.eventCount)).nominalRadius new.nominalRadius ∧
      HEq (R (Fin.last H.eventCount)).delta new.delta ∧
      HEq (R (Fin.last H.eventCount)).order new.order ∧
      HEq (R (Fin.last H.eventCount)).neck new.neck ∧
      HEq (R (Fin.last H.eventCount)).static new.static := by
  obtain ⟨hpf, hpD, hpm, hpε, hpc, holdwin, hδold, hρold⟩ := hold
  have hqp : q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
      q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
      q.recenterConstant = p.recenterConstant :=
    ⟨hstatic.1.trans hpf.symm, hstatic.2.1.trans hpD.symm,
      hstatic.2.2.1.trans hpm.symm, hstatic.2.2.2.1.trans hpε.symm,
      hstatic.2.2.2.2.trans hpc.symm⟩
  obtain ⟨R, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck, hNewStatic⟩ :=
    H.exists_cutoff_records_at_appendEvent_spliceAfter hs E hinit hfuture old new hqp
  refine ⟨R, ?_, hOld, hNewNominal, hNewDelta, hNewOrder, hNewNeck, hNewStatic⟩
  refine ⟨hpf, hpD, hpm, hpε, hpc, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last =>
      exact EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
        rfl rfl rfl rfl HEq.rfl hqp.1.symm hqp.2.1.symm hqp.2.2.1.symm
        hqp.2.2.2.1.symm new.static (R (Fin.last H.eventCount)).static hNewStatic hnew
    | cast i =>
      have hE : HEq ((H.appendEvent hs E hinit).toHistory.event i.castSucc)
          (H.toHistory.event i) := by
        change HEq ((H.extendCoreEventFamily E i.castSucc).toMetricCutCapEvent)
          (H.toHistory.event i)
        rw [H.extendCoreEventFamily_toMetricCutCapEvent]
        exact H.toHistory.appendEvent_event_castSucc_heq hs E.toMetricCutCapEvent hinit i
      exact EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
        (H.appendEvent_stage_castSucc hs E hinit i.castSucc)
        (H.appendEvent_stage_castSucc hs E hinit i.succ)
        (H.appendEvent_time_castSucc hs E hinit i.castSucc)
        (H.appendEvent_time_castSucc hs E hinit i.succ) hE
        rfl rfl rfl rfl (old i).static (R i.castSucc).static
        (hOld i).2.2.2.2 (holdwin i)
  · intro i
    cases i using Fin.lastCases with
    | last =>
      calc
        (p.spliceAfter q H.horizon).delta
            ((H.appendEvent hs E hinit).time (Fin.last H.eventCount).succ) =
            (p.spliceAfter q H.horizon).delta s :=
          congrArg _ (H.appendEvent_time_last hs E hinit)
        _ = q.delta s := (p.spliceAfter_eval_of_lt q hfuture).1
        _ ≤ δbound := hδnew
    | cast i =>
      have hti : H.time i.succ ≤ H.horizon :=
        (H.time_strictMono.monotone (Fin.le_last i.succ)).trans H.time_le_horizon
      calc
        (p.spliceAfter q H.horizon).delta
            ((H.appendEvent hs E hinit).time i.castSucc.succ) =
            (p.spliceAfter q H.horizon).delta (H.time i.succ) :=
          congrArg _ (H.appendEvent_time_castSucc hs E hinit i.succ)
        _ = p.delta (H.time i.succ) := (p.spliceAfter_eval_of_le q hti).1
        _ ≤ δbound := hδold i
  · intro i
    cases i using Fin.lastCases with
    | last =>
      calc
        (p.spliceAfter q H.horizon).neckRadius
            ((H.appendEvent hs E hinit).time (Fin.last H.eventCount).succ) =
            (p.spliceAfter q H.horizon).neckRadius s :=
          congrArg _ (H.appendEvent_time_last hs E hinit)
        _ = q.neckRadius s := (p.spliceAfter_eval_of_lt q hfuture).2.1
        _ ≤ ρbound := hρnew
    | cast i =>
      have hti : H.time i.succ ≤ H.horizon :=
        (H.time_strictMono.monotone (Fin.le_last i.succ)).trans H.time_le_horizon
      calc
        (p.spliceAfter q H.horizon).neckRadius
            ((H.appendEvent hs E hinit).time i.castSucc.succ) =
            (p.spliceAfter q H.horizon).neckRadius (H.time i.succ) :=
          congrArg _ (H.appendEvent_time_castSucc hs E hinit i.succ)
        _ = p.neckRadius (H.time i.succ) := (p.spliceAfter_eval_of_le q hti).2.1
        _ ≤ ρbound := hρold i

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end CanonicalCutoffRecordSplicingSource

section GeometricCutoffRawScaleSource

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem GeometricCutoffRecord.raw_scale_gt_of_recent_nominal_bound
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ}
    {b : (H.event i).RetainedBoundaryIndex}
    (raw : (H.event i).PresentedStaticCap fixed Dbig m ζ b)
    (hmatch : raw.neck.scale = (R.static b).neck.scale)
    (C Q r : ℝ) (hC : 1 ≤ C) (hQ : 0 < Q) (hr : 0 < r)
    (herror : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (hnominal : ∀ h, R.nominalRadius h ≤ (1 / Real.sqrt (72 * C)) * r)
    (hceiling : Q ≤ (r ^ 2)⁻¹) :
    18 * C * Q < raw.neck.scale := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hnom := R.nominal_pos ⟨b.val.1⟩
  have hnom2 : (R.nominalRadius ⟨b.val.1⟩) ^ 2 ≤
      ((1 / Real.sqrt (72 * C)) * r) ^ 2 :=
    pow_le_pow_left₀ hnom.le (hnominal ⟨b.val.1⟩) 2
  have hsqrt2 : Real.sqrt (72 * C) ^ 2 = 72 * C :=
    Real.sq_sqrt (by positivity)
  have hnormalize : 72 * C * ((1 / Real.sqrt (72 * C)) * r) ^ 2 = r ^ 2 := by
    rw [mul_pow, one_div_pow, hsqrt2, ← mul_assoc,
      mul_one_div_cancel (by positivity : 72 * C ≠ 0), one_mul]
  have hscaled : 72 * C * (R.nominalRadius ⟨b.val.1⟩) ^ 2 ≤ r ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hnom2 (by positivity : 0 ≤ 72 * C)
    simpa only [hnormalize] using h
  have hQr : Q * r ^ 2 ≤ 1 := by
    rw [inv_eq_one_div] at hceiling
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mp hceiling
  have hbudget : 72 * C * Q * (R.nominalRadius ⟨b.val.1⟩) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hscaled hQ.le
    nlinarith only [h, hQr]
  have hscale : 72 * C * Q ≤ (R.neck b.val.1).scale := by
    rw [R.scale_eq, inv_eq_one_div]
    exact (le_div_iff₀ (sq_pos_of_pos hnom)).mpr hbudget
  have hlocalError : p.recenterConstant * R.delta b.val.1 ≤ 1 / 2 := by
    have hc : 0 ≤ p.recenterConstant := le_trans (by norm_num) p.recenterConstant_ge_four
    exact (mul_le_mul_of_nonneg_left (R.delta_le _) hc).trans herror
  have hcomp := (abs_le.mp (R.recenter_scale_comparison b)).1
  have hratio : 1 / 2 ≤ (R.static b).neck.scale / (R.neck b.val.1).scale := by
    linarith only [hcomp, hlocalError]
  have hlow := (le_div_iff₀ (R.neck b.val.1).scale_pos).mp hratio
  rw [hmatch]
  nlinarith only [hscale, hlow, mul_pos hCpos hQ]

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end GeometricCutoffRawScaleSource

section GeometricCutoffVolumeNonincreaseSource

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

private theorem compact_collapseBandOutput_volume_le
    (b : (H.event i).RetainedBoundaryIndex) (n : ℕ) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
        (G.collapseBandOutput b '' (G.static b).witness.compactBandParameters n) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric
        ((G.static b).witness.collapseBandSource ''
          (G.static b).witness.compactBandParameters n) := by
  let S := G.static b
  let w := S.witness
  let c : DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta → (H.event i).incoming.terminalRegularOpen :=
    fun x => S.neck.chart x.val
  have hchart : _root_.Topology.IsOpenEmbedding S.neck.chart :=
    DifferentialGeometry.Topology.Manifold.isOpenEmbedding_of_injective_immersion
      S.neck.chart S.neck.chart_smooth.contMDiff S.neck.chart_smooth.isEmbedding.injective
      (fun z => DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
        DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.neck.chart z
        (S.neck.chart_smooth.isImmersion.isImmersionAt z))
      (by simp [Module.finrank_prod, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  have hc : _root_.Topology.IsOpenEmbedding c :=
    hchart.comp (DifferentialGeometry.Geometry.Neck.isOpen_neckCentralDomain S.delta).isOpenEmbedding_subtypeVal
  let U : Opens (H.event i).incoming.terminalRegularOpen := ⟨range c, hc.isOpen_range⟩
  let e : DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta ≃ₜ U := hc.isEmbedding.toHomeomorph
  let κ : C(w.CollapseBandDomain, U) :=
    (⟨e, e.continuous⟩ : C(DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta, U)).comp w.collapseBandParameter
  let F : C(U, (H.stage i.succ).Carrier) :=
    S.inclusion.comp (w.collapse.comp
      (⟨e.symm, e.symm.continuous⟩ : C(U, DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta)))
  let : SigmaCompactSpace (H.event i).incoming.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i).incoming.terminalRegularOpen.isOpen)
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  let : MeasurableSpace (H.event i).incoming.terminalRegularOpen :=
    borel (H.event i).incoming.terminalRegularOpen
  let : BorelSpace (H.event i).incoming.terminalRegularOpen := ⟨rfl⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  have he (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckCentralDomain S.delta) : (e x).val = c x := rfl
  have hesymm (x : U) : c (e.symm x) = x.val :=
    (he (e.symm x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
  have hκ (x : w.CollapseBandDomain) : (κ x).val = w.collapseBandSource x :=
    he (w.collapseBandParameter x)
  have hFκ (x : w.CollapseBandDomain) : F (κ x) = G.collapseBandOutput b x := by
    change S.inclusion (w.collapse (e.symm (e (w.collapseBandParameter x)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hlocal : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ S.inclusion :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      S.inclusion S.inclusion_smooth.contMDiff
      (fun x => (S.inclusion_smooth.isImmersion.isImmersionAt x).mfderiv_injective
        (by simp)) rfl
  have hinc (x y : w.Output) :
      riemannianEDistOf (H.event i).outputMetric (S.inclusion x) (S.inclusion y) ≤
        riemannianEDistOf w.metric x y := by
    have h := edistOf_le_of_quad_of_localDiffeomorph w.metric (H.event i).outputMetric
      S.inclusion hlocal (c := 1) zero_lt_one
      (fun z v => by rw [← S.inclusion_metric, one_mul]) x y
    simpa only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] using h
  have hshort (p : U) : ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
      riemannianEDistOf (H.event i).outputMetric (F y) (F z) ≤
        riemannianEDistOf ((H.event i).terminal.metric.restrictOpen U) y z := by
    obtain ⟨V, hV, hbound⟩ := w.exists_mem_nhds_collapse_riemannianEDistOf_le (e.symm p)
    refine ⟨e.symm ⁻¹' V, e.symm.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
    intro y hy z hz
    calc
      _ ≤ riemannianEDistOf w.metric (w.collapse (e.symm y))
          (w.collapse (e.symm z)) := hinc _ _
      _ ≤ riemannianEDistOf (H.event i).terminal.metric
          (c (e.symm y)) (c (e.symm z)) := hbound _ hy _ hz
      _ = riemannianEDistOf (H.event i).terminal.metric y.val z.val := by
        rw [hesymm, hesymm]
      _ ≤ _ := riemannianEDistOf_le_restrictOpen (H.event i).terminal.metric U y z
  let K : Set U := κ '' w.compactBandParameters n
  let A : Set (H.event i).incoming.terminalRegularOpen :=
    w.collapseBandSource '' w.compactBandParameters n
  have hK : IsCompact K := (w.isCompact_compactBandParameters n).image κ.continuous
  have hA : IsCompact A := w.isCompact_collapseBandSource_piece n
  have hAU : A ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact (κ x).property
  have hpre : K = (Subtype.val : U → (H.event i).incoming.terminalRegularOpen) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hκ x).symm⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext ((hκ x).trans hxy)⟩
  have himage : F '' K = G.collapseBandOutput b '' w.compactBandParameters n := by
    change F '' (κ '' w.compactBandParameters n) = _
    rw [← image_comp]
    congr 1
    exact funext hFκ
  have hvolume := riemannianVolumeMeasure_image_le_of_locally_nonexpanding
    ((H.event i).terminal.metric.restrictOpen U) (H.event i).outputMetric F hK
    (fun p _ => hshort p)
  rw [himage] at hvolume
  calc
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel U
        ((H.event i).terminal.metric.restrictOpen U) K := hvolume
    _ = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric A := by
      rw [hpre]
      exact riemannianVolumeMeasure_restrictOpen_preimage_of_subset
        (H.event i).terminal.metric U hA.measurableSet hAU

private theorem negativeCollapseImage_volume_le
    (b : (H.event i).RetainedBoundaryIndex) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
        (G.negativeCollapseImage b) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric (G.static b).witness.negativeCollapseBand := by
  have hout : Monotone (fun n : ℕ =>
      G.collapseBandOutput b '' (G.static b).witness.compactBandParameters n) :=
    fun _ _ h => image_mono ((G.static b).witness.compactBandParameters_mono h)
  have hin : Monotone (fun n : ℕ =>
      (G.static b).witness.collapseBandSource ''
        (G.static b).witness.compactBandParameters n) :=
    fun _ _ h => image_mono ((G.static b).witness.compactBandParameters_mono h)
  rw [G.negativeCollapseImage_eq_iUnion b, hout.measure_iUnion,
    (G.static b).witness.negativeCollapseBand_eq_iUnion, hin.measure_iUnion]
  exact iSup_mono fun n => G.compact_collapseBandOutput_volume_le b n

private theorem output_eq_old_union_negativeCollapseImage :
    (univ : Set (H.stage i.succ).Carrier) =
      range (H.event i).oldOutput ∪ ⋃ b, G.negativeCollapseImage b := by
  classical
  let E := H.event i
  let : CompactSpace E.transition.trace.tubes.core := E.transition.core_compact
  let : LocallyConnectedSpace E.transition.trace.tubes.core :=
    E.transition.core_locallyConnected
  apply Subset.antisymm
  · intro q _
    let c := ConnectedComponents.mk q
    let q' : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.ChildCarrier c := ⟨q, rfl⟩
    have hq : q' ∈ range (E.transition.childCoreInclusion c) ∪
        ⋃ b, range (E.transition.childCap c b) := by
      rw [E.transition.range_childCoreInclusion_union_range_childCap c]
      trivial
    rcases hq with hq | hq
    · obtain ⟨x, hx⟩ := hq
      have hxold : x.val ∈ E.old := by
        rw [show E.old = E.transition.trace.retainedCore from G.old_eq_retained]
        exact DifferentialGeometry.Topology.ThreeManifold.CutCapTopology.childCore_subset_retainedCore
          E.transition.trace c x.property
      have heq : E.oldOutput ⟨x.val, hxold⟩ =
          (E.transition.childCoreInclusion c x).val :=
        Sum.inl.inj ((E.oldOutput_eq ⟨x.val, hxold⟩).symm.trans
          (E.transition.childCoreInclusionFun_eq c x))
      exact Or.inl ⟨⟨x.val, hxold⟩, heq.trans (congrArg Subtype.val hx)⟩
    · obtain ⟨b, z, hz⟩ := mem_iUnion.mp hq
      let b' : E.RetainedBoundaryIndex :=
        ⟨b.val, E.transition.retainedBoundary_of_mem_childCapBoundary c b⟩
      have heq : (G.static b').inclusion ((G.static b').witness.cap z) = q :=
        (Sum.inl.inj (((G.static b').cap_eq z).symm.trans
          (E.transition.childCapFun_eq c b z))).trans (congrArg Subtype.val hz)
      rcases G.cap_range_subset_oldOutput_union_negativeCollapseImage b' ⟨z, heq⟩ with
        hold | hnegative
      · exact Or.inl hold
      · exact Or.inr (mem_iUnion.mpr ⟨b', hnegative⟩)
  · exact subset_univ _

private theorem source_volume_budget :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric (range (H.event i).oldTerminal) +
      ∑' b : (H.event i).RetainedBoundaryIndex,
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric (G.static b).witness.negativeCollapseBand ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric G.collapseBandHull := by
  let : MeasurableSpace (H.event i).incoming.terminalRegularOpen :=
    borel (H.event i).incoming.terminalRegularOpen
  let : BorelSpace (H.event i).incoming.terminalRegularOpen := ⟨rfl⟩
  let μ := riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
    (H.event i).terminal.metric
  let S := fun b : (H.event i).RetainedBoundaryIndex =>
    (G.static b).witness.negativeCollapseBand
  have hS (b : (H.event i).RetainedBoundaryIndex) : MeasurableSet (S b) := by
    change MeasurableSet (G.static b).witness.negativeCollapseBand
    rw [(G.static b).witness.negativeCollapseBand_eq_iUnion]
    exact MeasurableSet.iUnion fun n =>
      ((G.static b).witness.isCompact_collapseBandSource_piece n).measurableSet
  have hd : Disjoint (range (H.event i).oldTerminal) (⋃ b, S b) :=
    disjoint_iUnion_right.mpr fun b =>
      (G.disjoint_negativeCollapseBand_oldTerminal b).symm
  change μ (range (H.event i).oldTerminal) + ∑' b, μ (S b) ≤ _
  calc
    _ = μ (range (H.event i).oldTerminal ∪ ⋃ b, S b) := by
      rw [measure_union hd (MeasurableSet.iUnion hS),
        measure_iUnion G.pairwise_disjoint_negativeCollapseBand hS]
    _ ≤ μ G.collapseBandHull := measure_mono (union_subset
      G.oldTerminal_subset_collapseBandHull
      (iUnion_subset fun b => G.negativeCollapseBand_subset_collapseBandHull b))

theorem volume_le_collapseBandHull :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric G.collapseBandHull := by
  let μ := riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric
  change μ univ ≤ _
  calc
    μ univ = μ (range (H.event i).oldOutput ∪ ⋃ b, G.negativeCollapseImage b) :=
      congrArg μ G.output_eq_old_union_negativeCollapseImage
    _ ≤ μ (range (H.event i).oldOutput) + μ (⋃ b, G.negativeCollapseImage b) :=
      measure_union_le _ _
    _ ≤ μ (range (H.event i).oldOutput) + ∑' b, μ (G.negativeCollapseImage b) :=
      add_le_add (le_refl _) (measure_iUnion_le _)
    _ = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric (range (H.event i).oldTerminal) +
          ∑' b, μ (G.negativeCollapseImage b) := by
      rw [(H.event i).oldOutput_volume_eq_oldTerminal_volume]
    _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
        (H.event i).terminal.metric (range (H.event i).oldTerminal) +
          ∑' b : (H.event i).RetainedBoundaryIndex,
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.event i).incoming.terminalRegularOpen
              (H.event i).terminal.metric (G.static b).witness.negativeCollapseBand :=
      add_le_add (le_refl _) (tsum_le_tsum fun b => G.negativeCollapseImage_volume_le b)
    _ ≤ _ := G.source_volume_budget

end DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord
end
end GeometricCutoffVolumeNonincreaseSource

section RecentCaptureScaleSource

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_recent_cap_capture_scale_of_isEmpty_backwardPointTrace
    (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    {Ctime : ℝ≥0} {qcan M : ℝ} {u t : Icc (0 : ℝ) H.toHistory.horizon}
    (hut : u ≤ t)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hy : IsEmpty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) y))
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 0 < M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2) :
    ∃ (j : Fin H.eventCount) (_ : H.toHistory.activeStage u ≤ j.castSucc)
      (hl : j.succ ≤ H.toHistory.activeStage t)
      (A : BackwardPointTrace H.toHistory j.succ (H.toHistory.activeStage t) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      (∀ p' : (H.toHistory.stage j.castSucc).Carrier,
        ¬ (H.toHistory.event j).RegularCrossing p' (A.point j.succ le_rfl hl)) ∧
      A.point j.succ le_rfl hl =
        ((records j).static b).inclusion (((records j).static b).witness.cap z) ∧
      ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      A.point j.succ le_rfl hl = ((records j).static b).window x ∧
      H.time j.succ ∈ Ioc (u : ℝ) (t : ℝ) ∧
      ((records j).static b).neck.scale ≤ 4 * M := by
  obtain ⟨j, hf, hl, A, b, z, x, hno, hz, hxn, hx⟩ :=
    H.toHistory.exists_cap_capture records hcan (H.toHistory.activeStage_mono hut) y hy
  have hju : (u : ℝ) < H.time j.succ := by
    by_contra hle
    have h := H.toHistory.le_activeStage u j.succ (not_lt.mp hle)
    exact absurd (h.trans hf) (not_le_of_gt (Fin.castSucc_lt_succ (i := j)))
  have hjt : H.time j.succ ≤ t :=
    (H.time_strictMono.monotone hl).trans (H.toHistory.activeStage_time_le t)
  have hnext (i : Fin H.eventCount) (hi : H.toHistory.activeStage t = i.castSucc) :
      (t : ℝ) < H.time i.succ := by
    have hval : (H.toHistory.activeStage t).val < H.toHistory.eventCount := by
      rw [hi]
      exact i.isLt
    have h := H.toHistory.activeStage_before_next t hval
    have he : (⟨(H.toHistory.activeStage t).val + 1, Nat.succ_lt_succ hval⟩ :
        Fin (H.toHistory.eventCount + 1)) = i.succ := by
      ext
      simp [hi]
    rw [he] at h
    exact h
  have hrec := A.inv_max_stageMetric_scalar_sub_le_of_derivativeBoundBefore hM hqcan
    (H.toHistory.activeStage_time_le t) hnext
    t.2.2 hslabs hcurrent hfinal j.succ le_rfl hl le_rfl
    (fun i hi => hi ▸ H.time_strictMono (Fin.castSucc_lt_succ (i := i))) hjt
  rw [max_eq_left hscalar, H.toHistory.stageMetric_initial, ← H.toHistory.event_output j, hz,
    ← ((records j).static b).scalar_eq] at hrec
  set S := ((records j).static b).neck.scale with hSdef
  have hlow := hscale j b z
  set R := metricScalarAt ((records j).static b).witness.metric
    (((records j).static b).witness.cap z) with hRdef
  have hgap : M⁻¹ - (max M R)⁻¹ ≤ Ctime * ((t : ℝ) - H.time j.succ) := by
    have := (abs_le.mp hrec).1
    linarith
  have hC : 0 ≤ (Ctime : ℝ) := Ctime.coe_nonneg
  have htu : (t : ℝ) - H.time j.succ ≤ (t : ℝ) - u := by linarith
  have hnn : 0 ≤ (t : ℝ) - H.time j.succ := by linarith
  have hCt : (Ctime : ℝ) * ((t : ℝ) - H.time j.succ) ≤ (2 * M)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hmax : max M R ≤ 2 * M := by
    have hinv : (2 * M)⁻¹ ≤ (max M R)⁻¹ := by
      have htwo : M⁻¹ = 2 * (2 * M)⁻¹ := by field_simp
      linarith
    exact (inv_le_inv₀ (by positivity) (hM.trans_le (le_max_left M R))).mp hinv
  have hS : S ≤ 4 * M := by linarith [le_max_right M R]
  exact ⟨j, hf, hl, A, b, z, x, hno, hz, hxn, hx, ⟨hju, hjt⟩, hS⟩

theorem isParabolicallyRmControlledBall_of_recent_cap_scale_separation
    (H : RetainedCoreHistory.{u}) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    {Ctime : ℝ≥0} {qcan M r : ℝ} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t) (hr : 0 < r)
    (hu : (u : ℝ) = t - r ^ 2)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ 4 * M) (hqcan : qcan ≤ M)
    (hspace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y r,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ 4 * M)
    (htime : Ctime * (4 * M) * r ^ 2 ≤ 1 / 2)
    (hrM : r ^ 4 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (4 * M)) ^ 2 ≤ 1)
    (hlarge : ∀ j : Fin H.eventCount,
      H.time j.succ ∈ Ioc (u : ℝ) (t : ℝ) →
      ∀ b : (H.toHistory.event j).RetainedBoundaryIndex,
        16 * M < ((records j).static b).neck.scale) :
    H.toHistory.isParabolicallyRmControlledBall t y r := by
  have hMpos : 0 < M := by linarith
  have hqfour : qcan ≤ 4 * M := hqcan.trans (by linarith)
  have htime' : Ctime * (4 * M) * ((t : ℝ) - u) ≤ 1 / 2 := by
    rw [hu, sub_sub_cancel]
    exact htime
  have htrace : ∀ x ∈ riemannianBallOf
      (H.toHistory.stageMetric (H.toHistory.activeStage t) t) y r,
      Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) x) := by
    intro x hx
    by_contra h
    obtain ⟨j, _, _, _, b, _, _, _, _, _, _, hbirth, hcaptured⟩ :=
      H.exists_recent_cap_capture_scale_of_isEmpty_backwardPointTrace records hcan hscale
        hut x (not_nonempty_iff.mp h) hslabs hcurrent hfinal
        (by positivity : 0 < 4 * M) hqfour (hspace x hx) htime'
    have hsmall : ((records j).static b).neck.scale ≤ 16 * M := by
      nlinarith [hcaptured]
    exact (not_le_of_gt (hlarge j hbirth b)) hsmall
  exact H.isParabolicallyRmControlledBall_of_forall_nonempty_backwardPointTrace
    hphi hpinch hut hr hu hlast y hslabs hcurrent hfinal hM hqfour hspace htime hrM htrace

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end
end RecentCaptureScaleSource

section PostCoverSource

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.cap_image_or_regularCrossing (hold : E.old = E.transition.trace.retainedCore)
    (q : Q.Carrier) :
    (∃ (b : E.transition.trace.tubes.Boundary) (x : Topology.Manifold.ThreeBall),
        E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q) ∨
      ∃ p : P.Carrier, E.RegularCrossing p q := by
  classical
  by_cases hcap : ∃ (b : E.transition.trace.tubes.Boundary) (x : Topology.Manifold.ThreeBall),
      E.transition.trace.presentation (E.transition.trace.capping.cap b x) = Sum.inl q
  · exact Or.inl hcap
  right
  refine E.exists_regularCrossing_of_mem_interior_oldOutput q ?_
  have : CompactSpace Topology.Manifold.ThreeBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := E.transition.trace
  let g : Q.Carrier → E.capped.Carrier := fun q' => T.presentation.symm (Sum.inl q')
  have hg : Continuous g := T.presentation.symm.continuous.comp continuous_inl
  let C : Set E.capped.Carrier := ⋃ b : T.tubes.Boundary, range (T.capping.cap b)
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun b => (isCompact_range (T.capping.cap b).continuous).isClosed
  have hqV : q ∈ g ⁻¹' Cᶜ := by
    intro hq
    obtain ⟨b, x, hx⟩ := mem_iUnion.1 hq
    exact hcap ⟨b, x, by rw [hx]; exact T.presentation.apply_symm_apply _⟩
  refine mem_interior.2 ⟨g ⁻¹' Cᶜ, ?_, hC.isOpen_compl.preimage hg, hqV⟩
  intro q' hq'
  have hmem : g q' ∈ range T.capping.coreInclusion ∪ C := by
    rw [T.capping.exhaustive]
    exact mem_univ _
  rcases hmem with ⟨c, hc⟩ | hC'
  · have hpres : T.presentation (T.capping.coreInclusion c) = Sum.inl q' := by
      rw [hc]
      exact T.presentation.apply_symm_apply _
    have hcold : c ∈ E.old := by
      rw [hold]
      exact ⟨q', hpres⟩
    refine ⟨⟨c, hcold⟩, ?_⟩
    have h2 := E.oldOutput_eq ⟨c, hcold⟩
    exact (Sum.inl_injective (h2.symm.trans hpres))
  · exact absurd hC' hq'

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end PostCoverSource
