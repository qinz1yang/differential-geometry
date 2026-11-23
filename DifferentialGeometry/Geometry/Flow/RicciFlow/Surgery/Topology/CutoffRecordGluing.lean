module

public import Mathlib.Algebra.Order.Floor.Ring
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep

@[expose] public section

section CutoffParameterGluingSource

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace CutoffParameters

def diagonal (p : ℕ → CutoffParameters) : CutoffParameters :=
  { p 0 with
    delta := fun t => (p (Nat.ceil t)).delta t
    neckRadius := fun t => (p (Nat.ceil t)).neckRadius t
    protectedRadius := fun t => (p (Nat.ceil t)).protectedRadius t
    delta_pos := fun t ht => (p (Nat.ceil t)).delta_pos t ht
    delta_lt_one := fun t ht => (p (Nat.ceil t)).delta_lt_one t ht
    neckRadius_pos := fun t ht => (p (Nat.ceil t)).neckRadius_pos t ht
    protectedRadius_pos := fun t ht => (p (Nat.ceil t)).protectedRadius_pos t ht }

theorem diagonal_eq_on_prefix (p : ℕ → CutoffParameters)
    (hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p n).delta t ∧
      (p m).neckRadius t = (p n).neckRadius t ∧
      (p m).protectedRadius t = (p n).protectedRadius t)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (n : ℝ)) :
    (diagonal p).delta t = (p n).delta t ∧
    (diagonal p).neckRadius t = (p n).neckRadius t ∧
    (diagonal p).protectedRadius t = (p n).protectedRadius t :=
  hcompat (Nat.ceil t) n (Nat.ceil_le.mpr ht.2) t ⟨ht.1, Nat.le_ceil t⟩

theorem diagonal_eval_of_nonpos (p : ℕ → CutoffParameters) {t : ℝ} (ht : t ≤ 0) :
    (diagonal p).delta t = (p 0).delta t ∧
    (diagonal p).neckRadius t = (p 0).neckRadius t ∧
    (diagonal p).protectedRadius t = (p 0).protectedRadius t := by
  have hceil : Nat.ceil t = 0 := Nat.ceil_eq_zero.mpr ht
  simp only [diagonal, hceil, and_self]

theorem diagonal_delta_eq (p : ℕ → CutoffParameters) {δ : ℝ → ℝ}
    (hdelta : ∀ n, (p n).delta = δ) : (diagonal p).delta = δ := by
  funext t
  exact congrFun (hdelta (Nat.ceil t)) t

theorem diagonal_neckRadius_antitone (p : ℕ → CutoffParameters)
    (hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).neckRadius t = (p n).neckRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (p n).neckRadius (Icc (0 : ℝ) (n : ℝ))) :
    AntitoneOn (diagonal p).neckRadius (Ici 0) := by
  intro s hs t ht hst
  change (p (Nat.ceil t)).neckRadius t ≤ (p (Nat.ceil s)).neckRadius s
  rw [hcompat (Nat.ceil s) (Nat.ceil t) (Nat.ceil_mono hst) s ⟨hs, Nat.le_ceil s⟩]
  exact hanti (Nat.ceil t) ⟨hs, hst.trans (Nat.le_ceil t)⟩ ⟨ht, Nat.le_ceil t⟩ hst

def spliceAfter (p q : CutoffParameters) (T : ℝ) : CutoffParameters :=
  { p with
    delta := fun t => if t ≤ T then p.delta t else q.delta t
    neckRadius := fun t => if t ≤ T then p.neckRadius t else q.neckRadius t
    protectedRadius := fun t => if t ≤ T then p.protectedRadius t else q.protectedRadius t
    delta_pos := fun t ht => by split <;> [exact p.delta_pos t ht; exact q.delta_pos t ht]
    delta_lt_one := fun t ht => by
      split <;> [exact p.delta_lt_one t ht; exact q.delta_lt_one t ht]
    neckRadius_pos := fun t ht => by
      split <;> [exact p.neckRadius_pos t ht; exact q.neckRadius_pos t ht]
    protectedRadius_pos := fun t ht => by
      split <;> [exact p.protectedRadius_pos t ht; exact q.protectedRadius_pos t ht] }

theorem spliceAfter_eval_of_le (p q : CutoffParameters) {T t : ℝ} (ht : t ≤ T) :
    (p.spliceAfter q T).delta t = p.delta t ∧
      (p.spliceAfter q T).neckRadius t = p.neckRadius t ∧
      (p.spliceAfter q T).protectedRadius t = p.protectedRadius t := by
  simp only [spliceAfter, ite_eq_left ht, and_self]

theorem spliceAfter_eval_of_lt (p q : CutoffParameters) {T t : ℝ} (ht : T < t) :
    (p.spliceAfter q T).delta t = q.delta t ∧
      (p.spliceAfter q T).neckRadius t = q.neckRadius t ∧
      (p.spliceAfter q T).protectedRadius t = q.protectedRadius t := by
  simp only [spliceAfter, ite_eq_right (not_le.mpr ht), and_self]

theorem spliceAfter_neckRadius_antitone (p q : CutoffParameters) (T : ℝ)
    (hp : AntitoneOn p.neckRadius (Icc 0 T))
    (hq : AntitoneOn q.neckRadius (Ici T))
    (hjoin : q.neckRadius T ≤ p.neckRadius T) :
    AntitoneOn (p.spliceAfter q T).neckRadius (Ici 0) := by
  intro s hs t ht hst
  change (if t ≤ T then p.neckRadius t else q.neckRadius t) ≤
    if s ≤ T then p.neckRadius s else q.neckRadius s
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

end CutoffParameters

namespace GeometricCutoffRecord

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount}
  {p : ℕ → CutoffParameters} {n : ℕ}

def diagonalParameters (R : GeometricCutoffRecord H i (p n))
    (hstatic : (p n).fixed = (p 0).fixed ∧
      (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧
      (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧
      (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (ht : H.time i.succ ≤ (n : ℝ)) :
    GeometricCutoffRecord H i (CutoffParameters.diagonal p) :=
  let htime := CutoffParameters.diagonal_eq_on_prefix p hcompat n
    ⟨by
      rw [← H.time_zero]
      exact H.time_strictMono.monotone (Fin.zero_le i.succ), ht⟩
  R.congrParameters htime.1.symm htime.2.1.symm htime.2.2.symm
    hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2

theorem diagonalParameters_preserves (R : GeometricCutoffRecord H i (p n))
    (hstatic : (p n).fixed = (p 0).fixed ∧
      (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧
      (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant)
    (hcompat : ∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧
      (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t)
    (ht : H.time i.succ ≤ (n : ℝ)) :
    (R.diagonalParameters hstatic hcompat ht).nominalRadius = R.nominalRadius ∧
      (R.diagonalParameters hstatic hcompat ht).delta = R.delta ∧
      (R.diagonalParameters hstatic hcompat ht).order = R.order ∧
      HEq (R.diagonalParameters hstatic hcompat ht).neck R.neck ∧
      HEq (R.diagonalParameters hstatic hcompat ht).static R.static := by
  have hnonneg : 0 ≤ H.time i.succ := by
    rw [← H.time_zero]
    exact H.time_strictMono.monotone (Fin.zero_le i.succ)
  let htime := CutoffParameters.diagonal_eq_on_prefix p hcompat n ⟨hnonneg, ht⟩
  exact ⟨R.congrParameters_nominalRadius (q := CutoffParameters.diagonal p)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_delta (q := CutoffParameters.diagonal p)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_order (q := CutoffParameters.diagonal p)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_neck_heq (q := CutoffParameters.diagonal p)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_static_heq (q := CutoffParameters.diagonal p)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2⟩

def spliceAfterParametersOfLE {p q : CutoffParameters} (R : GeometricCutoffRecord H i p)
    {T : ℝ} (ht : H.time i.succ ≤ T) :
    GeometricCutoffRecord H i (p.spliceAfter q T) :=
  let htime := p.spliceAfter_eval_of_le q ht
  R.congrParameters htime.1.symm htime.2.1.symm htime.2.2.symm rfl rfl rfl rfl rfl

theorem spliceAfterParametersOfLE_preserves {p q : CutoffParameters}
    (R : GeometricCutoffRecord H i p) {T : ℝ} (ht : H.time i.succ ≤ T) :
    (R.spliceAfterParametersOfLE (q := q) ht).nominalRadius = R.nominalRadius ∧
      (R.spliceAfterParametersOfLE (q := q) ht).delta = R.delta ∧
      (R.spliceAfterParametersOfLE (q := q) ht).order = R.order ∧
      HEq (R.spliceAfterParametersOfLE (q := q) ht).neck R.neck ∧
      HEq (R.spliceAfterParametersOfLE (q := q) ht).static R.static := by
  let htime := p.spliceAfter_eval_of_le q ht
  exact ⟨R.congrParameters_nominalRadius (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm rfl rfl rfl rfl rfl,
    R.congrParameters_delta (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm rfl rfl rfl rfl rfl,
    R.congrParameters_order (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm rfl rfl rfl rfl rfl,
    R.congrParameters_neck_heq (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm rfl rfl rfl rfl rfl,
    R.congrParameters_static_heq (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm rfl rfl rfl rfl rfl⟩

def spliceAfterParametersOfLT {p q : CutoffParameters} (R : GeometricCutoffRecord H i q)
    (hstatic : q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
      q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
      q.recenterConstant = p.recenterConstant)
    {T : ℝ} (ht : T < H.time i.succ) :
    GeometricCutoffRecord H i (p.spliceAfter q T) :=
  let htime := p.spliceAfter_eval_of_lt q ht
  R.congrParameters htime.1.symm htime.2.1.symm htime.2.2.symm
    hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2

theorem spliceAfterParametersOfLT_preserves {p q : CutoffParameters}
    (R : GeometricCutoffRecord H i q)
    (hstatic : q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
      q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
      q.recenterConstant = p.recenterConstant)
    {T : ℝ} (ht : T < H.time i.succ) :
    (R.spliceAfterParametersOfLT hstatic ht).nominalRadius = R.nominalRadius ∧
      (R.spliceAfterParametersOfLT hstatic ht).delta = R.delta ∧
      (R.spliceAfterParametersOfLT hstatic ht).order = R.order ∧
      HEq (R.spliceAfterParametersOfLT hstatic ht).neck R.neck ∧
      HEq (R.spliceAfterParametersOfLT hstatic ht).static R.static := by
  let htime := p.spliceAfter_eval_of_lt q ht
  exact ⟨R.congrParameters_nominalRadius (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_delta (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_order (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_neck_heq (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2,
    R.congrParameters_static_heq (q := p.spliceAfter q T)
      htime.1.symm htime.2.1.symm htime.2.2.symm
      hstatic.1 hstatic.2.1 hstatic.2.2.1 hstatic.2.2.2.1 hstatic.2.2.2.2⟩

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end CutoffParameterGluingSource

section CutoffRecordAccuracySource

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem GeometricCutoffRecord.exists_of_delta_le_of_neckRadius_le
    {H : ObservedHistory.{u}} {i : Fin H.eventCount} {p q : CutoffParameters}
    (R : GeometricCutoffRecord H i p)
    (hdelta : p.delta (H.time i.succ) ≤ q.delta (H.time i.succ))
    (hneck : p.neckRadius (H.time i.succ) ≤ q.neckRadius (H.time i.succ))
    (hprotected : p.protectedRadius (H.time i.succ) = q.protectedRadius (H.time i.succ))
    (hfixed : p.fixed = q.fixed) (hradius : p.modelRadius = q.modelRadius)
    (horder : p.modelOrder = q.modelOrder) (haccuracy : p.modelAccuracy = q.modelAccuracy)
    (hrecenter : p.recenterConstant = q.recenterConstant) :
    ∃ S : GeometricCutoffRecord H i q,
      S.nominalRadius = R.nominalRadius ∧ S.delta = R.delta ∧ S.order = R.order ∧
      HEq S.neck R.neck ∧ HEq S.backward R.backward ∧ HEq S.static R.static := by
  have htime : 0 ≤ H.time i.succ := by
    rw [← H.time_zero]
    exact H.time_strictMono.monotone (Fin.zero_le i.succ)
  have hbudget : p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ) ≤
      q.delta (H.time i.succ) ^ 2 * q.neckRadius (H.time i.succ) :=
    mul_le_mul (pow_le_pow_left₀ (p.delta_pos _ htime).le hdelta 2) hneck
      (p.neckRadius_pos _ htime).le (sq_nonneg _)
  cases p with
  | mk delta neckRadius protectedRadius delta_pos delta_lt_one neckRadius_pos
      protectedRadius_pos fixed modelRadius modelRadius_pos modelOrder modelAccuracy
      modelAccuracy_pos recenterConstant recenterConstant_ge_four =>
    cases q with
    | mk delta' neckRadius' protectedRadius' delta_pos' delta_lt_one' neckRadius_pos'
        protectedRadius_pos' fixed' modelRadius' modelRadius_pos' modelOrder' modelAccuracy'
        modelAccuracy_pos' recenterConstant' recenterConstant_ge_four' =>
      dsimp only at hfixed hradius horder haccuracy hrecenter hprotected
      cases hfixed
      cases hradius
      cases horder
      cases haccuracy
      cases hrecenter
      exact ⟨{
        singular := R.singular
        nominalRadius := R.nominalRadius
        nominal_pos := R.nominal_pos
        nominal_small := fun h => (R.nominal_small h).trans_le hbudget
        nominal_time := R.nominal_time
        delta := R.delta
        delta_pos := R.delta_pos
        delta_le := fun a => (R.delta_le a).trans hdelta
        order := R.order
        order_lower := R.order_lower
        neck := R.neck
        scale_eq := R.scale_eq
        buffer_disjoint := R.buffer_disjoint
        tube_eq := R.tube_eq
        tube_in_buffer := R.tube_in_buffer
        backward := R.backward
        retained_terminal := R.retained_terminal
        protected_interior := by simpa only [← hprotected] using R.protected_interior
        retained_meets_protected := by simpa only [← hprotected] using R.retained_meets_protected
        one_retained_side := R.one_retained_side
        no_cuts_discard := R.no_cuts_discard
        static := R.static
        recenter_scale := R.recenter_scale
        recenter_mark := R.recenter_mark
        recenter_delta := R.recenter_delta
        recenter_scale_comparison := R.recenter_scale_comparison
        recenter_chart := R.recenter_chart
        recenter_in_buffer := R.recenter_in_buffer
        old_eq_retained := R.old_eq_retained
        curvature_preserving := R.curvature_preserving
        scalar_preserving := R.scalar_preserving }, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end CutoffRecordAccuracySource

section CutoffRecordHorizonExtensionSource

noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

variable {H : RetainedCoreHistory.{u}}
  (T : ℝ) (hT : H.horizon ≤ T)
  (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
  (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))

def IncomingBackwardNeck.extendHorizon
    {i : Fin H.eventCount} {δ r : ℝ} {k : ℕ}
    {neck : NormalizedNeck (H.toHistory.event i).terminal.metric δ k}
    (N : IncomingBackwardNeck H.toHistory i neck r) :
    IncomingBackwardNeck (H.extendHorizon T hT S hS).toHistory i neck r := by
  cases N
  constructor <;> assumption

protected def GeometricCutoffRecord.extendHorizon
    {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory i p) :
    GeometricCutoffRecord (H.extendHorizon T hT S hS).toHistory i p := by
  exact { R with backward := fun α => IncomingBackwardNeck.extendHorizon T hT S hS (R.backward α) }

theorem RetainedCoreHistory.boundaryFrameReversing_extendHorizon
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) :
    ∀ i : Fin (H.extendHorizon T hT S hS).eventCount,
      ((H.extendHorizon T hT S hS).coreEvent i).transition.boundaryFrameReversing := hbfr

theorem RetainedCoreHistory.poincareStandardDiscarded_extendHorizon
    (hctrl : ∀ i : Fin H.eventCount, (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) :
    ∀ i : Fin (H.extendHorizon T hT S hS).eventCount,
      ((H.extendHorizon T hT S hS).coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded := hctrl

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end CutoffRecordHorizonExtensionSource
