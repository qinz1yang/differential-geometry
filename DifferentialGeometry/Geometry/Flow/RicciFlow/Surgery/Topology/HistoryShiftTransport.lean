import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingRoom
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

set_option autoImplicit false
noncomputable section

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace ObservedHistory

def shiftIndex {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (j : Fin (K.eventCount + 1)) :
    Fin (J.eventCount + 1) :=
  ⟨off + j.val, by have := j.isLt; have := hcount; omega⟩

def shiftEvent {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (i : Fin K.eventCount) :
    Fin J.eventCount :=
  ⟨off + i.val, by have := i.isLt; have := hcount; omega⟩

@[simp] private theorem shiftIndex_val {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (j : Fin (K.eventCount + 1)) :
    (shiftIndex hcount j).val = off + j.val := rfl

theorem shiftIndex_le_iff {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (j k : Fin (K.eventCount + 1)) :
    shiftIndex hcount j ≤ shiftIndex hcount k ↔ j ≤ k := by
  change off + j.val ≤ off + k.val ↔ j.val ≤ k.val
  omega

@[simp] private theorem shiftIndex_castSucc {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (i : Fin K.eventCount) :
    shiftIndex hcount i.castSucc = (shiftEvent hcount i).castSucc := rfl

@[simp] private theorem shiftIndex_succ {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (i : Fin K.eventCount) :
    shiftIndex hcount i.succ = (shiftEvent hcount i).succ := by
  apply Fin.ext
  change off + (i.val + 1) = off + i.val + 1
  omega

private def sourceIndex {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (j : Fin (J.eventCount + 1)) :
    Fin (K.eventCount + 1) :=
  ⟨j.val - off, by have := j.isLt; have := hcount; omega⟩

private theorem shiftIndex_sourceIndex {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (j : Fin (J.eventCount + 1))
    (hj : off ≤ j.val) : shiftIndex hcount (sourceIndex hcount j) = j := by
  apply Fin.ext
  change off + (j.val - off) = j.val
  omega

private theorem sourceIndex_shiftIndex {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount) (j : Fin (K.eventCount + 1)) :
    sourceIndex hcount (shiftIndex hcount j) = j := by
  apply Fin.ext
  change off + j.val - off = j.val
  omega

private def castPoint {P Q : OrientedThreeStage.{u}} (h : P = Q)
    (p : P.Carrier) : Q.Carrier := h ▸ p

private theorem castPoint_heq {P Q : OrientedThreeStage.{u}} (h : P = Q)
    (p : P.Carrier) : HEq (castPoint h p) p := by
  cases h
  exact HEq.rfl

private theorem trace_point_heq {H : ObservedHistory.{u}}
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {p : (H.stage last).Carrier} (B : BackwardPointTrace H first last hle p)
    {j k : Fin (H.eventCount + 1)} (hjk : j = k)
    (hf : first ≤ j) (hl : j ≤ last) (hf' : first ≤ k) (hl' : k ≤ last) :
    HEq (B.point j hf hl) (B.point k hf' hl') := by
  cases hjk
  exact HEq.rfl

private def pushTracePoint {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p)
    (j : Fin (J.eventCount + 1)) (hf : shiftIndex hcount first ≤ j)
    (hl : j ≤ shiftIndex hcount last) : (J.stage j).Carrier := by
  have ho : off ≤ j.val := by change off + first.val ≤ j.val at hf; omega
  have hfirst : first ≤ sourceIndex hcount j := by
    change first.val ≤ j.val - off
    change off + first.val ≤ j.val at hf
    omega
  have hlast : sourceIndex hcount j ≤ last := by
    change j.val - off ≤ last.val
    change j.val ≤ off + last.val at hl
    omega
  exact castPoint
    ((congrArg J.stage (shiftIndex_sourceIndex hcount j ho)).symm.trans
      (hstage (sourceIndex hcount j))).symm
    (B.point (sourceIndex hcount j) hfirst hlast)

private theorem pushTracePoint_heq {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p)
    (j : Fin (K.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last)
    (hf' : shiftIndex hcount first ≤ shiftIndex hcount j)
    (hl' : shiftIndex hcount j ≤ shiftIndex hcount last) :
    HEq (pushTracePoint hcount hstage B (shiftIndex hcount j) hf' hl') (B.point j hf hl) := by
  unfold pushTracePoint
  exact (castPoint_heq _ _).trans
    (trace_point_heq B (sourceIndex_shiftIndex hcount j) _ _ hf hl)

private def pushTrace {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    {first last : Fin (K.eventCount + 1)} (hle : first ≤ last)
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p) :
    BackwardPointTrace J (shiftIndex hcount first) (shiftIndex hcount last)
      ((shiftIndex_le_iff hcount first last).mpr hle)
      (castPoint (hstage last).symm p) where
  point := pushTracePoint hcount hstage B
  endpoint_eq := by
    apply eq_of_heq
    exact (pushTracePoint_heq hcount hstage B last hle le_rfl _ _).trans
      ((heq_of_eq B.endpoint_eq).trans (castPoint_heq _ _).symm)
  crossing i hf hl := by
    have ho : off ≤ i.val := by change off + first.val ≤ i.val at hf; omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin K.eventCount, shiftEvent hcount k = i := by
      refine ⟨⟨i.val - off, by have := i.isLt; have := hcount; omega⟩, ?_⟩
      apply Fin.ext
      change off + (i.val - off) = i.val
      omega
    have hkf : first ≤ k.castSucc := by
      change off + first.val ≤ off + k.val at hf
      change first.val ≤ k.val
      omega
    have hkl : k.succ ≤ last := by
      change off + k.val + 1 ≤ off + last.val at hl
      change k.val + 1 ≤ last.val
      omega
    apply (hcross k ?_ ?_).mpr (B.crossing k hkf hkl)
    · exact pushTracePoint_heq hcount hstage B k.castSucc hkf
        (k.castSucc_lt_succ.le.trans hkl) _ _
    · exact pushTracePoint_heq hcount hstage B k.succ
        (hkf.trans k.castSucc_lt_succ.le) hkl _ _

private def pullTrace {K J : ObservedHistory.{u}} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    {first last : Fin (K.eventCount + 1)} (hle : first ≤ last)
    {p : (K.stage last).Carrier}
    (B : BackwardPointTrace J (shiftIndex hcount first) (shiftIndex hcount last)
      ((shiftIndex_le_iff hcount first last).mpr hle) (castPoint (hstage last).symm p)) :
    BackwardPointTrace K first last hle p where
  point j hf hl := castPoint (hstage j)
    (B.point (shiftIndex hcount j) ((shiftIndex_le_iff hcount _ _).mpr hf)
      ((shiftIndex_le_iff hcount _ _).mpr hl))
  endpoint_eq := by
    apply eq_of_heq
    exact (castPoint_heq _ _).trans
      ((heq_of_eq B.endpoint_eq).trans (castPoint_heq _ _))
  crossing i hf hl := by
    have hf' : shiftIndex hcount first ≤ (shiftEvent hcount i).castSucc :=
      (shiftIndex_le_iff hcount _ _).mpr hf
    have hl' : (shiftEvent hcount i).succ ≤ shiftIndex hcount last := by
      rw [← shiftIndex_succ]
      exact (shiftIndex_le_iff hcount _ _).mpr hl
    apply (hcross i ?_ ?_).mp (B.crossing (shiftEvent hcount i) hf' hl')
    · exact (castPoint_heq _ _).symm
    · exact (castPoint_heq _ _).symm

def backwardPointTrace_shiftEquiv {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    (p : (K.stage last).Carrier) :
    BackwardPointTrace K first last hle p ≃
      BackwardPointTrace J (shiftIndex hcount first) (shiftIndex hcount last)
        ((shiftIndex_le_iff hcount first last).mpr hle)
        ((hstage last).symm ▸ p : (J.stage (shiftIndex hcount last)).Carrier) := by
  have _ := htime
  have _ := hmetric
  exact
    { toFun := pushTrace hcount hstage hcross hle
      invFun := pullTrace hcount hstage hcross hle
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }

private theorem normSq_eq_of_metric_heq {P Q : OrientedThreeStage.{u}}
    (h : P = Q) {g : P.Metric} {g' : Q.Metric} (hg : HEq g g')
    {x : P.Carrier} {y : Q.Carrier} (hx : HEq x y) :
    normSq0S g x 4 (metricRm04At g x) =
      normSq0S g' y 4 (metricRm04At g' y) := by
  cases h
  cases eq_of_heq hg
  cases eq_of_heq hx
  rfl

private theorem ball_mem_iff_of_metric_heq {P Q : OrientedThreeStage.{u}}
    (h : P = Q) {g : P.Metric} {g' : Q.Metric} (hg : HEq g g')
    {x p : P.Carrier} {y q : Q.Carrier} (hx : HEq x y) (hp : HEq p q) (r : ℝ) :
    x ∈ riemannianBallOf g p r ↔ y ∈ riemannianBallOf g' q r := by
  cases h
  cases eq_of_heq hg
  cases eq_of_heq hx
  cases eq_of_heq hp
  rfl

private def traceIndexEquiv {H : ObservedHistory.{u}}
    {first last first' last' : Fin (H.eventCount + 1)}
    (hf : first' = first) (hl : last' = last) (hle : first ≤ last) (hle' : first' ≤ last')
    (p : (H.stage last).Carrier) (p' : (H.stage last').Carrier) (hp : HEq p' p) :
    BackwardPointTrace H first last hle p ≃ BackwardPointTrace H first' last' hle' p' := by
  cases hf
  cases hl
  cases eq_of_heq hp
  exact Equiv.refl _

private theorem traceIndexEquiv_point_heq {H : ObservedHistory.{u}}
    {first last first' last' : Fin (H.eventCount + 1)}
    (hf : first' = first) (hl : last' = last) (hle : first ≤ last) (hle' : first' ≤ last')
    (p : (H.stage last).Carrier) (p' : (H.stage last').Carrier) (hp : HEq p' p)
    (B : BackwardPointTrace H first last hle p)
    {j j' : Fin (H.eventCount + 1)} (hj : j' = j)
    (hfj : first ≤ j) (hjl : j ≤ last) (hfj' : first' ≤ j') (hjl' : j' ≤ last') :
    HEq ((traceIndexEquiv hf hl hle hle' p p' hp B).point j' hfj' hjl')
      (B.point j hfj hjl) := by
  cases hf
  cases hl
  cases eq_of_heq hp
  cases hj
  exact HEq.rfl

private theorem controlled_of_regular {H : ObservedHistory.{u}}
    {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t} {p : (H.stageAt t).Carrier}
    (B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (r : ℝ)
    (hregular : ∀ (s : Icc (0 : ℝ) H.horizon) (has : a ≤ s) (hst : s ≤ t),
      r ^ 4 * normSq0S (H.stageMetric (H.activeStage s) s)
        (B.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hst)) 4
        (metricRm04At (H.stageMetric (H.activeStage s) s)
          (B.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hst))) ≤ 1) :
    B.isRmControlled (hat := hat) r := by
  refine ⟨hregular, ?_⟩
  intro i hf hl
  have hIoc := (H.crossed_event_iff_mem_Ioc a t i).mp ⟨hf, hl⟩
  let v : Icc (0 : ℝ) H.horizon :=
    ⟨H.time i.succ, H.time_nonneg _, H.time_le_horizon_at _⟩
  have hav : H.activeStage v = i.succ := H.activeStage_at_time i.succ
  have hav' : a ≤ v := hIoc.1.le
  have hvt : v ≤ t := hIoc.2
  have hb := hregular v hav' hvt
  have heq : normSq0S (H.stageMetric (H.activeStage v) v)
      (B.point (H.activeStage v) (H.activeStage_mono hav') (H.activeStage_mono hvt)) 4
      (metricRm04At (H.stageMetric (H.activeStage v) v)
        (B.point (H.activeStage v) (H.activeStage_mono hav') (H.activeStage_mono hvt))) =
      normSq0S (H.stageMetric i.succ v)
        (B.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) 4
        (metricRm04At (H.stageMetric i.succ v)
          (B.point i.succ (hf.trans i.castSucc_lt_succ.le) hl)) :=
    normSq_eq_of_metric_heq (congrArg H.stage hav)
      (congr_arg_heq (fun j => H.stageMetric j (v : ℝ)) hav)
      (trace_point_heq B hav _ _ _ _)
  rw [heq] at hb
  have hx := MetricCutCapEvent.RegularCrossing.rmNormSq_eq (H.event i)
    (p := ⟨B.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl),
      (B.crossing i hf hl).mem_terminalRegularRegion (H.event i)⟩) (B.crossing i hf hl)
  change r ^ 4 * normSq0S (H.event i).terminal.metric _ 4 (metricRm04At _ _) ≤ 1
  rw [hx, H.event_output i, ← H.stageMetric_initial]
  exact hb

def shiftTime {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hhor : J.horizon = K.horizon + c) (t : Icc (0 : ℝ) K.horizon) :
    Icc (0 : ℝ) J.horizon :=
  ⟨(t : ℝ) + c, add_nonneg t.property.1 (by
    have h := J.time_nonneg (shiftIndex hcount 0)
    rw [htime 0, K.time_zero, zero_add] at h
    exact h), by
    rw [hhor]
    exact add_le_add t.property.2 (le_refl c)⟩

@[simp] theorem shiftTime_val {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hhor : J.horizon = K.horizon + c) (t : Icc (0 : ℝ) K.horizon) :
    (shiftTime hcount htime hhor t : ℝ) = (t : ℝ) + c := rfl

theorem shiftTime_le_iff {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hhor : J.horizon = K.horizon + c) (s t : Icc (0 : ℝ) K.horizon) :
    shiftTime hcount htime hhor s ≤ shiftTime hcount htime hhor t ↔ s ≤ t := by
  change (s : ℝ) + c ≤ (t : ℝ) + c ↔ (s : ℝ) ≤ (t : ℝ)
  constructor <;> intro h <;> linarith

theorem activeStage_shift_eq {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hhor : J.horizon = K.horizon + c) (t : Icc (0 : ℝ) K.horizon) :
    J.activeStage (shiftTime hcount htime hhor t) = shiftIndex hcount (K.activeStage t) := by
  apply J.activeStage_eq_of_maximal
  · rw [htime]
    exact add_le_add (K.activeStage_time_le t) (le_refl c)
  · intro j hj
    by_cases ho : j.val < off
    · change j.val ≤ off + (K.activeStage t).val
      omega
    · let k : Fin (K.eventCount + 1) :=
        ⟨j.val - off, by have := j.isLt; have := hcount; omega⟩
      have he : shiftIndex hcount k = j := by
        apply Fin.ext
        change off + (j.val - off) = j.val
        omega
      have ht : K.time k ≤ (t : ℝ) := by
        rw [← he, htime] at hj
        change K.time k + c ≤ (t : ℝ) + c at hj
        linarith
      rw [← he]
      exact (shiftIndex_le_iff hcount _ _).mpr (K.le_activeStage t k ht)

theorem stageAt_shift_eq {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hhor : J.horizon = K.horizon + c) (t : Icc (0 : ℝ) K.horizon) :
    J.stageAt (shiftTime hcount htime hhor t) = K.stageAt t := by
  change J.stage (J.activeStage (shiftTime hcount htime hhor t)) =
    K.stage (K.activeStage t)
  rw [activeStage_shift_eq hcount htime hhor t]
  exact hstage _

theorem sliceMetric_shift_heq {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hhor : J.horizon = K.horizon + c) (t : Icc (0 : ℝ) K.horizon) :
    HEq (J.stageMetric (J.activeStage (shiftTime hcount htime hhor t))
      (shiftTime hcount htime hhor t)) (K.stageMetric (K.activeStage t) t) := by
  rw [activeStage_shift_eq hcount htime hhor t]
  exact hmetric (K.activeStage t) t (K.activeStage_mem t)

theorem backwardPointTrace_shiftEquiv_point_heq {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    {first last : Fin (K.eventCount + 1)} {hle : first ≤ last}
    {p : (K.stage last).Carrier} (B : BackwardPointTrace K first last hle p)
    (j : Fin (K.eventCount + 1)) (hf : first ≤ j) (hl : j ≤ last) :
    HEq ((backwardPointTrace_shiftEquiv hcount htime hstage hmetric hcross
        first last hle p B).point (shiftIndex hcount j)
        ((shiftIndex_le_iff hcount first j).mpr hf)
        ((shiftIndex_le_iff hcount j last).mpr hl)) (B.point j hf hl) :=
  pushTracePoint_heq hcount hstage B j hf hl
    ((shiftIndex_le_iff hcount first j).mpr hf)
    ((shiftIndex_le_iff hcount j last).mpr hl)

def backwardPointTrace_shiftEquiv_time {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    (hhor : J.horizon = K.horizon + c)
    (a t : Icc (0 : ℝ) K.horizon) (hat : a ≤ t) (p : (K.stageAt t).Carrier) :
    BackwardPointTrace K (K.activeStage a) (K.activeStage t) (K.activeStage_mono hat) p ≃
      BackwardPointTrace J (J.activeStage (shiftTime hcount htime hhor a))
        (J.activeStage (shiftTime hcount htime hhor t))
        (J.activeStage_mono ((shiftTime_le_iff hcount htime hhor a t).mpr hat))
        ((stageAt_shift_eq hcount htime hstage hhor t).symm ▸ p :
          (J.stageAt (shiftTime hcount htime hhor t)).Carrier) :=
  (backwardPointTrace_shiftEquiv hcount htime hstage hmetric hcross
      (K.activeStage a) (K.activeStage t) (K.activeStage_mono hat) p).trans
    (traceIndexEquiv (activeStage_shift_eq hcount htime hhor a)
      (activeStage_shift_eq hcount htime hhor t) _ _ _ _
      ((castPoint_heq (stageAt_shift_eq hcount htime hstage hhor t).symm p).trans
        (castPoint_heq (hstage (K.activeStage t)).symm p).symm))

theorem backwardPointTrace_shiftEquiv_time_point_heq {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    (hhor : J.horizon = K.horizon + c)
    {a t : Icc (0 : ℝ) K.horizon} {hat : a ≤ t} {p : (K.stageAt t).Carrier}
    (B : BackwardPointTrace K (K.activeStage a) (K.activeStage t)
      (K.activeStage_mono hat) p)
    (s : Icc (0 : ℝ) K.horizon) (has : a ≤ s) (hst : s ≤ t) :
    HEq ((backwardPointTrace_shiftEquiv_time hcount htime hstage hmetric hcross
        hhor a t hat p B).point
      (J.activeStage (shiftTime hcount htime hhor s))
      (J.activeStage_mono ((shiftTime_le_iff hcount htime hhor a s).mpr has))
      (J.activeStage_mono ((shiftTime_le_iff hcount htime hhor s t).mpr hst)))
      (B.point (K.activeStage s) (K.activeStage_mono has) (K.activeStage_mono hst)) := by
  unfold backwardPointTrace_shiftEquiv_time
  exact (traceIndexEquiv_point_heq _ _ _ _ _ _ _ _
    (activeStage_shift_eq hcount htime hhor s) _ _ _ _).trans
    (backwardPointTrace_shiftEquiv_point_heq hcount htime hstage hmetric hcross B _ _ _)

theorem backwardPointTrace_shiftEquiv_time_isRmControlled {K J : ObservedHistory.{u}}
    {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    (hhor : J.horizon = K.horizon + c)
    {a t : Icc (0 : ℝ) K.horizon} {hat : a ≤ t} {p : (K.stageAt t).Carrier}
    (B : BackwardPointTrace K (K.activeStage a) (K.activeStage t)
      (K.activeStage_mono hat) p)
    (r : ℝ) (hB : B.isRmControlled (hat := hat) r) :
    (backwardPointTrace_shiftEquiv_time hcount htime hstage hmetric hcross
      hhor a t hat p B).isRmControlled
      (hat := (shiftTime_le_iff hcount htime hhor a t).mpr hat) r := by
  apply controlled_of_regular _ r
  intro s has hst
  let v : Icc (0 : ℝ) K.horizon := ⟨(s : ℝ) - c, by
    have ha0 := a.property.1
    change (a : ℝ) + c ≤ (s : ℝ) at has
    linarith, by
    have htK := t.property.2
    change (s : ℝ) ≤ (t : ℝ) + c at hst
    linarith⟩
  have he : shiftTime hcount htime hhor v = s := by
    apply Subtype.ext
    dsimp [shiftTime, v]
    ring
  have hav : a ≤ v := by
    change (a : ℝ) ≤ (s : ℝ) - c
    change (a : ℝ) + c ≤ (s : ℝ) at has
    linarith
  have hvt : v ≤ t := by
    change (s : ℝ) - c ≤ (t : ℝ)
    change (s : ℝ) ≤ (t : ℝ) + c at hst
    linarith
  have hn := normSq_eq_of_metric_heq (stageAt_shift_eq hcount htime hstage hhor v)
    (sliceMetric_shift_heq hcount htime hmetric hhor v)
    (backwardPointTrace_shiftEquiv_time_point_heq (hat := hat)
      hcount htime hstage hmetric hcross hhor B v hav hvt)
  have hb := hB.1 v hav hvt
  rw [← hn] at hb
  clear_value v
  subst he
  exact hb

theorem isParabolicallyRmControlledBall_shift {K J : ObservedHistory.{u}} {c : ℝ} {off : ℕ}
    (hcount : J.eventCount = off + K.eventCount)
    (htime : ∀ j : Fin (K.eventCount + 1), J.time (shiftIndex hcount j) = K.time j + c)
    (hstage : ∀ j : Fin (K.eventCount + 1), J.stage (shiftIndex hcount j) = K.stage j)
    (hmetric : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ), s ∈ K.stageDomain j →
      HEq (J.stageMetric (shiftIndex hcount j) (s + c)) (K.stageMetric j s))
    (hcross : ∀ (i : Fin K.eventCount)
      {p : (K.stage i.castSucc).Carrier} {q : (K.stage i.succ).Carrier}
      {p' : (J.stage (shiftEvent hcount i).castSucc).Carrier}
      {q' : (J.stage (shiftEvent hcount i).succ).Carrier},
      HEq p' p → HEq q' q →
      ((J.event (shiftEvent hcount i)).RegularCrossing p' q' ↔
        (K.event i).RegularCrossing p q))
    (hhor : J.horizon = K.horizon + c)
    (t : Icc (0 : ℝ) K.horizon) (p : (K.stageAt t).Carrier) (r : ℝ)
    (hball : K.isParabolicallyRmControlledBall t p r) :
    J.isParabolicallyRmControlledBall (shiftTime hcount htime hhor t)
      ((stageAt_shift_eq hcount htime hstage hhor t).symm ▸ p) r := by
  obtain ⟨hr, a, hat, ha, htraces⟩ := hball
  have hat' := (shiftTime_le_iff hcount htime hhor a t).mpr hat
  refine ⟨hr, shiftTime hcount htime hhor a, hat', ?_, ?_⟩
  · change (a : ℝ) + c = ((t : ℝ) + c) - r ^ 2
    linarith
  · intro y hy
    let x : (K.stageAt t).Carrier := castPoint (stageAt_shift_eq hcount htime hstage hhor t) y
    have hx : x ∈ riemannianBallOf (K.stageMetric (K.activeStage t) t) p r :=
      (ball_mem_iff_of_metric_heq (stageAt_shift_eq hcount htime hstage hhor t)
        (sliceMetric_shift_heq hcount htime hmetric hhor t) (castPoint_heq _ y).symm
        (castPoint_heq _ p) r).mp hy
    obtain ⟨B, hB⟩ := htraces x hx
    have he : ((stageAt_shift_eq hcount htime hstage hhor t).symm ▸ x :
        (J.stageAt (shiftTime hcount htime hhor t)).Carrier) = y :=
      eq_of_heq ((castPoint_heq _ x).trans (castPoint_heq _ y))
    exact he ▸ ⟨backwardPointTrace_shiftEquiv_time hcount htime hstage hmetric hcross
        hhor a t hat x B,
      backwardPointTrace_shiftEquiv_time_isRmControlled hcount htime hstage hmetric hcross
        hhor B r hB⟩

end ObservedHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
