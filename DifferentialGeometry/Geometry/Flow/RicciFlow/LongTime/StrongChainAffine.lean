module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongChainRestrictInv
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFullCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.AffineHistoryParabolicBall
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem s16d_opens_heq {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P' = P) {O' : Opens P'.Carrier}
    {O : Opens P.Carrier} (hmem : ∀ q : P.Carrier, castPoint h.symm q ∈ O' ↔ q ∈ O) :
    HEq O' O := by
  subst h
  exact heq_of_eq (Opens.ext (Set.ext fun q => hmem q))

private theorem s16d_val_heq {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P' = P) {O' : Opens P'.Carrier}
    {O : Opens P.Carrier} (hO : HEq O' O) {x' : O'} {x : O} (hx : HEq x' x) :
    HEq x'.val x.val := by
  subst h
  cases eq_of_heq hO
  cases eq_of_heq hx
  rfl

private theorem s16d_subtype_heq {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P' = P) {O' : Opens P'.Carrier}
    {O : Opens P.Carrier} (hO : HEq O' O) {x' : O'} {x : O} (hx : HEq x'.val x.val) :
    HEq x' x := by
  subst h
  cases eq_of_heq hO
  exact heq_of_eq (Subtype.ext (eq_of_heq hx))

private theorem s16d_localPull_heq {P P' Q Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hP : P' = P) (hQ : Q' = Q)
    {O' : Opens P'.Carrier} {O : Opens P.Carrier} (hO : HEq O' O)
    {T' : Opens Q'.Carrier} {T : Opens Q.Carrier} (hT : HEq T' T)
    {m' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel T'} {m : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel T}
    (hm : HEq m' m) (f' : O' → T') (f : O → T) (hf : ∀ x' x, HEq x' x → HEq (f' x') (f x))
    (h' : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f')
    (h : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) :
    HEq (localPullMetric m' f' h') (localPullMetric m f h) := by
  subst hP hQ
  cases eq_of_heq hO
  cases eq_of_heq hT
  cases eq_of_heq hm
  have : f' = f := funext fun x => eq_of_heq (hf x x HEq.rfl)
  subst this
  rfl

theorem castIncomingSlab_metric_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a a' s : ℝ} (hP : P = Q)
    (ha : a = a') (G : P.IncomingSlab a s) (τ : ℝ) :
    HEq ((castSlab hP ha G).flow.metric τ) (G.flow.metric τ) := by
  subst hP
  subst ha
  rfl

def backwardPointTraceOfPointEq {H : EventData.ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)}
    {hle : first ≤ last} {p p' : (H.stage last).Carrier}
    (B : Surgery.Topology.BackwardPointTrace H first last hle p) (h : p = p') :
    Surgery.Topology.BackwardPointTrace H first last hle p' where
  point := B.point
  endpoint_eq := B.endpoint_eq.trans h
  crossing := B.crossing

def strongNeckTimeTranslate {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {O : Opens P.Carrier}
    {D D' : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O)}
    {S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O)} {eps t c : ℝ} {x : O}
    (nk : StrongNeck S D eps x t) (hmet : ∀ τ, S'.metric τ = S.metric (τ + -c))
    (hD : ∀ τ ∈ Icc (t - (S.scalar t x)⁻¹) t, τ + c ∈ D'.carrier) :
    StrongNeck S' D' eps x (t + c) := by
  have hQ : S'.scalar (t + c) x = S.scalar t x := by
    change metricScalarAt (S'.metric (t + c)) x = metricScalarAt (S.metric t) x
    rw [hmet, add_neg_cancel_right]
  have hQpos : 0 < S'.scalar (t + c) x := hQ ▸ nk.Q_pos
  have key : ∀ (Q Q' : ℝ) (hQ0 : 0 < Q) (hQ' : 0 < Q'), Q' = Q →
      Perelman.CanonicalNeighborhood.rescaledMetric S' (t + c) Q' hQ' =
        Perelman.CanonicalNeighborhood.rescaledMetric S t Q hQ0 := by
    intro Q Q' hQ0 hQ' e
    subst e
    funext τ
    simp only [Perelman.CanonicalNeighborhood.rescaledMetric, hmet]
    congr 2
    simp only [parabolicTime]
    ring
  refine
    { eps_pos := nk.eps_pos
      eps_small := nk.eps_small
      Q_pos := hQpos
      cylinder := nk.cylinder
      map := nk.map
      center := nk.center
      center_eq := nk.center_eq
      domain := nk.domain
      time_domain := ?_
      comparison := ?_ }
  · intro τ hτ
    rw [hQ] at hτ
    have h := hD (τ + -c) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rwa [neg_add_cancel_right] at h
  · rw [key _ _ nk.Q_pos hQpos hQ]
    exact nk.comparison

theorem s16d_shift_core {P P' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (hP : P' = P) {O : Opens P.Carrier}
    {O' : Opens P'.Carrier} (hO : HEq O' O) {a s f t c eps a' s' f' : ℝ}
    (ha : a' = a + c) (hs : s' = s + c) (hf : f' = f + c)
    {G : P.IncomingSlab a s} {G' : P'.IncomingSlab a' s'} (hG : HEq G' (G.timeTranslate c))
    {y : P.Carrier} {y' : P'.Carrier} (hy : HEq y' y) (hts : f < s)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O) (htk : a ≤ t)
    (hfirst : f ≤ t - (G.flow.scalar t y)⁻¹)
    (hcur : ∀ τ ∈ Ico a s, gflow τ = (G.flow.metric τ).restrictOpen O)
    (hsol : IsSolutionOn ({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O)) (Analysis.TimeInterval.RealTimeInterval.closedOpen f s hts))
    (z : O) (hz : z.val = y)
    (nk : StrongNeck ({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O)) (Analysis.TimeInterval.RealTimeInterval.closedOpen f s hts) eps z t) :
    ∃ (hts' : f' < s') (gflow' : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O'),
      (∀ τ, HEq (gflow' τ) (gflow (τ + -c))) ∧ a' ≤ t + c ∧
      f' ≤ t + c - (G'.flow.scalar (t + c) y')⁻¹ ∧
      (∀ τ ∈ Ico a' s', gflow' τ = (G'.flow.metric τ).restrictOpen O') ∧
      IsSolutionOn ({ metric := gflow' } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O')) (Analysis.TimeInterval.RealTimeInterval.closedOpen f' s' hts') ∧
      ∃ z' : O', z'.val = y' ∧
        Nonempty (StrongNeck ({ metric := gflow' } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O')) (Analysis.TimeInterval.RealTimeInterval.closedOpen f' s' hts')
          eps z' (t + c)) := by
  subst hP ha hs hf
  cases eq_of_heq hO.symm
  cases eq_of_heq hG
  cases eq_of_heq hy.symm
  have hts' : f + c < s + c := by linarith
  refine ⟨hts', fun τ => gflow (τ + -c), fun τ => HEq.rfl, by linarith, ?_, ?_, ?_, z, hz, ?_⟩
  · have hsc : ∀ w,
        (G.timeTranslate c).flow.scalar (t + c) w = G.flow.scalar t w := fun w => by
      change metricScalarAt ((G.timeTranslate c).flow.metric (t + c)) w =
        metricScalarAt (G.flow.metric t) w
      rw [G.timeTranslate_metric_add]
    rw [hsc]
    linarith
  · intro τ hτ
    change gflow (τ + -c) = _
    rw [hcur (τ + -c) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
    rfl
  · refine isSolutionOn_cast (isSolutionOn_timeShift hsol (-c)) ?_ ?_
    · ext τ
      change τ + -c ∈ Ico f s ↔ τ ∈ Ico (f + c) (s + c)
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · ext τ
      change τ + -c ∈ Ioo f s ↔ τ ∈ Ioo (f + c) (s + c)
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · refine ⟨strongNeckTimeTranslate nk (fun _ => rfl) fun τ hτ => ?_⟩
    have h := nk.time_domain hτ
    change f ≤ τ ∧ τ < s at h
    change f + c ≤ τ + c ∧ τ + c < s + c
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem s16d_translated_terminal {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : Surgery.Topology.RetainedCoreEvent P Q a s) (c : ℝ) {E' : Surgery.Topology.RetainedCoreEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a + c) (hs : s' = s + c)
    (hE : HEq E' (DifferentialGeometry.RicciFlow.Surgery.translateRetainedCoreEvent E c)) (τ : ℝ) :
    HEq E'.incoming.terminalRegularOpen E.incoming.terminalRegularOpen ∧
      HEq (E'.terminal.extendedMetric τ) (E.terminal.extendedMetric (τ + -c)) := by
  subst hP hQ ha hs
  cases eq_of_heq hE
  have hT := DifferentialGeometry.RicciFlow.Surgery.translated_terminal_open E.incoming c
  refine ⟨heq_of_eq hT, ?_⟩
  by_cases hτ : τ < s + c
  · rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_before _ hτ,
      DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_before _
        (by linarith : τ + -c < s)]
    change HEq ((E.incoming.flow.metric (τ + -c)).restrictOpen
      (E.incoming.timeTranslate c).terminalRegularOpen)
      ((E.incoming.flow.metric (τ + -c)).restrictOpen E.incoming.terminalRegularOpen)
    rw [hT]
  · have h1 : ¬ τ + -c < s := fun h => hτ (by linarith)
    simp only [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric, hτ, h1,
      ↓reduceIte]
    exact eqRec_heq (φ := fun O : Opens P'.Carrier => SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O)
      hT.symm E.terminal.metric

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.Surgery.AffineEventPrefix

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {K J : RetainedCoreHistory.{u}} {c : ℝ} {offset : ℕ}
  (A : DifferentialGeometry.RicciFlow.Surgery.AffineEventPrefix K J c offset (Fin.last K.eventCount))

def incomingSlabTimeTranslate (k : Fin (K.eventCount + 1)) {s : ℝ} (G : (K.stage k).IncomingSlab (K.time k) s) :
    (J.stage (A.stageIndex k)).IncomingSlab (J.time (A.stageIndex k)) (s + c) :=
  LongTime.castSlab (A.stageIndex_stage k).symm (A.stageIndex_time k).symm (G.timeTranslate c)

theorem s16d_exists_eventIndex {first : Fin (K.eventCount + 1)} (j : Fin J.eventCount)
    (hj : A.stageIndex first ≤ j.castSucc) : ∃ i : Fin K.eventCount, A.eventIndex i = j := by
  have ho : offset ≤ j.val := by
    have h : offset + first.val ≤ j.val := hj
    omega
  refine ⟨⟨j.val - offset, by
    have := j.isLt
    have h1 : J.eventCount = offset + K.eventCount := A.count_eq
    omega⟩, ?_⟩
  apply Fin.ext
  change offset + (j.val - offset) = j.val
  omega

theorem historyStrongNeckFull_affine (k : Fin (K.eventCount + 1)) {s : ℝ}
    (G : (K.stage k).IncomingSlab (K.time k) s) {eps : ℝ} {y : (K.stage k).Carrier} {t : ℝ}
    (h : K.toHistory.HistoryStrongNeckFull k G eps y t) :
    J.toHistory.HistoryStrongNeckFull (A.stageIndex k) (A.incomingSlabTimeTranslate k G) eps
      (LongTime.castPoint (A.stageIndex_stage k).symm y) (t + c) := by
  obtain ⟨first, hle, hts, gflow, htk, hfirst, hslab, hcur, hsol, z, hz, ⟨nk⟩⟩ := h
  have hle' : A.stageIndex first ≤ A.stageIndex k := (A.stageIndex_le_iff _ _).mpr hle
  have hO : HEq (J.toHistory.backwardSurvivorDomain (A.stageIndex first) (A.stageIndex k) hle')
      (K.toHistory.backwardSurvivorDomain first k hle) := by
    refine LongTime.s16d_opens_heq (A.stageIndex_stage k) fun q => ?_
    exact ⟨fun ⟨B⟩ => ⟨(A.traceEquiv first k hle q).symm B⟩,
      fun ⟨B⟩ => ⟨A.traceEquiv first k hle q B⟩⟩
  obtain ⟨hts', gflow', hgf, htk', hfirst', hcur', hsol', z', hz', hnk'⟩ :=
    LongTime.s16d_shift_core (A.stageIndex_stage k) hO (A.stageIndex_time k) rfl
      (A.stageIndex_time first) (LongTime.s16d_castSlab_heq _ _ (G.timeTranslate c)).symm
      (LongTime.s16d_castPoint_heq _ y) hts gflow htk hfirst hcur hsol z hz nk
  refine ⟨A.stageIndex first, hle', hts', gflow', htk', hfirst', ?_, hcur', hsol', z', hz', hnk'⟩
  intro j hj hl τ hτ
  obtain ⟨i, rfl⟩ := A.s16d_exists_eventIndex j hj
  have hi1 : first ≤ i.castSucc := by
    have h : offset + first.val ≤ offset + i.val := hj
    change first.val ≤ i.val
    omega
  have hi2 : i.succ ≤ k := by
    have h : offset + i.val + 1 ≤ offset + k.val := hl
    change i.val + 1 ≤ k.val
    omega
  have e1 : J.time (A.eventIndex i).castSucc = K.time i.castSucc + c :=
    A.stageIndex_time i.castSucc
  have e2 : J.time (A.eventIndex i).succ = K.time i.succ + c := A.stageIndex_time i.succ
  have hτ' : τ + -c ∈ Icc (K.time i.castSucc) (K.time i.succ) :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨hT, hm⟩ := LongTime.s16d_translated_terminal (K.coreEvent i) c (A.stageIndex_stage i.castSucc)
    (A.stageIndex_stage i.succ) (A.stageIndex_time i.castSucc) (A.stageIndex_time i.succ)
    (A.event_heq i) τ
  refine eq_of_heq ((hgf τ).trans ((heq_of_eq (hslab i hi1 hi2 _ hτ')).trans
    (LongTime.s16d_localPull_heq (A.stageIndex_stage k) (A.stageIndex_stage i.castSucc) hO hT hm _ _
      (fun x' x hx => ?_) _ _).symm))
  refine LongTime.s16d_subtype_heq (A.stageIndex_stage i.castSucc) hT ?_
  let B := Classical.choice x.property
  have hend : LongTime.castPoint (A.stageIndex_stage k).symm x.val = x'.val :=
    eq_of_heq ((LongTime.s16d_castPoint_heq _ _).trans (LongTime.s16d_val_heq (A.stageIndex_stage k) hO hx).symm)
  let B' := LongTime.backwardPointTraceOfPointEq (A.traceEquiv first k hle x.val B) hend
  exact (heq_of_eq (J.toHistory.backwardSurvivorMap_eq_point _ _ hle' _ hj
    ((Fin.castSucc_lt_succ (i := A.eventIndex i)).le.trans hl) x' B')).trans
    ((A.traceEquiv_point_heq B i.castSucc hi1 (i.castSucc_lt_succ.le.trans hi2)).trans
      (heq_of_eq (K.toHistory.backwardSurvivorMap_eq_point first k hle _ hi1
        (i.castSucc_lt_succ.le.trans hi2) x B).symm))

theorem stronglyCanonicalAtFull_affine (k : Fin (K.eventCount + 1)) {s : ℝ}
    (G : (K.stage k).IncomingSlab (K.time k) s) {ε ε₁ C1 C2 : ℝ} {y : (K.stage k).Carrier}
    {t : ℝ} (h : K.StronglyCanonicalAtFull k G ε ε₁ C1 C2 y t) :
    J.StronglyCanonicalAtFull (A.stageIndex k) (A.incomingSlabTimeTranslate k G) ε ε₁ C1 C2
      (LongTime.castPoint (A.stageIndex_stage k).symm y) (t + c) := by
  obtain ⟨W, hW, himp⟩ := h
  have hmet : HEq (G.flow.metric t) ((A.incomingSlabTimeTranslate k G).flow.metric (t + c)) :=
    (heq_of_eq (G.timeTranslate_metric_add c t)).symm.trans
      (LongTime.castIncomingSlab_metric_heq _ _ (G.timeTranslate c) (t + c)).symm
  obtain ⟨W', hW', hrefl⟩ := LongTime.s16d_witness_transport (A.stageIndex_stage k).symm hmet
    (LongTime.s16d_castPoint_heq _ y).symm W hW
  refine ⟨W', hW', fun ⟨n', hn'⟩ => ?_⟩
  exact A.historyStrongNeckFull_affine k G (himp (hrefl n' hn'))

theorem incomingAgree_affine
    (hfinal : ∀ t : ℝ,
      HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
        (K.toHistory.stageMetric (Fin.last K.eventCount) t))
    (k : Fin (K.eventCount + 1)) {s : ℝ} (G : (K.stage k).IncomingSlab (K.time k) s) {t : ℝ}
    (hagree : ∀ τ ∈ Icc (K.time k) t, G.flow.metric τ = K.toHistory.stageMetric k τ) :
    ∀ τ ∈ Icc (J.time (A.stageIndex k)) (t + c),
      (A.incomingSlabTimeTranslate k G).flow.metric τ = J.toHistory.stageMetric (A.stageIndex k) τ := by
  intro τ hτ
  have e := A.stageIndex_time k
  have hm := A.stageMetric_shift_heq hfinal k (τ - c)
  rw [sub_add_cancel] at hm
  refine eq_of_heq ((LongTime.castIncomingSlab_metric_heq _ _ (G.timeTranslate c) τ).trans ?_)
  rw [G.timeTranslate_metric, hagree (τ - c) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
  exact hm.symm

end DifferentialGeometry.RicciFlow.Surgery.AffineEventPrefix

end
