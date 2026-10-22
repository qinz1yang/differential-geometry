import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.P5LLinkedTransportC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepRetention
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.EventTimeTranslation

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

private theorem p5l_recenter_transport
    {P P' Q Q' D₀ N₀ D₁ N₁ : OrientedThreeStage.{u}}
    (hP : P = P') (hQ : Q = Q') (hD : D₀ = D₁) (hN : N₀ = N₁)
    {X : SmoothCutCapTransition P Q D₀ N₀} {X' : SmoothCutCapTransition P' Q' D₁ N₁}
    (hX : HEq X X')
    {U : TopologicalSpace.Opens P.Carrier} {U' : TopologicalSpace.Opens P'.Carrier}
    (hU : HEq U U') {h : SmoothRiemannianMetric ThreeModel U}
    {h' : SmoothRiemannianMetric ThreeModel U'} (hh : HEq h h')
    {δ : X.trace.tubes.Index → ℝ} {δ' : X'.trace.tubes.Index → ℝ} (hδ : HEq δ' δ)
    {o : X.trace.tubes.Index → ℕ} {o' : X'.trace.tubes.Index → ℕ} (ho : HEq o' o)
    {N : ∀ α, NormalizedNeck h (δ α) (o α)} {N' : ∀ α, NormalizedNeck h' (δ' α) (o' α)}
    (hNk : HEq N' N)
    (b : {β : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere β y ∈ X.trace.retainedCore})
    (b' : {β : X'.trace.tubes.Boundary //
      ∀ y, X'.trace.tubes.coreBoundarySphere β y ∈ X'.trace.retainedCore})
    (hb : HEq b b')
    {sδ sδ' : ℝ} {sk sk' : ℕ} (hsδ : sδ' = sδ) (hsk : sk' = sk)
    {SN : NormalizedNeck h sδ sk} {SN' : NormalizedNeck h' sδ' sk'} (hSN : HEq SN' SN)
    (rc : ℝ) :
    SN'.scale = SN.scale ∧
    (SN.sphereMark = (N b.1.1).sphereMark → SN'.sphereMark = (N' b'.1.1).sphereMark) ∧
    (sδ = rc * δ b.1.1 → sδ' = rc * δ' b'.1.1) ∧
    (|SN.scale / (N b.1.1).scale - 1| ≤ rc * δ b.1.1 →
      |SN'.scale / (N' b'.1.1).scale - 1| ≤ rc * δ' b'.1.1) ∧
    ((∀ x : neckBuffer sδ,
        ∀ hx : (x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)) ∈ neckBuffer (δ b.1.1),
        SN.chart x = (N b.1.1).chart ⟨(x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)), hx⟩) →
      ∀ x : neckBuffer sδ',
        ∀ hx : (x.1.1, (if b'.1.2 then 1 else -1) * (1 + x.1.2)) ∈ neckBuffer (δ' b'.1.1),
        SN'.chart x =
          (N' b'.1.1).chart ⟨(x.1.1, (if b'.1.2 then 1 else -1) * (1 + x.1.2)), hx⟩) ∧
    ((∀ x : neckBuffer sδ,
        (x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)) ∈ neckBuffer (δ b.1.1)) →
      ∀ x : neckBuffer sδ',
        (x.1.1, (if b'.1.2 then 1 else -1) * (1 + x.1.2)) ∈ neckBuffer (δ' b'.1.1)) := by
  subst hP hQ hD hN
  cases hX
  cases hU
  cases hh
  cases hδ
  cases ho
  cases hNk
  cases hb
  subst hsδ hsk
  cases hSN
  exact ⟨rfl, id, id, id, id, id⟩

private theorem p5l_order_transport
    {P P' Q Q' D₀ N₀ D₁ N₁ : OrientedThreeStage.{u}}
    (hP : P = P') (hQ : Q = Q') (hD : D₀ = D₁) (hN : N₀ = N₁)
    {X : SmoothCutCapTransition P Q D₀ N₀} {X' : SmoothCutCapTransition P' Q' D₁ N₁}
    (hX : HEq X X') {o : X.trace.tubes.Index → ℕ} {o' : X'.trace.tubes.Index → ℕ}
    (ho : HEq o' o) (c : ℕ) (hc : ∀ α, c ≤ o α) : ∀ α, c ≤ o' α := by
  subst hP hQ hD hN
  cases hX
  cases ho
  exact hc

private theorem p5l_metric_cast_open_heq {P : OrientedThreeStage.{u}}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    (g : SmoothRiemannianMetric ThreeModel U) : HEq (hUV ▸ g) g := by
  cases hUV
  exact HEq.rfl

theorem native_tower_components_C12X {H K : RetainedCoreHistory.{u}} {j : Fin H.eventCount}
    {i : Fin K.eventCount} {c : ℝ}
    (hsame : MetricCutCapEvent.SamePresentation
      (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (K.coreEvent i) c).toMetricCutCapEvent
      (H.toHistory.event j)) :
    K.stage i.castSucc = H.stage j.castSucc ∧ K.stage i.succ = H.stage j.succ ∧
    (K.toHistory.event i).discarded = (H.toHistory.event j).discarded ∧
    (K.toHistory.event i).capped = (H.toHistory.event j).capped ∧
    HEq (K.toHistory.event i).transition (H.toHistory.event j).transition ∧
    HEq (K.toHistory.event i).incoming.terminalRegularOpen
      (H.toHistory.event j).incoming.terminalRegularOpen ∧
    HEq (K.toHistory.event i).terminal.metric (H.toHistory.event j).terminal.metric := by
  have hopen := DifferentialGeometry.RicciFlow.Surgery.translated_terminal_open (K.coreEvent i).incoming c
  have hmetric : HEq (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (K.coreEvent i) c).terminal.metric
      (K.coreEvent i).terminal.metric :=
    p5l_metric_cast_open_heq hopen.symm (K.coreEvent i).terminal.metric
  exact ⟨hsame.incomingStage_eq, hsame.outgoingStage_eq, hsame.discarded_eq, hsame.capped_eq,
    hsame.transition_heq, (heq_of_eq hopen.symm).trans hsame.terminalRegion_heq,
    hmetric.symm.trans hsame.terminalMetric_heq⟩

theorem exists_rewindowed_linked_record_C12X {H K : RetainedCoreHistory.{u}}
    {j : Fin H.eventCount} {i : Fin K.eventCount} {c : ℝ} {q fp : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory j q) (FR : GeometricCutoffRecord K.toHistory i fp)
    (hsame : MetricCutCapEvent.SamePresentation
      (DifferentialGeometry.RicciFlow.Surgery.translate_retained_event (K.coreEvent i) c).toMetricCutCapEvent
      (H.toHistory.event j))
    (hδ : HEq R.delta FR.delta) (ho : HEq R.order FR.order) (hN : HEq R.neck FR.neck)
    (hfixed : fp.fixed = q.fixed) (hrc : fp.recenterConstant = q.recenterConstant)
    (hraw : ∀ b' : (H.toHistory.event j).RetainedBoundaryIndex,
      ∃ (b : (K.toHistory.event i).RetainedBoundaryIndex)
        (raw : (H.toHistory.event j).PresentedStaticCap q.fixed fp.modelRadius fp.modelOrder
          fp.modelAccuracy b'),
        HEq b b' ∧ raw.hasCanonicalWindow ∧ raw.delta = (FR.static b).delta ∧
        raw.order = (FR.static b).order ∧ HEq raw.neck (FR.static b).neck ∧
        raw.witness.windowMetric = (FR.static b).witness.windowMetric)
    (hlink : ∀ b, linkedCanonicalWindow_C11E (FR.static b))
    {D ζ : ℝ} {m : ℕ} (hD : 0 < D) (hcap : StandardCap.transitionEnd < D + 1)
    (hDfp : D ≤ fp.modelRadius) (hm : m ≤ fp.modelOrder) (hζ : fp.modelAccuracy ≤ ζ) :
    ∃ R' : GeometricCutoffRecord H.toHistory j
        (q.withModelWindow D m ζ hD (fp.modelAccuracy_pos.trans_le hζ)),
      ∀ b', linkedCanonicalWindow_C11E (R'.static b') := by
  obtain ⟨hP, hQ, hD₀, hN₀, hX, hU, hh⟩ := native_tower_components_C12X hsame
  choose bf raw hb hcan hrd hro hrn hrw using hraw
  have ht := fun b' => p5l_recenter_transport hP hQ hD₀ hN₀ hX hU hh hδ ho hN (bf b') b'
    (hb b') (hrd b') (hro b') (hrn b') q.recenterConstant
  have horder : ∀ α, m + 6 ≤ R.order α :=
    p5l_order_transport hP hQ hD₀ hN₀ hX ho (m + 6) fun α =>
      (Nat.add_le_add_right hm 6).trans ((le_max_left _ _).trans (FR.order_lower α))
  let S' : ∀ b', (H.toHistory.event j).PresentedStaticCap q.fixed D m ζ b' := fun b' =>
    (raw b').restrictCanonicalWindow (hcan b') hD hDfp hm hζ
  refine ⟨{ R with
      order_lower := fun α => max_le (horder α) ((le_max_right _ _).trans (R.order_lower α))
      static := S'
      recenter_scale := fun b' => (S' b').neck.scale_scalar
      recenter_mark := fun b' => (ht b').2.1 (FR.recenter_mark (bf b'))
      recenter_delta := fun b' => (ht b').2.2.1 (by
        rw [← hrc]
        exact FR.recenter_delta (bf b'))
      recenter_scale_comparison := fun b' => (ht b').2.2.2.1 (by
        rw [← hrc]
        exact FR.recenter_scale_comparison (bf b'))
      recenter_chart := fun b' => (ht b').2.2.2.2.1 (FR.recenter_chart (bf b'))
      recenter_in_buffer := fun b' => (ht b').2.2.2.2.2 (FR.recenter_in_buffer (bf b')) }, ?_⟩
  intro b'
  exact linkedCanonicalWindow_restrictCanonicalWindow_C12X (raw b') (hcan b') hD hDfp hm hζ hcap
    (linkedCanonicalWindow_of_terminal_heq_C12X hP hU hh hfixed (FR.static (bf b')) (raw b')
      (hcan b') (hrd b') (ht b').1 (hrw b') (hlink (bf b')))

end DifferentialGeometry.RicciFlow.LongTime
