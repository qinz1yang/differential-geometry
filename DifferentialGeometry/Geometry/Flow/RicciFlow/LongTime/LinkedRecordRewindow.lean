module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem linkedCanonicalWindow_restrictCanonicalWindow
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
    (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε')
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D' + 1)
    (hlink : linkedCanonicalWindow S) :
    linkedCanonicalWindow (S.restrictCanonicalWindow hS hD' hD'D hm hε) := by
  obtain ⟨x₀, δ, k, d, w, hscale, hmetric, hcover, hδ, hk⟩ := hlink
  let w' := (w.weakenOrderAccuracy hm hε).restrictWindow hD' hD'D
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  have heq' : w'.windowMetric =
      (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.windowMetric := by
    rw [EventData.MetricCutCapEvent.PresentedStaticCap.restrictCanonicalWindow_windowMetric]
    dsimp only [w']
    rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      Surgery.StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric,
      heq]
  refine ⟨x₀, δ, k, d, w', hscale, ?_, ?_, hδ, hk⟩
  · intro x v z
    rw [heq']
    exact (S.restrictCanonicalWindow hS hD' hD'D hm hε).window_inner x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    refine ⟨⟨x.val, hx.trans_lt hcap⟩, hx, ?_⟩
    change S.window
      ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hD'D (le_refl 1))⟩ =
        S.inclusion (S.witness.cap z)
    exact hpoint

private theorem p5l_datum_transport {P P' : ThreeManifold.EventData.OrientedThreeStage.{u}} (hP : P = P')
    {U : TopologicalSpace.Opens P.Carrier} {U' : TopologicalSpace.Opens P'.Carrier}
    (hU : HEq U U') {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U'} (hh : HEq h h')
    {δ : ℝ} {k : ℕ} (x₀ : U) (d : normalizedDatum h x₀ δ k) {A : ℝ} {hA : 0 < A}
    {D ε : ℝ} {m : ℕ}
    (w : Surgery.StandardCap.CanonicalStaticInsertionWitness
      d A hA D m ε) :
    ∃ (x₀' : U') (d' : normalizedDatum h' x₀' δ k)
      (w' : Surgery.StandardCap.CanonicalStaticInsertionWitness
        d' A hA D m ε),
      w'.windowMetric = w.windowMetric ∧ metricScalarAt h' x₀' = metricScalarAt h x₀ := by
  subst hP
  cases hU
  cases hh
  exact ⟨x₀, d, w, rfl, rfl⟩

theorem linkedCanonicalWindow_of_terminal_heq
    {P Q P' Q' : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hP : P = P')
    (hU : HEq E.incoming.terminalRegularOpen E'.incoming.terminalRegularOpen)
    (hh : HEq E.terminal.metric E'.terminal.metric)
    {fixed fixed' : StaticCap.StaticCapScaffold} (hfixed : fixed = fixed') {D ε : ℝ} {m : ℕ}
    {b : E.RetainedBoundaryIndex} {b' : E'.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (S' : E'.PresentedStaticCap fixed' D m ε b')
    (hS' : S'.hasCanonicalWindow) (hdelta : S'.delta = S.delta)
    (hscale : S'.neck.scale = S.neck.scale)
    (hwin : S'.witness.windowMetric = S.witness.windowMetric)
    (hlink : linkedCanonicalWindow S) : linkedCanonicalWindow S' := by
  subst hfixed
  obtain ⟨x₀, δ, k, d, w, hscale0, hmetric, -, hδ, hk⟩ := hlink
  obtain ⟨-, -, -, -, -, -, -, hcover⟩ := hS'
  obtain ⟨x₀', d', w', hw', hsc'⟩ := p5l_datum_transport hP hU hh x₀ d w
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  refine ⟨x₀', δ, k, d', w', hsc'.trans (hscale0.trans hscale.symm), ?_, hcover,
    hδ.trans_eq hdelta.symm, hk⟩
  intro x v z
  rw [hw', heq, ← hwin]
  exact S'.window_inner x v z

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem normalizedNeck_recenter_transport
    {P P' Q Q' D₀ N₀ D₁ N₁ : ThreeManifold.EventData.OrientedThreeStage.{u}}
    (hP : P = P') (hQ : Q = Q') (hD : D₀ = D₁) (hN : N₀ = N₁)
    {X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀} {X' : ThreeManifold.Surgery.SmoothCutCapTransition P' Q' D₁ N₁}
    (hX : HEq X X')
    {U : TopologicalSpace.Opens P.Carrier} {U' : TopologicalSpace.Opens P'.Carrier}
    (hU : HEq U U') {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U'} (hh : HEq h h')
    {δ : X.trace.tubes.Index → ℝ} {δ' : X'.trace.tubes.Index → ℝ} (hδ : HEq δ' δ)
    {o : X.trace.tubes.Index → ℕ} {o' : X'.trace.tubes.Index → ℕ} (ho : HEq o' o)
    {N : ∀ α, StaticCap.NormalizedNeck h (δ α) (o α)} {N' : ∀ α, StaticCap.NormalizedNeck h' (δ' α) (o' α)}
    (hNk : HEq N' N)
    (b : {β : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere β y ∈ X.trace.retainedCore})
    (b' : {β : X'.trace.tubes.Boundary //
      ∀ y, X'.trace.tubes.coreBoundarySphere β y ∈ X'.trace.retainedCore})
    (hb : HEq b b')
    {sδ sδ' : ℝ} {sk sk' : ℕ} (hsδ : sδ' = sδ) (hsk : sk' = sk)
    {SN : StaticCap.NormalizedNeck h sδ sk} {SN' : StaticCap.NormalizedNeck h' sδ' sk'} (hSN : HEq SN' SN)
    (rc : ℝ) :
    SN'.scale = SN.scale ∧
    (SN.sphereMark = (N b.1.1).sphereMark → SN'.sphereMark = (N' b'.1.1).sphereMark) ∧
    (sδ = rc * δ b.1.1 → sδ' = rc * δ' b'.1.1) ∧
    (|SN.scale / (N b.1.1).scale - 1| ≤ rc * δ b.1.1 →
      |SN'.scale / (N' b'.1.1).scale - 1| ≤ rc * δ' b'.1.1) ∧
    ((∀ x : StaticCap.neckBuffer sδ,
        ∀ hx : (x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)) ∈ StaticCap.neckBuffer (δ b.1.1),
        SN.chart x = (N b.1.1).chart ⟨(x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)), hx⟩) →
      ∀ x : StaticCap.neckBuffer sδ',
        ∀ hx : (x.1.1, (if b'.1.2 then 1 else -1) * (1 + x.1.2)) ∈ StaticCap.neckBuffer (δ' b'.1.1),
        SN'.chart x =
          (N' b'.1.1).chart ⟨(x.1.1, (if b'.1.2 then 1 else -1) * (1 + x.1.2)), hx⟩) ∧
    ((∀ x : StaticCap.neckBuffer sδ,
        (x.1.1, (if b.1.2 then 1 else -1) * (1 + x.1.2)) ∈ StaticCap.neckBuffer (δ b.1.1)) →
      ∀ x : StaticCap.neckBuffer sδ',
        (x.1.1, (if b'.1.2 then 1 else -1) * (1 + x.1.2)) ∈ StaticCap.neckBuffer (δ' b'.1.1)) := by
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

theorem normalizedNeck_order_transport
    {P P' Q Q' D₀ N₀ D₁ N₁ : ThreeManifold.EventData.OrientedThreeStage.{u}}
    (hP : P = P') (hQ : Q = Q') (hD : D₀ = D₁) (hN : N₀ = N₁)
    {X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀} {X' : ThreeManifold.Surgery.SmoothCutCapTransition P' Q' D₁ N₁}
    (hX : HEq X X') {o : X.trace.tubes.Index → ℕ} {o' : X'.trace.tubes.Index → ℕ}
    (ho : HEq o' o) (c : ℕ) (hc : ∀ α, c ≤ o α) : ∀ α, c ≤ o' α := by
  subst hP hQ hD hN
  cases hX
  cases ho
  exact hc

private theorem p5l_metric_cast_open_heq {P : ThreeManifold.EventData.OrientedThreeStage.{u}}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U) : HEq (hUV ▸ g) g := by
  cases hUV
  exact HEq.rfl

theorem native_tower_components {H K : RetainedCoreHistory.{u}} {j : Fin H.eventCount}
    {i : Fin K.eventCount} {c : ℝ}
    (hsame : EventData.MetricCutCapEvent.SamePresentation
      (DifferentialGeometry.RicciFlow.Surgery.translateRetainedCoreEvent (K.coreEvent i) c).toMetricCutCapEvent
      (H.toHistory.event j)) :
    K.stage i.castSucc = H.stage j.castSucc ∧ K.stage i.succ = H.stage j.succ ∧
    (K.toHistory.event i).discarded = (H.toHistory.event j).discarded ∧
    (K.toHistory.event i).capped = (H.toHistory.event j).capped ∧
    HEq (K.toHistory.event i).transition (H.toHistory.event j).transition ∧
    HEq (K.toHistory.event i).incoming.terminalRegularOpen
      (H.toHistory.event j).incoming.terminalRegularOpen ∧
    HEq (K.toHistory.event i).terminal.metric (H.toHistory.event j).terminal.metric := by
  have hopen := DifferentialGeometry.RicciFlow.Surgery.translated_terminal_open (K.coreEvent i).incoming c
  have hmetric : HEq (DifferentialGeometry.RicciFlow.Surgery.translateRetainedCoreEvent (K.coreEvent i) c).terminal.metric
      (K.coreEvent i).terminal.metric :=
    p5l_metric_cast_open_heq hopen.symm (K.coreEvent i).terminal.metric
  exact ⟨hsame.incomingStage_eq, hsame.outgoingStage_eq, hsame.discarded_eq, hsame.capped_eq,
    hsame.transition_heq, (heq_of_eq hopen.symm).trans hsame.terminalRegion_heq,
    hmetric.symm.trans hsame.terminalMetric_heq⟩

theorem exists_rewindowed_linked_record {H K : RetainedCoreHistory.{u}}
    {j : Fin H.eventCount} {i : Fin K.eventCount} {c : ℝ} {q fp : CutoffParameters}
    (R : GeometricCutoffRecord H.toHistory j q) (FR : GeometricCutoffRecord K.toHistory i fp)
    (hsame : EventData.MetricCutCapEvent.SamePresentation
      (DifferentialGeometry.RicciFlow.Surgery.translateRetainedCoreEvent (K.coreEvent i) c).toMetricCutCapEvent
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
    (hlink : ∀ b, linkedCanonicalWindow (FR.static b))
    {D ζ : ℝ} {m : ℕ} (hD : 0 < D) (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1)
    (hDfp : D ≤ fp.modelRadius) (hm : m ≤ fp.modelOrder) (hζ : fp.modelAccuracy ≤ ζ) :
    ∃ R' : GeometricCutoffRecord H.toHistory j
        (q.withModelWindow D m ζ hD (fp.modelAccuracy_pos.trans_le hζ)),
      ∀ b', linkedCanonicalWindow (R'.static b') := by
  obtain ⟨hP, hQ, hD₀, hN₀, hX, hU, hh⟩ := native_tower_components hsame
  choose bf raw hb hcan hrd hro hrn hrw using hraw
  have ht := fun b' => normalizedNeck_recenter_transport hP hQ hD₀ hN₀ hX hU hh hδ ho hN (bf b') b'
    (hb b') (hrd b') (hro b') (hrn b') q.recenterConstant
  have horder : ∀ α, m + 6 ≤ R.order α :=
    normalizedNeck_order_transport hP hQ hD₀ hN₀ hX ho (m + 6) fun α =>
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
  exact linkedCanonicalWindow_restrictCanonicalWindow (raw b') (hcan b') hD hDfp hm hζ hcap
    (linkedCanonicalWindow_of_terminal_heq hP hU hh hfixed (FR.static (bf b')) (raw b')
      (hcan b') (hrd b') (ht b').1 (hrw b') (hlink (bf b')))

end DifferentialGeometry.RicciFlow.LongTime
