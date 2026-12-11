module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalarEvolutionRate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapCurvatureJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowPersistence
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedBufferedCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosenessWindowedWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

section LinkedWindowTransportSource

open DifferentialGeometry.RicciFlow.Surgery (TerminalStaticPresentation TerminalStaticPresentation.ofPresented TerminalStaticPresentation.toPresented TerminalStaticPresentation.castOpen TerminalStaticPresentation.delta TerminalStaticPresentation.order TerminalStaticPresentation.neck TerminalStaticPresentation.witness TerminalStaticPresentation.inclusion)
open DifferentialGeometry.RicciFlow.Surgery (metricCutCapEvent_heq_of_retainedCoreEvent_heq)

set_option autoImplicit false
noncomputable section

open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : StaticCap.StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ} {b : E.RetainedBoundaryIndex}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
    {P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a' s' : ℝ} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s) (hE : HEq E' E)
    {fixed' : StaticCap.StaticCapScaffold} {D' ε' : ℝ} {m' : ℕ}
    (hf : fixed' = fixed) (hD : D' = D) (hm : m' = m) (hε : ε' = ε)
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b)
    (S' : ∀ b : E'.RetainedBoundaryIndex, E'.PresentedStaticCap fixed' D' m' ε' b)
    (hS : HEq S' S) (hlinked : ∀ b, (S b).hasLinkedCanonicalWindow) :
    ∀ b, (S' b).hasLinkedCanonicalWindow := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases hf
  cases hD
  cases hm
  cases hε
  cases eq_of_heq hS
  exact hlinked

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_restrictCanonicalWindow
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
    (hl : S.hasLinkedCanonicalWindow)
    (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε')
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D' + 1) :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).hasLinkedCanonicalWindow := by
  obtain ⟨x₀, δ, k, d, w, hscale, hmetric, hcover, hδS, hk⟩ := hl
  let w' := (w.weakenOrderAccuracy hm hε).restrictWindow hD' hD'D
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  have heq' : w'.windowMetric =
      (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.windowMetric := by
    rw [EventData.MetricCutCapEvent.PresentedStaticCap.restrictCanonicalWindow_windowMetric]
    dsimp only [w']
    rw [StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric, heq]
  refine ⟨x₀, δ, k, d, w', hscale, ?_, ?_, hδS, hk⟩
  · intro x v z
    rw [heq']
    exact (S.restrictCanonicalWindow hS hD' hD'D hm hε).window_inner x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    let y : StaticCap.standardCapWindow D' := ⟨x.val, hx.trans_lt hcap⟩
    refine ⟨y, hx, ?_⟩
    change S.window
      ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hD'D (le_refl 1))⟩ =
        S.inclusion (S.witness.cap z)
    exact hpoint

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
  {D ε : ℝ} {m : ℕ}

theorem hasLinkedCanonicalWindow_restrictModelWindow (R : GeometricCutoffRecord H i p)
    (hR : ∀ b, (R.static b).hasCanonicalWindow)
    (hl : ∀ b, (R.static b).hasLinkedCanonicalWindow)
    (hD : 0 < D) (hDp : D ≤ p.modelRadius) (hm : m ≤ p.modelOrder)
    (hε : p.modelAccuracy ≤ ε) (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D + 1)
    (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).hasLinkedCanonicalWindow :=
  EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_restrictCanonicalWindow
    (R.static b) (hR b) (hl b) hD hDp hm hε hcap

end GeometricCutoffRecord

theorem linked_of_record_static_heq {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
    {p p' : CutoffParameters} (R : GeometricCutoffRecord H i p) (R' : GeometricCutoffRecord H i p')
    (hf : p'.fixed = p.fixed) (hD : p'.modelRadius = p.modelRadius)
    (hm : p'.modelOrder = p.modelOrder) (hε : p'.modelAccuracy = p.modelAccuracy)
    (hS : HEq R'.static R.static) (h : ∀ b, (R.static b).hasLinkedCanonicalWindow) :
    ∀ b, (R'.static b).hasLinkedCanonicalWindow :=
  EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
    rfl rfl rfl rfl HEq.rfl hf hD hm hε R.static R'.static hS h

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

private def TerminalStaticPresentation.Linked
    {P Q D₀ N₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀}
    {U : TopologicalSpace.Opens P.Carrier} {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {g : Q.Metric} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : {b : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore}}
    (S : TerminalStaticPresentation X U h g fixed D m ε b) : Prop :=
  ∃ (x₀ : U) (δ : ℝ) (k : ℕ) (d : normalizedDatum h x₀ δ k)
    (w : DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
      d fixed.collarLength fixed.collar_pos D m ε),
    metricScalarAt h x₀ = (TerminalStaticPresentation.neck S).scale ∧
    (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
      (TerminalStaticPresentation.neck S).scale *
        g.inner (((TerminalStaticPresentation.inclusion S).comp
            (TerminalStaticPresentation.witness S).window) x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((TerminalStaticPresentation.inclusion S).comp
          (TerminalStaticPresentation.witness S).window) x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((TerminalStaticPresentation.inclusion S).comp
          (TerminalStaticPresentation.witness S).window) x z)) ∧
    (∀ z : Topology.Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow D,
      ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      ((TerminalStaticPresentation.inclusion S).comp
        (TerminalStaticPresentation.witness S).window) x =
        TerminalStaticPresentation.inclusion S ((TerminalStaticPresentation.witness S).cap z)) ∧
    δ ≤ TerminalStaticPresentation.delta S ∧ 2 * ⌊δ⁻¹⌋₊ ≤ k

private theorem TerminalStaticPresentation.castOpen_linked
    {P Q D₀ N₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g : Q.Metric}
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : {b : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore}}
    (S : TerminalStaticPresentation X U h g fixed D m ε b) (hS : S.Linked) :
    (TerminalStaticPresentation.castOpen hUV S).Linked := by
  cases hUV
  exact hS

private theorem TerminalStaticPresentation.ofPresented_linked
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasLinkedCanonicalWindow) :
    (TerminalStaticPresentation.ofPresented S).Linked := hS

private theorem TerminalStaticPresentation.toPresented_linked
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : TerminalStaticPresentation E.transition E.incoming.terminalRegularOpen
      E.terminal.metric E.outputMetric fixed D m ε b) (hS : S.Linked) :
    (TerminalStaticPresentation.toPresented S).hasLinkedCanonicalWindow := hS

theorem translatePresentedStaticCap_linked
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {a s : ℝ} (E : RetainedCoreEvent P Q a s) (c : ℝ)
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : E.toMetricCutCapEvent.RetainedBoundaryIndex}
    (S : E.toMetricCutCapEvent.PresentedStaticCap fixed D m ε b)
    (hS : S.hasLinkedCanonicalWindow) :
    (translatePresentedStaticCap E c S).hasLinkedCanonicalWindow := by
  unfold translatePresentedStaticCap
  have h1 := TerminalStaticPresentation.ofPresented_linked S hS
  have h2 := TerminalStaticPresentation.castOpen_linked
    (U := E.toMetricCutCapEvent.incoming.terminalRegularOpen)
    (translated_terminal_open E.incoming c).symm
    (TerminalStaticPresentation.ofPresented S) h1
  exact TerminalStaticPresentation.toPresented_linked _ h2

theorem cover_events {K J : RetainedCoreHistory.{v}} {c : ℝ} {n : ℕ}
    (A : AffineEventPrefix K J c n (Fin.last K.eventCount)) (hn : n ≤ J.eventCount)
    {P : Fin J.eventCount → Prop} (hold : ∀ i : Fin n, P (i.castLE hn))
    (htail : ∀ i : Fin K.eventCount, P (A.eventIndex i)) (j : Fin J.eventCount) : P j := by
  by_cases hj : j.val < n
  · have hji : (⟨j.val, hj⟩ : Fin n).castLE hn = j := Fin.ext rfl
    rw [← hji]
    exact hold _
  · have hc := A.count_eq
    have hl : (Fin.last K.eventCount).val = K.eventCount := rfl
    let i : Fin K.eventCount := ⟨j.val - n, by omega⟩
    have hji : A.eventIndex i = j := by
      apply Fin.ext
      change n + (j.val - n) = j.val
      omega
    rw [← hji]
    exact htail i

theorem joined_static_linked
    {H K J : RetainedCoreHistory.{v}} {c : ℝ} (I : RawInitialPrefix H J)
    (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
    {pH pC q : CutoffParameters}
    (hqH : q.fixed = pH.fixed ∧ q.modelRadius = pH.modelRadius ∧ q.modelOrder = pH.modelOrder ∧
      q.modelAccuracy = pH.modelAccuracy)
    (hqC : q.fixed = pC.fixed ∧ q.modelRadius = pC.modelRadius ∧ q.modelOrder = pC.modelOrder ∧
      q.modelAccuracy = pC.modelAccuracy)
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC)
    (records : ∀ j : Fin J.eventCount, GeometricCutoffRecord J.toHistory j q)
    (hOld : ∀ i : Fin H.eventCount,
      HEq (records (i.castLE I.count_le)).static (old i).static)
    (hTail : ∀ i : Fin K.eventCount, HEq (records (A.eventIndex i)).static
      (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b)))
    (hlinkOld : ∀ i b, ((old i).static b).hasLinkedCanonicalWindow)
    (hlinkCoarse : ∀ i b, ((coarse i).static b).hasLinkedCanonicalWindow) :
    ∀ j b, ((records j).static b).hasLinkedCanonicalWindow := by
  refine cover_events A I.count_le
    (P := fun j => ∀ b, ((records j).static b).hasLinkedCanonicalWindow) ?_ ?_
  · intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
      (I.stage_eq i.castSucc) (I.stage_eq i.succ)
      (I.time_eq i.castSucc) (I.time_eq i.succ)
      (metricCutCapEvent_heq_of_retainedCoreEvent_heq
        (I.stage_eq i.castSucc) (I.stage_eq i.succ)
        (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i))
      hqH.1 hqH.2.1 hqH.2.2.1 hqH.2.2.2 (old i).static (records (i.castLE I.count_le)).static
      (hOld i) (hlinkOld i)
  · intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
      (A.stage_eq i.castSucc) (A.stage_eq i.succ)
      (A.time_eq i.castSucc) (A.time_eq i.succ)
      (metricCutCapEvent_heq_of_retainedCoreEvent_heq
        (A.stage_eq i.castSucc) (A.stage_eq i.succ)
        (A.time_eq i.castSucc) (A.time_eq i.succ) (A.event_heq i))
      hqC.1 hqC.2.1 hqC.2.2.1 hqC.2.2.2
      (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b))
      (records (A.eventIndex i)).static (hTail i)
      (fun b => translatePresentedStaticCap_linked (K.coreEvent i) c
        ((coarse i).static b) (hlinkCoarse i b))

end DifferentialGeometry.RicciFlow.Surgery
end
end LinkedWindowTransportSource

section SlabStartDerivativeBoundsSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_scalar_lt_at_initial_slab_start (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ H : EventData.ObservedHistory.{u}, InitialIdentification P₀ g₀ H →
      ∀ {s : ℝ} (G : (H.stage 0).IncomingSlab (H.time 0) s),
      G.flow.metric (H.time 0) = H.initialMetric 0 →
      ∀ y : (H.stage 0).Carrier, G.flow.scalar (H.time 0) y < Q₀ := by
  obtain ⟨τ, Qb, hτ, hQb, hbound⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_uniform_initial_scalar_bound_of_isometry.{u, u} P₀ g₀
  refine ⟨Qb, hQb, fun H A s G hG y => ?_⟩
  have key : ∀ {a : ℝ}, a = 0 → ∀ F : (H.stage 0).IncomingSlab a s,
      F.flow.metric a = H.initialMetric 0 → F.flow.scalar a y < Qb := by
    intro a ha F hF
    subst ha
    refine hbound F A.map (fun x v w => ?_) 0 ⟨le_rfl, hτ.le⟩ F.lt y
    rw [hF]
    exact A.metric_eq x v w
  exact key H.time_zero G hG

theorem exists_abs_derivWithin_Ici_scalar_le_at_cap_slab_start :
    ∃ ε₀ Ccap : ℝ, 0 < ε₀ ∧ 0 ≤ Ccap ∧
      ∀ {H : EventData.ObservedHistory.{u}} {j : Fin H.eventCount} {p : CutoffParameters}
        (R : GeometricCutoffRecord H j p), p.modelAccuracy ≤ ε₀ → 4 ≤ p.modelOrder →
        DifferentialGeometry.Geometry.Neck.transitionEnd < p.modelRadius → (∀ b, (R.static b).hasCanonicalWindow) →
      ∀ {s' : ℝ} (G : (H.stage j.succ).IncomingSlab (H.time j.succ) s'),
        G.flow.metric (H.time j.succ) = H.initialMetric j.succ →
      ∀ y ∈ (H.event j).capRegion,
        |derivWithin (fun v => G.flow.scalar v y) (Ici (H.time j.succ)) (H.time j.succ)| ≤
          Ccap * G.flow.scalar (H.time j.succ) y ^ 2 := by
  obtain ⟨ε₀, c, B, hε₀, hc, hB, hcap⟩ := exists_presentedStaticCap_window_curvature_bounds.{u}
  set c' : ℝ := min c 1 with hc'def
  have hc' : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  set K : ℝ := B / c' ^ 4 with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨ε₀, (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 6 * Real.sqrt K +
    2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 4 * K, hε₀, by positivity, ?_⟩
  intro H j p R hε hm hD hcan s' G hG y hy
  have hGo : G.flow.metric (H.time j.succ) = (H.event j).outputMetric :=
    hG.trans (H.event_output j).symm
  obtain ⟨b, z, hz⟩ := hy
  have hb := (H.event j).retainedBoundary_of_presentation_cap_eq_inl hz
  obtain ⟨-, -, -, -, -, -, -, hwin⟩ := hcan ⟨b, hb⟩
  obtain ⟨x, hxT, hxw⟩ := hwin z
  have hyx : y = (R.static ⟨b, hb⟩).window x :=
    (Sum.inl_injective (hz.symm.trans ((R.static ⟨b, hb⟩).cap_eq z))).trans hxw.symm
  subst hyx
  obtain ⟨hRc, hJ⟩ := hcap (R.static ⟨b, hb⟩) hε hm x (hxT.trans_lt hD)
  set Qs := (R.static ⟨b, hb⟩).neck.scale with hQs
  have hQ := (R.static ⟨b, hb⟩).neck.scale_pos
  have hscalar : G.flow.scalar (H.time j.succ) ((R.static ⟨b, hb⟩).window x) =
      metricScalarAt (H.event j).outputMetric ((R.static ⟨b, hb⟩).window x) := by
    change metricScalarAt (G.flow.metric (H.time j.succ)) _ = _
    rw [hGo]
  set Rs := metricScalarAt (H.event j).outputMetric ((R.static ⟨b, hb⟩).window x)
  have hcQ : c' * Qs ≤ Rs := (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ.le).trans hRc
  have hRs : 0 ≤ Rs := (by positivity : (0 : ℝ) ≤ c' * Qs).trans hcQ
  have hjet : ∀ i ≤ 2, curvDerivNormSq i (G.flow.metric (H.time j.succ))
      ((R.static ⟨b, hb⟩).window x) ≤ K * G.flow.scalar (H.time j.succ)
        ((R.static ⟨b, hb⟩).window x) ^ (i + 2) := by
    intro i hi
    rw [hscalar, hGo]
    have hpow : c' ^ 4 * Qs ^ (i + 2) ≤ Rs ^ (i + 2) := by
      have h4 : c' ^ 4 ≤ c' ^ (i + 2) := pow_le_pow_of_le_one hc'.le hc'1 (by omega)
      calc c' ^ 4 * Qs ^ (i + 2) ≤ c' ^ (i + 2) * Qs ^ (i + 2) :=
            mul_le_mul_of_nonneg_right h4 (pow_nonneg hQ.le _)
        _ = (c' * Qs) ^ (i + 2) := (mul_pow _ _ _).symm
        _ ≤ Rs ^ (i + 2) := pow_le_pow_left₀ (by positivity) hcQ _
    calc curvDerivNormSq i (H.event j).outputMetric ((R.static ⟨b, hb⟩).window x)
        ≤ B * Qs ^ (i + 2) := hJ i hi
      _ = K * (c' ^ 4 * Qs ^ (i + 2)) := by rw [hKdef]; field_simp
      _ ≤ K * Rs ^ (i + 2) := mul_le_mul_of_nonneg_left hpow hK
  exact G.abs_derivWithin_Ici_scalar_le_at_start_of_curvature_jets hK (hjet 0 (by norm_num))
    (hjet 2 le_rfl)

namespace RetainedCoreHistory

theorem exists_slice_bounds_at_slab_start (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ Cs : ℝ≥0, ∀ Ctime : ℝ≥0, Cs ≤ Ctime →
      ∃ (Rs qs : ℝ) (ms : ℕ), 0 < qs ∧ ∀ qcan : ℝ, qs ≤ qcan →
      ∃ (δs ρs εs : ℝ), 0 < δs ∧ 0 < ρs ∧ 0 < εs ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εs → Rs ≤ p₀.modelRadius → ms ≤ p₀.modelOrder →
        δbound ≤ δs → ρbound ≤ ρs →
      ∀ H : RetainedCoreHistory.{u}, Nonempty (InitialIdentification P₀ g₀ H.toHistory) →
        p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
        H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
        Gk.flow.metric (H.time k) = H.initialMetric k →
        H.EventSlabsDerivative Ctime qcan k →
        (∀ y : (H.stage k).Carrier, ContinuousWithinAt (fun z : ℝ × (H.stage k).Carrier =>
          derivWithin (fun v => Gk.flow.scalar v z.2) (Ici z.1) z.1)
            (Ici (H.time k) ×ˢ univ) (H.time k, y)) ∧
        ∀ y : (H.stage k).Carrier, qcan < Gk.flow.scalar (H.time k) y →
          |derivWithin (fun v => Gk.flow.scalar v y) (Ici (H.time k)) (H.time k)| ≤
            Ctime * Gk.flow.scalar (H.time k) y ^ 2 := by
  obtain ⟨Q₀, hQ₀, hinit⟩ := exists_scalar_lt_at_initial_slab_start P₀ g₀
  obtain ⟨ε₀, Ccap, hε₀, hCcap, hcap⟩ := exists_abs_derivWithin_Ici_scalar_le_at_cap_slab_start.{u}
  refine ⟨⟨Ccap, hCcap⟩, fun Ctime hCt => ⟨DifferentialGeometry.Geometry.Neck.transitionEnd + 1, Q₀, 4, hQ₀,
    fun qcan hq => ⟨1, 1, ε₀, one_pos, one_pos, hε₀, ?_⟩⟩⟩
  intro p₀ δbound ρbound hε hRs hms _ _ H ⟨A⟩ _ p records hrec k s Gk hGk hder
  obtain ⟨-, hD, hmo, hacc, -, hcan, -, -⟩ := hrec
  refine ⟨Gk.continuousWithinAt_derivWithin_Ici_scalar_at_start, fun y hy => ?_⟩
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · exact absurd (hinit H.toHistory A Gk hGk y) (not_lt.mpr (hq.trans hy.le))
  · by_cases hc : y ∈ (H.toHistory.event j).capRegion
    · have hRD : DifferentialGeometry.Geometry.Neck.transitionEnd < p.modelRadius := by
        rw [hD]
        linarith
      refine (hcap (records j) (hacc ▸ hε) (hmo ▸ hms) hRD (hcan j) Gk hGk y hc).trans ?_
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hCt) (sq_nonneg _)
    · obtain ⟨p', hp'⟩ := (H.toHistory.event j).exists_regularCrossing_of_not_mem_capRegion
        (records j).old_eq_retained hc
      exact (H.toHistory.event j).abs_derivWithin_Ici_scalar_le_at_slab_start_of_regularCrossing
        Gk (hGk.trans (H.event_output j).symm) hp' (hder j Fin.castSucc_lt_succ) hy

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end SlabStartDerivativeBoundsSource

section CapWindowSliceComparisonSource

set_option autoImplicit false

noncomputable section

section StandardComparison

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff Topology NNReal ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_standard_comparison_of_cap_window_trace
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ P Creset Cbirth : ℝ, 0 < P ∧ 0 < Creset ∧ 0 < Cbirth ∧
    ∀ (D ε η : ℝ) (hD : 0 < D), 0 < ε → 0 < η → ∀ N : ℕ,
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ (t : ℝ) (hkt : H.time k < t), t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ k) (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
    ∃ (G : (H.stage k).IncomingSlab (H.time k) t) (L : G.TerminalLimitMetric),
      (∀ v, G.flow.metric v = Gk.flow.metric v) ∧
      G.terminalRegularRegion = univ ∧
      L.metric = (Gk.flow.metric t).restrictOpen G.terminalRegularOpen ∧
    ∃ (x₀ : (H.toHistory.event j).incoming.terminalRegularOpen) (δ : ℝ) (kd : ℕ)
      (d : normalizedDatum (H.toHistory.event j).terminal.metric x₀ δ kd)
      (w : StandardCap.CanonicalStaticInsertionWitness d p.fixed.collarLength p.fixed.collar_pos
        p.modelRadius p.modelOrder p.modelAccuracy),
      (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
        ((records j).static b).neck.scale * (H.initialMetric j.succ).inner
          (((records j).static b).window x)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window x v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window x z)) ∧
    ∃ hDD : D ≤ p.modelRadius,
    ∃ z : StaticCap.standardCapWindow D, z.val = x.val ∧
    ∃ hy : y ∈ G.terminalRegularRegion,
    ∃ Ξ : StaticCap.standardCapWindow D →
        H.toHistory.backwardSurvivorIncomingDomain j.succ k hl G,
      IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ ∧
      (∀ v, H.toHistory.backwardSurvivorMap j.succ k hl j.succ le_rfl hl (Ξ v).val =
        ((records j).static b).window
          (TopologicalSpace.Opens.inclusion
            (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow p.modelRadius from fun w hv =>
              (show ‖w‖ < D + 1 from hv).trans_le (add_le_add hDD (le_refl 1))) v)) ∧
      H.toHistory.backwardSurvivorIncomingMap j.succ k hl G (Ξ z) = ⟨y, hy⟩ ∧
      ∃ (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (H.toHistory.backwardSurvivorIncomingDomain j.succ k hl G))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := StaticCap.standardCapWindow D)),
        (∀ (i : Fin H.eventCount) (hf : j.succ ≤ i.castSucc) (hi : i.succ ≤ k),
          ∀ τ ∈ Icc (H.time i.castSucc) (H.time i.succ),
            gflow τ = (H.toHistory.backwardSurvivorSlabMetric j.succ k hl i hf hi τ).restrictOpen
              (H.toHistory.backwardSurvivorIncomingDomain j.succ k hl G)) ∧
        (∀ τ ∈ Icc (H.time k) t,
          gflow τ = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L τ) ∧
        IsSolutionOn S (RealTimeInterval.closed 0
            (((records j).static b).neck.scale * (t - H.time j.succ))
            (mul_nonneg ((records j).static b).neck.scale_pos.le
              (sub_nonneg.mpr ((H.time_strictMono.monotone hl).trans hkt.le)))) ∧ S.metric 0 = (w.restrictWindow hD hDD).windowMetric ∧
        (∀ τ, S.metric τ =
          localPullMetric (scaleMetric ((records j).static b).neck.scale
            ((records j).static b).neck.scale_pos
            (gflow (H.time j.succ + τ / ((records j).static b).neck.scale))) Ξ hΞ) ∧
        (∀ (v : StaticCap.standardCapWindow D) (i l : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
            (fun z : ℝ × StaticCap.standardCapWindow D => chartGramMatrix (S.metric z.1) v z.2 i l)
            (Icc 0 (((records j).static b).neck.scale * (t - H.time j.succ)) ×ˢ
              (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) v).baseSet)) ∧
        (∀ τ ∈ Icc 0 (((records j).static b).neck.scale * (t - H.time j.succ)),
          ∀ v : StaticCap.standardCapWindow D,
            normSq0S (S.metric τ) v 4 (S.rm04 τ v) ≤ P ^ 2 ∧
              |S.scalar τ v| ≤ Creset) ∧
        ∃ Q : StandardSolution,
          ENNReal.ofReal (((records j).static b).neck.scale * (t - H.time j.succ)) <
            Q.val.lifetime ∧
          ∀ τ ∈ Icc 0 (((records j).static b).neck.scale * (t - H.time j.succ)),
            (∀ i ≤ N, ∀ v : StaticCap.standardCapWindow D,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i (S.metric τ)
                ((Q.val.metric τ).restrictOpen (StaticCap.standardCapWindow D))
                (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) v < ε) ∧
            ∀ i ≤ 2, ∀ v : StaticCap.standardCapWindow D,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i (S.metric τ)
                ((Q.val.metric τ).restrictOpen (StaticCap.standardCapWindow D))
                (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (StaticCap.standardCapWindow D)) v < η := by
  obtain ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, hwindow⟩ :=
    EventData.ObservedHistory.exists_uniform_prepared_incoming_cap_window_flow_of_backward_trace.{u, 0, 0, u}
      Θ C hΘ hΘ1
  refine ⟨P, Creset, Cbirth, hP, hCreset, hCbirth, ?_⟩
  intro D ε η hD hε hη N
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ :=
    hwindow (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) D ε η hD hε hη N
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
    k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  obtain ⟨-, hradius, horder, haccuracy, -, hcanonical, hdelta, -⟩ := hfam
  obtain ⟨x₀, δ, kd, d, w, -, hwmetric, -⟩ := hcanonical j b
  set Sc := (records j).static b with hSc
  set q := Sc.neck.scale with hqdef
  have hq : 0 < q := Sc.neck.scale_pos
  have hR : R ≤ p.modelRadius := hradius ▸ hRp
  have hDD : D ≤ p.modelRadius :=
    (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 from zero_le_one)).trans (hDR.le.trans hR)
  let F := Gk.closedPrefix t hkt hts
  let G := F.restrictIncoming le_rfl F.lt le_rfl
  let L := F.endpointTerminalLimitMetric (H.stage k)
  have hreg : G.terminalRegularRegion = univ := F.terminalRegularRegion_eq_univ (H.stage k)
  have hmetric : ∀ x' (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x'), w.windowMetric.inner x' v z =
      q * (H.initialMetric j.succ).inner (Sc.window x')
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Sc.window x' v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Sc.window x' z) := by
    intro x' v z
    have ho : (H.toHistory.event j).outputMetric = H.initialMetric j.succ := H.event_output j
    rw [hwmetric x' v z, ho]
  have hdeltas : ∀ i : Fin H.eventCount, j.succ ≤ i.castSucc → i.succ ≤ k →
      ∀ c, (records i).delta c ≤ δ₀ :=
    fun i _ _ c => ((records i).delta_le c).trans ((hdelta i).trans hδb)
  have hslabs : ∀ i : Fin H.eventCount, j.succ ≤ i.castSucc → i.succ ≤ k →
      ∀ x' : (H.stage i.castSucc).Carrier, ∀ τ ∈ Ioo (H.time i.castSucc) (H.time i.succ),
        qcan < (H.toHistory.event i).incoming.flow.scalar τ x' →
        |derivWithin (fun v => (H.toHistory.event i).incoming.flow.scalar v x') (Iic τ) τ| ≤
          C * (H.toHistory.event i).incoming.flow.scalar τ x' ^ 2 :=
    fun i _ hi x' τ hτ hR => hderiv i (Fin.castSucc_lt_succ.trans_le hi) x' τ hτ hR
  have hfinal : ∀ x' : (H.stage k).Carrier, ∀ τ ∈ Ioo (H.time k) t,
      qcan < G.flow.scalar τ x' →
      |derivWithin (fun v => G.flow.scalar v x') (Iic τ) τ| ≤ C * G.flow.scalar τ x' ^ 2 :=
    fun x' τ hτ hR => hcur x' τ hτ hR
  have htime : q * (t - H.time j.succ) ≤ Θ := calc
    q * (t - H.time j.succ) ≤ q * (θcap * q⁻¹) :=
      mul_le_mul_of_nonneg_left hage hq.le
    _ = θcap := by rw [mul_left_comm, mul_inv_cancel₀ hq.ne', mul_one]
    _ ≤ Θ := hθ
  have hxz : (⟨x.val, hxD⟩ : StaticCap.standardCapWindow D).val = x.val := rfl
  have hanchor' : A.point j.succ le_rfl hl =
      Sc.window (TopologicalSpace.Opens.inclusion
        (show StaticCap.standardCapWindow D ≤ StaticCap.standardCapWindow p.modelRadius from fun w hv =>
          (show ‖w‖ < D + 1 from hv).trans_le (add_le_add hDD (le_refl 1)))
        ⟨x.val, hxD⟩) := hanchor
  refine ⟨G, L, fun _ => rfl, hreg, rfl, x₀, δ, kd, d, w, hmetric, hDD, ⟨x.val, hxD⟩, hxz, ?_⟩
  exact hwindow w hR (horder ▸ hmp) (haccuracy ▸ hζp) H.toHistory j.succ k hl t G L hGk
    Sc.window Sc.window_smooth q qcan a₀ hq hqcan hbirth haq hmetric p records hHI hlow
    hdeltas hslabs hfinal htime ⟨x.val, hxD⟩ y A hanchor'

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end StandardComparison

section DerivativeBounds

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M))

private theorem sq_le_div_sq_of_mul_le {c q R : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hR : c * q ≤ R) : q ^ 2 ≤ R ^ 2 / c ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (mul_nonneg hc.le hq) hR 2
  nlinarith [h]

theorem abs_derivWithin_scalar_le_of_scaled_curvature_jets
    (hS : IsSolutionOn S D) {t q B c : ℝ} (ht : t ∈ D.regular) (hq : 0 < q) (hB : 0 ≤ B)
    (hc : 0 < c) (x : M)
    (hjets : ∀ j ≤ 2, curvDerivNormSq j (S.metric t) x ≤ q ^ (j + 2) * B)
    (hR : c * q ≤ S.scalar t x) :
    |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤
      ((Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt B + 2 * (Module.finrank ℝ E : ℝ) ^ 4 * B) /
        c ^ 2 * S.scalar t x ^ 2 := by
  have hdiff : DifferentiableAt ℝ (fun s => S.scalar s x) t :=
    (hS.scalarTime (D.regular_subset ht) (fun _ h => h) x).differentiableAt
      (D.regular_mem_nhds ht)
  rw [hdiff.derivWithin (uniqueDiffWithinAt_Iic t)]
  have h0 : curvDerivNormSq 0 (S.metric t) x ≤ q ^ 2 * B := hjets 0 (by norm_num)
  have h2 : curvDerivNormSq 2 (S.metric t) x ≤ (q ^ 2) ^ 2 * B := by
    have h := hjets 2 le_rfl
    rwa [show q ^ (2 + 2) = (q ^ 2) ^ 2 by ring] at h
  have hb := abs_deriv_scalar_le_of_curvature_jets S hS ht x h0 h2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hb
  set n := (Module.finrank ℝ E : ℝ)
  have hT : 0 ≤ n ^ 6 * Real.sqrt B + 2 * n ^ 4 * B := by positivity
  have hq2 := sq_le_div_sq_of_mul_le hc hq.le hR
  calc |deriv (fun s => S.scalar s x) t|
      ≤ q ^ 2 * (n ^ 6 * Real.sqrt B + 2 * n ^ 4 * B) := by linarith
    _ ≤ S.scalar t x ^ 2 / c ^ 2 * (n ^ 6 * Real.sqrt B + 2 * n ^ 4 * B) :=
        mul_le_mul_of_nonneg_right hq2 hT
    _ = (n ^ 6 * Real.sqrt B + 2 * n ^ 4 * B) / c ^ 2 * S.scalar t x ^ 2 := by ring

omit [I.Boundaryless] in
theorem abs_scalarDifferential_le_of_scaled_curvature_jet
    {t q B c : ℝ} (hq : 0 < q) (hc : 0 < c) (x : M)
    (hfirst : curvDerivNormSq 1 (S.metric t) x ≤ q ^ 3 * B)
    (hR : c * q ≤ S.scalar t x) (v : TangentSpace I x) :
    |Evolution.Curvature.scalarDifferential S t x v| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) * S.scalar t x *
        Real.sqrt (S.scalar t x) * Real.sqrt ((S.metric t).inner x v v) := by
  have hb := abs_scalarDifferential_le_of_curvature_jet S x hfirst v
  have hsq : Real.sqrt (q ^ 3 * B) = q * Real.sqrt q * Real.sqrt B := by
    rw [Real.sqrt_mul (by positivity), show q ^ 3 = q ^ 2 * q by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le]
  rw [hsq] at hb
  set R := S.scalar t x
  have hqR : q ≤ R / c := by rw [le_div_iff₀ hc]; linarith
  have hsqrt : Real.sqrt q ≤ Real.sqrt R / Real.sqrt c := by
    rw [← Real.sqrt_div' _ hc.le]
    exact Real.sqrt_le_sqrt hqR
  have hRc : 0 ≤ R / c := div_nonneg (by nlinarith) hc.le
  have hprod : q * Real.sqrt q ≤ R * Real.sqrt R / (c * Real.sqrt c) := by
    have h := mul_le_mul hqR hsqrt (Real.sqrt_nonneg q) hRc
    rwa [div_mul_div_comm] at h
  set n := (Module.finrank ℝ E : ℝ)
  have hg := Real.sqrt_nonneg ((S.metric t).inner x v v)
  have hsB := Real.sqrt_nonneg B
  calc |Evolution.Curvature.scalarDifferential S t x v|
      ≤ n ^ 2 * (q * Real.sqrt q * Real.sqrt B) *
          Real.sqrt ((S.metric t).inner x v v) := hb
    _ = n ^ 2 * Real.sqrt B * (q * Real.sqrt q) *
          Real.sqrt ((S.metric t).inner x v v) := by ring
    _ ≤ n ^ 2 * Real.sqrt B * (R * Real.sqrt R / (c * Real.sqrt c)) *
          Real.sqrt ((S.metric t).inner x v v) := by gcongr
    _ = n ^ 2 * Real.sqrt B / (c * Real.sqrt c) * R * Real.sqrt R *
          Real.sqrt ((S.metric t).inner x v v) := by ring

theorem abs_scalar_derivatives_le_of_scaled_curvature_jets
    (hS : IsSolutionOn S D) {t q B c : ℝ} (ht : t ∈ D.regular) (hq : 0 < q) (hB : 0 ≤ B)
    (hc : 0 < c) (x : M)
    (hjets : ∀ j ≤ 2, curvDerivNormSq j (S.metric t) x ≤ q ^ (j + 2) * B)
    (hR : c * q ≤ S.scalar t x) :
    |derivWithin (fun s => S.scalar s x) (Iic t) t| ≤
      (((Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt B + 2 * (Module.finrank ℝ E : ℝ) ^ 4 * B) /
        c ^ 2 + (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) + 1) *
        S.scalar t x ^ 2 ∧
    ∀ v : TangentSpace I x,
      |Evolution.Curvature.scalarDifferential S t x v| ≤
        (((Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt B + 2 * (Module.finrank ℝ E : ℝ) ^ 4 * B) /
          c ^ 2 + (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) + 1) *
          S.scalar t x * Real.sqrt (S.scalar t x) * Real.sqrt ((S.metric t).inner x v v) := by
  have hd : 0 ≤ ((Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt B +
      2 * (Module.finrank ℝ E : ℝ) ^ 4 * B) / c ^ 2 := by positivity
  have hg : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) := by positivity
  have hR0 : 0 ≤ S.scalar t x := le_trans (by positivity) hR
  refine ⟨(abs_derivWithin_scalar_le_of_scaled_curvature_jets S hS ht hq hB hc x hjets hR).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hg]) (sq_nonneg _)), fun v => ?_⟩
  refine (abs_scalarDifferential_le_of_scaled_curvature_jet S hq hc x (hjets 1 (by norm_num)) hR
    v).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) hR0) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)

theorem metricScalarAt_backwardSurvivorIncomingMetric_terminal
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage last).Carrier)
    (hL : L.metric = g.restrictOpen G.terminalRegularOpen)
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    metricScalarAt (H.backwardSurvivorIncomingMetric first last hle G L s) x =
      metricScalarAt g x.val.val := by
  rw [backwardSurvivorIncomingMetric_terminal, metricScalarAt_localPull, hL,
    RicciRestriction.metricScalarAt_restrictOpen]
  rfl

theorem curvDerivNormSq_backwardSurvivorIncomingMetric_terminal
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage last).Carrier)
    (hL : L.metric = g.restrictOpen G.terminalRegularOpen) (j : ℕ)
    (x : H.backwardSurvivorIncomingDomain first last hle G) :
    curvDerivNormSq j (H.backwardSurvivorIncomingMetric first last hle G L s) x =
      curvDerivNormSq j g x.val.val := by
  rw [backwardSurvivorIncomingMetric_terminal, curvDerivNormSq_localPullMetric, hL,
    ← localPullMetric_subtype_val, curvDerivNormSq_localPullMetric]
  rfl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

private theorem exists_standard_cap_window_jet_scalar_bounds
    (Θ : ℝ) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ B c ε : ℝ, 0 ≤ B ∧ 0 < c ∧ 0 < ε ∧
      ∀ (D : ℝ) (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
        (Q : StandardSolution) (T : ℝ), T ∈ Icc 0 Θ →
      ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D,
        (∀ i ≤ 4, Convergence.metricDerivNorm i g
          ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) z ≤ ε) →
        (∀ i ≤ 2, curvDerivNormSq i g z ≤ B) ∧ c ≤ metricScalarAt g z := by
  obtain ⟨ε₀, A₀, hε₀, hA₀, hjet₀⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 0
  obtain ⟨ε₁, A₁, hε₁, hA₁, hjet₁⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 1
  obtain ⟨ε₂, A₂, hε₂, hA₂, hjet₂⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 2
  obtain ⟨eta, heta, hlower⟩ := exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ.le hΘ1
  obtain ⟨c₀, hc₀, hscalar₀⟩ := exists_standard_scalar_lower_bound
  set B : ℝ := A₀ + A₁ + A₂ with hBdef
  have hB : 0 ≤ B := by positivity
  set c : ℝ := c₀ / 2 with hcdef
  have hc : 0 < c := by positivity
  set ε : ℝ := min (min ε₀ ε₁) (min ε₂ eta) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ heta)
  refine ⟨B, c, ε, hB, hc, hε, ?_⟩
  intro D g Q T hTmem z hsmall
  have hT0 : 0 ≤ T := hTmem.1
  have hTΘ : T ≤ Θ := hTmem.2
  refine ⟨?_, ?_⟩
  · intro i hi
    interval_cases i
    · have h := hjet₀ _ g Q T hTmem z (fun i hi => (hsmall i (by omega)).trans
        ((min_le_left _ _).trans (min_le_left _ _)))
      linarith only [h, hBdef, hA₁, hA₂]
    · have h := hjet₁ _ g Q T hTmem z (fun i hi => (hsmall i (by omega)).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h, hBdef, hA₀, hA₂]
    · have h := hjet₂ _ g Q T hTmem z (fun i hi => (hsmall i (by omega)).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      linarith only [h, hBdef, hA₀, hA₁]
  · have h := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) g T hTmem z (fun i hi =>
      (hsmall i (by omega)).trans ((min_le_right _ _).trans (min_le_right _ _)))).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at h
    have hQ := hscalar₀ Q z.val T ⟨hT0, hTΘ.trans_lt hΘ1⟩
    have hdiv : c₀ ≤ c₀ / (1 - T) := by
      rw [le_div_iff₀ (by linarith only [hTΘ, hΘ1])]
      nlinarith only [mul_nonneg hc₀.le hT0]
    rw [hcdef]
    linarith only [h, hQ, hdiv]

theorem exists_derivative_gradient_bounds_of_cap_window_trace
    (Θ : ℝ) (C : ℝ≥0) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ Cbirth c C' : ℝ, 0 < Cbirth ∧ 0 < c ∧ 0 < C' ∧
    ∀ (D : ℝ), 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ k) (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
    c * ((records j).static b).neck.scale ≤ Gk.flow.scalar t y ∧
      |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤ C' * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          C' * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
  obtain ⟨P, Creset, Cbirth, -, -, hCbirth, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} Θ C hΘ hΘ1
  obtain ⟨B, c, ε, hB, hc, hε, hbounds⟩ :=
    exists_standard_cap_window_jet_scalar_bounds Θ hΘ hΘ1
  let Cderiv : ℝ := ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 6 * Real.sqrt B +
    2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 4 * B) / c ^ 2 +
    (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) + 1
  have hCderiv : 0 < Cderiv := by dsimp only [Cderiv]; positivity
  refine ⟨Cbirth, c, Cderiv, hCbirth, hc, hCderiv, ?_⟩
  intro D hD
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ := hbridge D ε ε hD hε hε 4
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
    k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  set dG : ℝ := |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| with hdGdef
  set aG := Evolution.Curvature.scalarDifferential Gk.flow t y with haGdef
  set rG : ℝ := Gk.flow.scalar t y with hrGdef
  set gG := Gk.flow.metric t with hgGdef
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  obtain ⟨G, L, -, -, hL, -, -, -, -, -, -, -, z, -, hy, Ξ, -, -, hΞmark, hΞ, gflow, S, -, hS2,
      -, -, hS5, -, -, Q, -, hclose⟩ :=
    hwindow H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
      k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  have hjt : H.time j.succ < t := (H.time_strictMono.monotone hl).trans_lt hkt
  set T := q * (t - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTΘ : T ≤ Θ := by
    calc
      T ≤ q * (θcap * q⁻¹) := mul_le_mul_of_nonneg_left hage hq.le
      _ = θcap := by rw [mul_left_comm, mul_inv_cancel₀ hq.ne', mul_one]
      _ ≤ Θ := hθ
  have hTmem : T ∈ Icc 0 Θ := ⟨hT0, hTΘ⟩
  have hclT := (hclose T ⟨hT0, le_rfl⟩).1
  have hsmall := fun (i : ℕ) (hi : i ≤ 4) => (hclT i hi z).le
  obtain ⟨hjS, hRS⟩ := hbounds D (S.metric T) Q T hTmem z hsmall
  have htimeT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST : S.metric T = localPullMetric (scaleMetric q hq (gflow t)) Ξ hΞ := by
    have h := hS5 T
    rwa [htimeT] at h
  have hgt : gflow t = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L t :=
    hS2 t ⟨hkt.le, le_rfl⟩
  have hpoint : (Ξ z).val.val = y :=
    congrArg Subtype.val hΞmark
  have hscalarT : metricScalarAt (S.metric T) z = q⁻¹ * rG := by
    rw [hST, metricScalarAt_localPullMetric_scaleMetric, hgt,
      EventData.ObservedHistory.metricScalarAt_backwardSurvivorIncomingMetric_terminal _ _ _ _ _ _
        gG hL, hpoint]
    rfl
  have hjG : ∀ i ≤ 2, curvDerivNormSq i gG y ≤ q ^ (i + 2) * B := by
    intro i hi
    have h := curvDerivNormSq_localPullMetric_scaleMetric (gflow t) Ξ hΞ hq i z
    rw [← hST, hgt, EventData.ObservedHistory.curvDerivNormSq_backwardSurvivorIncomingMetric_terminal
      _ _ _ _ _ _ gG hL, hpoint] at h
    have h' : curvDerivNormSq i gG y =
        q ^ (i + 2) * curvDerivNormSq i (S.metric T) z := by
      rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_mul]
    rw [h']
    exact mul_le_mul_of_nonneg_left (hjS i hi) (pow_nonneg hq.le _)
  have hRG : c * q ≤ rG := by
    have h : rG = q * metricScalarAt (S.metric T) z := by
      rw [hscalarT, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    rw [h, mul_comm c q]
    exact mul_le_mul_of_nonneg_left hRS hq.le
  have hreg : t ∈ (RealTimeInterval.closedOpen (H.time k) s Gk.lt).regular := ⟨hkt, hts⟩
  exact ⟨hRG, abs_scalar_derivatives_le_of_scaled_curvature_jets Gk.flow Gk.equation hreg
    hq hB hc y hjG hRG⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end DerivativeBounds

section DerivativeTransfer

open Set Function Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow

theorem exists_standard_time_le_of_close_scalar_mul_lt :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ τ : ℝ, 0 ≤ τ →
    ∀ (Q : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (T R : ℝ),
      0 ≤ T → T < 1 → |R - metricScalarAt (Q.val.metric T) x| < 1 → T * R < τ →
        T ≤ (τ + 1) / (τ + 1 + c₀) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_standard_scalar_lower_bound
  refine ⟨c₀, hc₀, fun τ hτ Q x T R hT0 hT1 hclose hage => ?_⟩
  set u := c₀ / (1 - T) with hudef
  have hu : T * u * (1 - T) = T * c₀ := by
    rw [mul_assoc, hudef, div_mul_cancel₀ _ (sub_pos.mpr hT1).ne']
  have hQ : u ≤ metricScalarAt (Q.val.metric T) x := hlow Q x T ⟨hT0, hT1⟩
  have hR : u - 1 ≤ R := by linarith [(abs_lt.mp hclose).1]
  have h1 : T * (u - 1) ≤ T * R := mul_le_mul_of_nonneg_left hR hT0
  have h2 : (T * u - T) * (1 - T) ≤ τ * (1 - T) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [h2, hu, sq_nonneg (1 - T)]

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.IncomingSlab

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_windowedModelWitness :
    ∃ Cw : ℝ, 0 < Cw ∧
      ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) {eps kappa : ℝ}
        {y : P.Carrier} {t : ℝ}, WindowedModelWitness eps kappa G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) y t → eps ≤ 1 / 4 →
        Ioo (t - (eps * G.flow.scalar t y)⁻¹) t ⊆ Ioo a s →
      ∀ Ctime Cgrad : ℝ≥0, Cw ≤ Ctime → 2 * Cw ≤ Cgrad →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2 ∧
        ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
          |Evolution.Curvature.scalarDifferential G.flow t y v| ≤
            Cgrad * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
              Real.sqrt ((G.flow.metric t).inner y v v) := by
  obtain ⟨Cw, hCw, hW⟩ := exists_windowedModelWitness_scalar_derivative_bounds.{u}
  refine ⟨Cw, hCw, ?_⟩
  intro P a s G eps kappa y t W heps hwin Ctime Cgrad hCt hCg
  have hreg : Ioo (t - (eps * G.flow.scalar t y)⁻¹) t ⊆
      (RealTimeInterval.closedOpen a s G.lt).regular := hwin
  obtain ⟨hg, hd⟩ := hW G.equation W heps hreg
  have hR : 0 ≤ G.flow.scalar t y := W.scalar_pos.le
  refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCt (sq_nonneg _)), fun v => (hg v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCg hR) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end OrientedThreeStage.IncomingSlab

namespace RetainedCoreHistory

theorem exists_uniform_derivative_gradient_bounds_of_cap_window_trace
    (Θ : ℝ) (hΘ : 0 < Θ) (hΘ1 : Θ < 1) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ (D : ℝ), 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ θcap : ℝ), 0 < qcan → θcap ≤ Θ →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ k) (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x →
      t - H.time j.succ ≤ θcap * (((records j).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
    c * ((records j).static b).neck.scale ≤ Gk.flow.scalar t y ∧
      |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤ C' * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          C' * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
  obtain ⟨ε₀, A₀, hε₀, hA₀, hjet₀⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 0
  obtain ⟨ε₁, A₁, hε₁, hA₁, hjet₁⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 1
  obtain ⟨ε₂, A₂, hε₂, hA₂, hjet₂⟩ :=
    Perelman.StandardSolution.exists_uniform_curvature_derivative_bound_of_standard_metric_close_on_opens
      Θ hΘ.le hΘ1 2
  obtain ⟨eta, heta, hlower⟩ := exists_uniform_standard_metric_scalar_lower_comparison Θ hΘ.le hΘ1
  obtain ⟨c₀, hc₀, hscalar₀⟩ := exists_standard_scalar_lower_bound
  set B : ℝ := A₀ + A₁ + A₂ with hBdef
  have hB : 0 ≤ B := by positivity
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA₀B : A₀ ≤ B :=
    (le_add_of_nonneg_right hA₁0).trans (le_add_of_nonneg_right hA₂0)
  have hA₁B : A₁ ≤ B :=
    (le_add_of_nonneg_left hA₀0).trans (le_add_of_nonneg_right hA₂0)
  have hA₂B : A₂ ≤ B := le_add_of_nonneg_left (add_nonneg hA₀0 hA₁0)
  set c : ℝ := c₀ / 2 with hcdef
  have hc : 0 < c := by positivity
  set ε : ℝ := min (min ε₀ ε₁) (min ε₂ eta) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (lt_min hε₂ heta)
  refine ⟨c, ((Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 6 * Real.sqrt B +
    2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 4 * B) / c ^ 2 +
    (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt B / (c * Real.sqrt c) + 1, hc,
    by positivity, fun C => ?_⟩
  obtain ⟨P, Creset, Cbirth, -, -, hCbirth, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} Θ C hΘ hΘ1
  refine ⟨Cbirth, hCbirth, ?_⟩
  intro D hD
  obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hwindow⟩ := hbridge D ε ε hD hε hε 4
  refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
    k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  obtain ⟨G, L, -, -, hL, -, -, -, -, -, -, -, z, -, hy, Ξ, -, -, hΞmark, hΞ, gflow, S, -, hS2,
      -, -, hS5, -, -, Q, -, hclose⟩ :=
    hwindow H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ θcap hqcan hθ hHI hlow
      k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hage hxD hbirth haq
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  have hjt : H.time j.succ < t := (H.time_strictMono.monotone hl).trans_lt hkt
  set T := q * (t - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTΘ : T ≤ Θ := calc
    T ≤ q * (θcap * q⁻¹) := mul_le_mul_of_nonneg_left hage hq.le
    _ = θcap := by rw [mul_left_comm, mul_inv_cancel₀ hq.ne', mul_one]
    _ ≤ Θ := hθ
  have hTmem : T ∈ Icc 0 Θ := ⟨hT0, hTΘ⟩
  have hclT := (hclose T ⟨hT0, le_rfl⟩).1
  have hsmall : ∀ i ≤ 4, Convergence.metricDerivNorm i (S.metric T)
      ((Q.val.metric T).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)) z ≤ ε :=
    fun i hi => (hclT i hi z).le
  have hjS : ∀ i ≤ 2, curvDerivNormSq i (S.metric T) z ≤ B := by
    intro i hi
    interval_cases i
    · have h := hjet₀ _ (S.metric T) Q T hTmem z
        (fun i hi => (hsmall i (hi.trans (by decide))).trans
        ((min_le_left _ _).trans (min_le_left _ _)))
      exact h.trans hA₀B
    · have h := hjet₁ _ (S.metric T) Q T hTmem z
        (fun i hi => (hsmall i (hi.trans (by decide))).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      exact h.trans hA₁B
    · have h := hjet₂ _ (S.metric T) Q T hTmem z
        (fun i hi => (hsmall i (hi.trans (by decide))).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      exact h.trans hA₂B
  have hRS : c ≤ metricScalarAt (S.metric T) z := by
    have h := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (S.metric T) T hTmem z (fun i hi =>
      (hsmall i (hi.trans (by decide))).trans
        ((min_le_right _ _).trans (min_le_right _ _)))).2
    rw [RicciRestriction.metricScalarAt_restrictOpen] at h
    have hQ := hscalar₀ Q z.val T ⟨hT0, hTΘ.trans_lt hΘ1⟩
    have hdiv : c₀ ≤ c₀ / (1 - T) := by
      rw [le_div_iff₀ (sub_pos.mpr (hTΘ.trans_lt hΘ1))]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (sub_le_self 1 hT0) hc₀.le
    rw [hcdef]
    linarith only [h, hQ, hdiv]
  have htimeT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne', add_comm, sub_add_cancel]
  have hST : S.metric T = localPullMetric (scaleMetric q hq (gflow t)) Ξ hΞ := by
    have h := hS5 T
    rwa [htimeT] at h
  have hgt : gflow t = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L t :=
    hS2 t ⟨hkt.le, le_rfl⟩
  have hpoint : (Ξ z).val.val = y :=
    congrArg Subtype.val hΞmark
  have hscalar_terminal :=
    EventData.ObservedHistory.metricScalarAt_backwardSurvivorIncomingMetric_terminal
      H.toHistory j.succ k hl G L (Gk.flow.metric t) hL (Ξ z)
  have hscalarT : metricScalarAt (S.metric T) z = q⁻¹ * Gk.flow.scalar t y := by
    rw [hST, metricScalarAt_localPullMetric_scaleMetric, hgt,
      hscalar_terminal, hpoint]
    rfl
  have hjG : ∀ i ≤ 2, curvDerivNormSq i (Gk.flow.metric t) y ≤ q ^ (i + 2) * B := by
    intro i hi
    have hjet_terminal :=
      EventData.ObservedHistory.curvDerivNormSq_backwardSurvivorIncomingMetric_terminal
        H.toHistory j.succ k hl G L (Gk.flow.metric t) hL i (Ξ z)
    have h := curvDerivNormSq_localPullMetric_scaleMetric (gflow t) Ξ hΞ hq i z
    rw [← hST, hgt, hjet_terminal, hpoint] at h
    have h' : curvDerivNormSq i (Gk.flow.metric t) y =
        q ^ (i + 2) * curvDerivNormSq i (S.metric T) z := by
      rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_mul]
    rw [h']
    exact mul_le_mul_of_nonneg_left (hjS i hi) (pow_nonneg hq.le _)
  have hRG : c * q ≤ Gk.flow.scalar t y := by
    have h : Gk.flow.scalar t y = q * metricScalarAt (S.metric T) z := by
      rw [hscalarT, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    rw [h, mul_comm c q]
    exact mul_le_mul_of_nonneg_left hRS hq.le
  have hreg : t ∈ (RealTimeInterval.closedOpen (H.time k) s Gk.lt).regular := ⟨hkt, hts⟩
  obtain ⟨hd, hg⟩ := abs_scalar_derivatives_le_of_scaled_curvature_jets Gk.flow Gk.equation hreg
    hq hB hc y hjG hRG
  exact ⟨hRG, hd, hg⟩

theorem exists_cap_window_scalar_derivative_gradient_constants (τQ : ℝ) (hτQ : 0 ≤ τQ) :
    ∃ (Θ₂ : ℝ) (Ctime₀ Cgrad₀ : ℝ≥0), 0 < Θ₂ ∧ Θ₂ < 1 ∧
    (∀ (Q : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (T R : ℝ), 0 ≤ T → T < 1 →
      |R - metricScalarAt (Q.val.metric T) x| < 1 → T * R < τQ → T ≤ Θ₂) ∧
    (∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) {eps kappa : ℝ}
      {y : P.Carrier} {t : ℝ}, WindowedModelWitness eps kappa G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) y t → eps ≤ 1 / 4 →
      Ioo (t - (eps * G.flow.scalar t y)⁻¹) t ⊆ Ioo a s →
    ∀ Ctime Cgrad : ℝ≥0, Ctime₀ ≤ Ctime → Cgrad₀ ≤ Cgrad →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential G.flow t y v| ≤
          Cgrad * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
            Real.sqrt ((G.flow.metric t).inner y v v)) ∧
    ∀ C : ℝ≥0, ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ (D : ℝ), 0 < D →
    ∃ R : ℝ, D + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧
    ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ (j : Fin H.eventCount) (hl : j.succ ≤ k) (y : (H.stage k).Carrier)
      (A : BackwardPointTrace H.toHistory j.succ k hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j).static b).window x →
      t - H.time j.succ ≤ Θ₂ * (((records j).static b).neck.scale)⁻¹ →
      ‖x.val‖ < D + 1 →
      qcan ≤ Cbirth * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
    ∀ Ctime Cgrad : ℝ≥0, Ctime₀ ≤ Ctime → Cgrad₀ ≤ Cgrad →
      |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤ Ctime * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          Cgrad * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
  obtain ⟨Cw, hCw, hW⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_windowedModelWitness.{u}
  obtain ⟨c₀, hc₀, hage⟩ := exists_standard_time_le_of_close_scalar_mul_lt
  set Θ₂ : ℝ := (τQ + 1) / (τQ + 1 + c₀) with hΘ₂
  have hΘ₂0 : 0 < Θ₂ := by positivity
  have hΘ₂1 : Θ₂ < 1 := by rw [hΘ₂, div_lt_one (by positivity)]; linarith
  obtain ⟨c, C', hc, hC', hD2⟩ :=
    exists_uniform_derivative_gradient_bounds_of_cap_window_trace.{u} Θ₂ hΘ₂0 hΘ₂1
  refine ⟨Θ₂, ⟨max Cw C', le_max_of_le_left hCw.le⟩,
    ⟨max (2 * Cw) C', le_max_of_le_left (by positivity)⟩, hΘ₂0, hΘ₂1,
    fun Q x T R hT0 hT1 hclose hTR => hage τQ hτQ Q x T R hT0 hT1 hclose hTR, ?_, ?_⟩
  · intro P a s G eps kappa y t W heps hwin Ctime Cgrad hCt hCg
    have hCt' : max Cw C' ≤ (Ctime : ℝ) := NNReal.coe_le_coe.mpr hCt
    have hCg' : max (2 * Cw) C' ≤ (Cgrad : ℝ) := NNReal.coe_le_coe.mpr hCg
    exact hW G W heps hwin Ctime Cgrad ((le_max_left _ _).trans hCt')
      ((le_max_left _ _).trans hCg')
  · intro C
    obtain ⟨Cbirth, hCbirth, hC⟩ := hD2 C
    refine ⟨Cbirth, hCbirth, fun D hD => ?_⟩
    obtain ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, hbound⟩ := hC D hD
    refine ⟨R, hDR, m₀, hm₀, ζ₀, δ₀, hζ₀, hζhalf, hδ₀, ?_⟩
    intro H p₀ δbound ρbound p records hfam hδb hRp hmp hζp qcan a₀ hqcan hHI hlow
      k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hTage hxD hbirth haq
      Ctime Cgrad hCt hCg
    obtain ⟨hRG, hd, hg⟩ := hbound H p₀ δbound ρbound records hfam hδb hRp hmp hζp qcan a₀ Θ₂
      hqcan le_rfl hHI hlow k s Gk hGk hderiv t hkt hts hcur j hl y A b x hanchor hTage hxD
      hbirth haq
    have hCt' : C' ≤ (Ctime : ℝ) := (le_max_right _ _).trans (NNReal.coe_le_coe.mpr hCt)
    have hCg' : C' ≤ (Cgrad : ℝ) := (le_max_right _ _).trans (NNReal.coe_le_coe.mpr hCg)
    have hR : 0 ≤ Gk.flow.scalar t y :=
      le_trans (mul_nonneg hc.le ((records j).static b).neck.scale_pos.le) hRG
    refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCt' (sq_nonneg _)), fun v => (hg v).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCg' hR) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end DerivativeTransfer

section Continuation

open Set Function
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

namespace OrientedThreeStage.IncomingSlab

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_canonicalWitness_of_orientedWitness {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ C δ₀ : ℝ, 1 ≤ C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) {δ κ : ℝ}
      (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.Carrier) {y : P.Carrier} {t : ℝ}, δ ≤ δ₀ →
      Ioo (t - (δ * G.flow.scalar t y)⁻¹) t ⊆ Ioo a s → OrientedWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) o δ κ y t →
      ∀ C1 C2 : ℝ, C ≤ C1 → C ≤ C2 →
        ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε := by
  obtain ⟨C, δ₀, hC, hδ₀, hδ₁, hpipe⟩ :=
    exists_uniform_windowed_bufferedCanonical_with_cap_neck_charts.{u} hε hε' 1
  refine ⟨C, δ₀, hC, hδ₀, hδ₁, ?_⟩
  intro P a s G δ κ o y t hδ hwin hw C1 C2 h1 h2
  obtain ⟨B, hB⟩ := hpipe κ P.Carrier (RealTimeInterval.closedOpen a s G.lt) G.flow G.equation δ
    o y t hδ hwin hw
  exact ⟨(B.canonicalWitnessMono B.tolerance_lt.le hε').enlargeConstants h1 h2,
    (hB.mono_eps B.tolerance_lt.le hε').enlarge_constants h1 h2⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_scaled_localPull_witness :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (Gk : P.IncomingSlab a s)
      {N : Type} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
      [T2Space N] [SigmaCompactSpace N] {D : RealTimeInterval}
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := N)), IsSolutionOn S D →
      ∀ {Φ : N → P.Carrier} (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ) {q t T : ℝ}
        (hq : 0 < q), a < t → t < s →
      S.metric T = localPullMetric (scaleMetric q hq (Gk.flow.metric t)) Φ hΦ →
      ∀ {δ κ : ℝ} {z : N}, WindowedModelWitness δ κ S D z T → δ ≤ 1 / 4 →
      Ioo (T - (δ * S.scalar T z)⁻¹) T ⊆ D.regular →
      ∀ Ctime Cgrad : ℝ≥0, C ≤ Ctime → C ≤ Cgrad →
        |derivWithin (fun v => Gk.flow.scalar v (Φ z)) (Iic t) t| ≤
            Ctime * Gk.flow.scalar t (Φ z) ^ 2 ∧
        ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ z),
          |Evolution.Curvature.scalarDifferential Gk.flow t (Φ z) v| ≤
            Cgrad * Gk.flow.scalar t (Φ z) * Real.sqrt (Gk.flow.scalar t (Φ z)) *
              Real.sqrt ((Gk.flow.metric t).inner (Φ z) v v) := by
  obtain ⟨Bf, hBf, hmodel⟩ := exists_universal_normalized_ancient_curvature_bounds.{0}
  set K := Real.sqrt (Bf 2)
  set B : ℝ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0 ^ 2 + DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1 ^ 2 +
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2 ^ 2 with hBdef
  have hB : 0 ≤ B := by positivity
  set n : ℝ := (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ)
  refine ⟨(n ^ 6 * Real.sqrt B + 2 * n ^ 4 * B) / 1 ^ 2 +
    n ^ 2 * Real.sqrt B / (1 * Real.sqrt 1) + 1, by positivity, ?_⟩
  intro P a s Gk N _ _ _ _ _ D S hS Φ hΦ q t T hq hat hts hST δ κ z W hδ hreg Ctime Cgrad hCt hCg
  have hbound : ∀ s ∈ Icc (-(4 : ℝ)) 0, ∀ y ∈
      riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint 2,
        W.model.rmNormSq s y ≤ K ^ 2 := by
    intro s hs y hy
    rw [Real.sq_sqrt (hBf 2).le]
    exact hmodel κ W.model W.model_ancient W.model_scalar_base 2 y hy s hs.2
  have hscal : S.scalar T z = q⁻¹ * Gk.flow.scalar t (Φ z) := by
    change metricScalarAt (S.metric T) z = _
    rw [hST, metricScalarAt_localPullMetric_scaleMetric]
    rfl
  have hRS : 0 < S.scalar T z := W.scalar_pos
  set R := Gk.flow.scalar t (Φ z) with hRdef
  have hRq : R = q * S.scalar T z := by
    rw [hscal, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  have hR : 0 < R := by rw [hRq]; positivity
  have hjets : ∀ j ≤ 2, curvDerivNormSq j (Gk.flow.metric t) (Φ z) ≤ R ^ (j + 2) * B := by
    intro j hj
    have hS' := W.terminal_curvature_derivative_bound hS hδ (Real.sqrt_nonneg _) hreg hbound j
    rw [← DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq S j T z] at hS'
    have h := curvDerivNormSq_localPullMetric_scaleMetric (Gk.flow.metric t) Φ hΦ hq j z
    rw [← hST] at h
    have h' : curvDerivNormSq j (Gk.flow.metric t) (Φ z) =
        q ^ (j + 2) * curvDerivNormSq j (S.metric T) z := by
      rw [h, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_mul]
    have hKj : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K j ^ 2 ≤ B := by
      interval_cases j <;> simp only [hBdef] <;> nlinarith [sq_nonneg (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 0),
        sq_nonneg (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 1), sq_nonneg (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedShiConstant K 2)]
    rw [h', hRq, mul_pow, mul_assoc, show j + 2 = 2 + j by ring]
    refine mul_le_mul_of_nonneg_left (hS'.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hKj (by positivity)
  have htreg : t ∈ (RealTimeInterval.closedOpen a s Gk.lt).regular := ⟨hat, hts⟩
  obtain ⟨hd, hg⟩ := abs_scalar_derivatives_le_of_scaled_curvature_jets Gk.flow Gk.equation htreg
    hR hB one_pos (Φ z) hjets (by rw [one_mul])
  refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCt (sq_nonneg _)), fun v => (hg v).trans ?_⟩
  gcongr

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_window_orientedWitness :
    ∃ C : ℝ, 0 < C ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (Gk : P.IncomingSlab a s) {D T' : ℝ} {hT' : 0 ≤ T'}
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)), IsSolutionOn S (RealTimeInterval.closed 0 T' hT') →
      ∀ {Φ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → P.Carrier} (hΦ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
        {q t T : ℝ} (hq : 0 < q), a < t → t < s → T ≤ T' →
      S.metric T = localPullMetric (scaleMetric q hq (Gk.flow.metric t)) Φ hΦ →
      ∀ {δ κ : ℝ} {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D}, (∀ o, OrientedWitness S (RealTimeInterval.closed 0 T' hT') o δ κ z T) → δ ≤ 1 / 4 →
      ∀ Ctime Cgrad : ℝ≥0, C ≤ Ctime → C ≤ Cgrad →
        |derivWithin (fun v => Gk.flow.scalar v (Φ z)) (Iic t) t| ≤
            Ctime * Gk.flow.scalar t (Φ z) ^ 2 ∧
        ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ z),
          |Evolution.Curvature.scalarDifferential Gk.flow t (Φ z) v| ≤
            Cgrad * Gk.flow.scalar t (Φ z) * Real.sqrt (Gk.flow.scalar t (Φ z)) *
              Real.sqrt ((Gk.flow.metric t).inner (Φ z) v v) := by
  obtain ⟨C, hC, hA⟩ := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_scaled_localPull_witness.{u}
  refine ⟨C, hC, ?_⟩
  intro P a s Gk D T' hT' S hS Φ hΦ q t T hq hat hts hTT' hST δ κ z hw hδ Ctime Cgrad hCt hCg
  obtain ⟨W, -⟩ := hw (P.orientation.pullback hΦ)
  have hreg : Ioo (T - (δ * S.scalar T z)⁻¹) T ⊆ (RealTimeInterval.closed 0 T' hT').regular := by
    intro σ hσ
    have hlo := (W.window_mem ⟨le_rfl, (sub_le_self_iff _).mpr (inv_nonneg.mpr
      (mul_pos W.eps_pos W.scalar_pos).le)⟩).1
    exact ⟨lt_of_le_of_lt hlo hσ.1, hσ.2.trans_le hTT'⟩
  exact hA Gk S hS hΦ hq hat hts hST W hδ hreg Ctime Cgrad hCt hCg

end OrientedThreeStage.IncomingSlab

theorem le_mul_of_half_standard_scalar_lower {τQ c₀ T RS RQ : ℝ} (hτQ : 0 ≤ τQ) (hc₀ : 0 < c₀)
    (hT1 : T < 1) (hQ : c₀ / (1 - T) ≤ RQ) (hS : 1 / 2 * RQ ≤ RS)
    (hT : 2 * τQ / (c₀ + 2 * τQ) ≤ T) : τQ ≤ T * RS := by
  have hden : 0 < c₀ + 2 * τQ := by linarith
  have h1T : 0 < 1 - T := by linarith
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hTc : 2 * τQ ≤ T * (c₀ + 2 * τQ) := by rwa [div_le_iff₀ hden] at hT
  have hQ' : c₀ ≤ RQ * (1 - T) := by rwa [div_le_iff₀ h1T] at hQ
  nlinarith [mul_le_mul_of_nonneg_left hS hT0, mul_le_mul_of_nonneg_left hQ' hT0]

namespace RetainedCoreHistory

theorem IsCanonicalCutoffRecordFamily.birth_scale_bounds
    {H : RetainedCoreHistory.{u}} {p₀ p : CutoffParameters} {δ₀ ρ₀ : ℝ}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (hrec : H.IsCanonicalCutoffRecordFamily p₀ δ₀ ρ₀ records)
    (hΛδ : p₀.recenterConstant * δ₀ ≤ 1 / 2) (i : Fin H.eventCount)
    (b : (H.toHistory.event i).RetainedBoundaryIndex) {qcan Cbirth a₀ ρmax : ℝ}
    (hqcan : 0 < qcan) (hCbirth : 0 < Cbirth) (ha₀ : 0 < a₀) (hρ : ρ₀ ≤ ρmax)
    (hρ₁ : ρmax ^ 2 ≤ Cbirth / (4 * qcan)) (hρ₂ : ρmax ^ 2 ≤ a₀ / 2) :
    2 * qcan ≤ Cbirth * ((records i).static b).neck.scale ∧
      1 ≤ a₀ * ((records i).static b).neck.scale := by
  have hq := hrec.inv_two_mul_sq_lt_static_scale hΛδ i b
  have hρpos : 0 < ρ₀ := (p.neckRadius_pos _ (H.toHistory.time_nonneg i.succ)).trans_le
    (hrec.2.2.2.2.2.2.2 i)
  have hsq : ρ₀ ^ 2 ≤ ρmax ^ 2 := pow_le_pow_left₀ hρpos.le hρ 2
  set q := ((records i).static b).neck.scale
  have h2 : 0 < 2 * ρ₀ ^ 2 := by positivity
  have hq' : 1 < q * (2 * ρ₀ ^ 2) := by rwa [inv_lt_iff_one_lt_mul₀ h2] at hq
  have hqpos : 0 < q := ((records i).static b).neck.scale_pos
  constructor
  · have h4 : ρ₀ ^ 2 * (4 * qcan) ≤ Cbirth := by
      have := hsq.trans hρ₁
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  · have h4 : 2 * ρ₀ ^ 2 ≤ a₀ := by linarith [hsq.trans hρ₂]
    nlinarith

end RetainedCoreHistory

namespace RetainedCoreHistory

section WindowFlow

variable (H : RetainedCoreHistory.{u})
  {k : Fin (H.eventCount + 1)} {s : ℝ} (Gk : (H.stage k).IncomingSlab (H.time k) s)
  {j : Fin H.eventCount} (hl : j.succ ≤ k) {t' : ℝ}
  {G : (H.stage k).IncomingSlab (H.time k) t'} {L : G.TerminalLimitMetric}
  {D : ℝ} {Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → H.toHistory.backwardSurvivorIncomingDomain j.succ k hl G}
  (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ)
  {gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.toHistory.backwardSurvivorIncomingDomain j.succ k hl G)}
  {q : ℝ} (hq : 0 < q) {hT : 0 ≤ q * (t' - H.time j.succ)}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)}

include hΞ in
theorem capWindow_flow_metric_eq
    (hG : ∀ v, G.flow.metric v = Gk.flow.metric v)
    (hL : L.metric = (Gk.flow.metric t').restrictOpen G.terminalRegularOpen)
    (hgflow : ∀ τ ∈ Icc (H.time k) t',
      gflow τ = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L τ)
    (hS : ∀ τ, S.metric τ =
      localPullMetric (scaleMetric q hq (gflow (H.time j.succ + τ / q))) Ξ hΞ) :
    ∀ τ ∈ Icc 0 (q * (t' - H.time j.succ)), H.time k ≤ H.time j.succ + τ / q →
      S.metric τ = localPullMetric (scaleMetric q hq
        (Gk.flow.metric (H.time j.succ + τ / q))) (fun w => (Ξ w).val.val)
        (H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G
          hΞ) := by
  intro τ hτ hkτ
  refine H.toHistory.window_metric_eq_localPullMetric_scaleMetric j.succ k hl G L
    Gk.flow.metric hG hL hΞ gflow hgflow S hq hS ⟨hkτ, ?_⟩
  have h1 : τ / q ≤ t' - H.time j.succ := by
    rw [div_le_iff₀ hq]
    linarith [hτ.2]
  linarith

include hΞ in
theorem orientedWitness_of_capWindow_flow {t : ℝ} (hkt : H.time k < t) (htt' : t ≤ t')
    (hts : t < s) (hG : ∀ v, G.flow.metric v = Gk.flow.metric v)
    (hL : L.metric = (Gk.flow.metric t').restrictOpen G.terminalRegularOpen)
    (hgflow : ∀ τ ∈ Icc (H.time k) t',
      gflow τ = H.toHistory.backwardSurvivorIncomingMetric j.succ k hl G L τ)
    (hS : ∀ τ, S.metric τ =
      localPullMetric (scaleMetric q hq (gflow (H.time j.succ + τ / q))) Ξ hΞ)
    (hΞs : Manifold.IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) {y : (H.stage k).Carrier}
    {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D} (hyz : (Ξ z).val.val = y) {δ κ : ℝ}
    (hw : ∀ o, OrientedWitness S (RealTimeInterval.closed 0 (q * (t' - H.time j.succ)) hT) o δ κ z (q * (t - H.time j.succ)))
    (hage : (δ * Gk.flow.scalar t y)⁻¹ ≤ t - H.time k) :
    OrientedWitness Gk.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ Gk.lt) (H.stage k).orientation δ κ y t := by
  have : Nonempty (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) := ⟨z⟩
  have hinj := H.toHistory.injective_backwardSurvivorIncomingDomain_val_val j.succ k hl G
    hΞs.isEmbedding.injective
  have hba : H.time j.succ ≤ H.time k := H.time_strictMono.monotone hl
  have hTT : q * (t - H.time j.succ) ≤ q * (t' - H.time j.succ) :=
    mul_le_mul_of_nonneg_left (by linarith) hq.le
  have h := Gk.orientedWitness_of_scaled_localPull_window S
    (H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G hΞ)
    hinj hq hba hkt hts hTT (H.capWindow_flow_metric_eq Gk hl hΞ hq hG hL hgflow hS) (hw _)
    (by rwa [hyz])
  rwa [hyz] at h

end WindowFlow

end RetainedCoreHistory

namespace RetainedCoreHistory

theorem eventSlabsDerivative_two_mul {H : RetainedCoreHistory.{u}}
    {k : Fin (H.eventCount + 1)} {Ctime : ℝ≥0} {qcan : ℝ} (hq : 0 < qcan)
    (h : H.EventSlabsDerivative Ctime qcan k) :
    H.EventSlabsDerivative (2 * Ctime) (2 * qcan) k := by
  intro i hi y τ hτ hR
  have h1 := h i hi y τ hτ (by linarith)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  push_cast
  linarith [Ctime.coe_nonneg]

theorem exists_capWindowPoint_bounds_of_room (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    ∃ (C₀ τ₀ : ℝ) (Ctime₀ : ℝ≥0), 1 ≤ C₀ ∧ 0 < τ₀ ∧
    ∀ (C1 C2 τmin : ℝ) (Ctime Cgrad : ℝ≥0), C₀ ≤ C1 → C₀ ≤ C2 → τ₀ ≤ τmin →
      Ctime₀ ≤ Ctime → Ctime₀ ≤ Cgrad →
    ∀ (Dcap θcap : ℝ), 0 < Dcap → θcap < 1 →
    ∃ (Rcap μ : ℝ) (mcap : ℕ), Dcap + 1 < Rcap ∧ 0 < μ ∧
    ∀ qcan : ℝ, 0 < qcan →
    ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Rcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ H : RetainedCoreHistory.{u}, Nonempty (InitialIdentification P₀ g₀ H.toHistory) →
      p₀.recenterConstant * δbound ≤ 1 / 2 →
    ∀ (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative Ctime qcan k →
    ∀ t : ℝ, H.time k < t → t + 2 * ρmax ^ 2 * μ < s →
      Gk.DerivativeBoundBefore (2 * Ctime) (2 * qcan) (t + 2 * ρmax ^ 2 * μ) →
    ∀ y : (H.stage k).Carrier, H.CapWindowPoint records k y t Dcap θcap →
      qcan < Gk.flow.scalar t y →
      (τmin ≤ Gk.flow.scalar t y * (t - H.time k) →
        ∃ W : CanonicalWitness Gk.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ Gk.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε) ∧
      |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤ Ctime * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          Cgrad * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
  obtain ⟨a₀, ha₀, hHI⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  obtain ⟨Cε, δ0, hCε, hδ0, hδ01, hpipe⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_canonicalWitness_of_orientedWitness.{u} hε hε'
  set δ := min δ0 (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ1 : δ < 1 := hδ4.trans_lt (by norm_num)
  obtain ⟨τQ, hτQ, hL6⟩ := exists_uniform_orientedWitness_of_standard_close hδ hδ1
  obtain ⟨CA, hCA, hA⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.exists_scalar_derivative_bounds_of_window_orientedWitness.{u}
  obtain ⟨c₀, hc₀, hQlow⟩ := exists_standard_scalar_lower_bound
  set Θ₃ := 2 * τQ / (c₀ + 2 * τQ) with hΘ₃def
  have hΘ₃ : 0 < Θ₃ := by positivity
  have hΘ₃1 : Θ₃ < 1 := by
    rw [hΘ₃def, div_lt_one (by positivity)]
    linarith only [hc₀]
  obtain ⟨cB, CB, -, hCB, hyoung⟩ :=
    exists_uniform_derivative_gradient_bounds_of_cap_window_trace.{u} Θ₃ hΘ₃ hΘ₃1
  refine ⟨Cε, max τQ δ⁻¹ + 1, ⟨max CA CB, le_max_of_le_left hCA.le⟩, hCε, by positivity, ?_⟩
  intro C1 C2 τmin Ctime Cgrad hC1 hC2 hτmin hCt hCg Dcap θcap hDcap hθcap
  have hCt' : max CA CB ≤ (Ctime : ℝ) := hCt
  have hCg' : max CA CB ≤ (Cgrad : ℝ) := hCg
  set Θ := max θcap (1 / 2) with hΘdef
  have hΘ1 : Θ < 1 := max_lt hθcap (by norm_num)
  have hΘ0 : 1 / 2 ≤ Θ := le_max_right _ _
  set μ := (1 - Θ) / 2 with hμdef
  have hμ : 0 < μ := by rw [hμdef]; linarith only [hΘ1]
  have hΘ'1 : Θ + μ < 1 := by rw [hμdef]; linarith only [hΘ1]
  have hΘ'0 : 0 < Θ + μ := by linarith only [hΘ0, hμ]
  obtain ⟨eta, heta, hlower⟩ :=
    exists_uniform_standard_metric_scalar_lower_comparison (Θ + μ) hΘ'0.le hΘ'1
  obtain ⟨DW, NW, eW, hDW, heW, hwit⟩ := hL6 (Θ + μ) (Dcap + 1) μ hΘ'1 hμ
  obtain ⟨Pb, Creset, Cb1, -, -, hCb1, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} (Θ + μ) (2 * Ctime) hΘ'0 hΘ'1
  obtain ⟨R1, hR1, m1, -, ζ1, δ1, hζ1, -, hδ1', hbr⟩ :=
    hbridge DW eW eta (by linarith only [hDcap, hDW]) heW heta NW
  obtain ⟨Cb2, hCb2, hy2⟩ := hyoung (2 * Ctime)
  obtain ⟨R2, hR2, m2, -, ζ2, δ2, hζ2, -, hδ2, hyc⟩ := hy2 Dcap hDcap
  refine ⟨max R1 R2, μ, max m1 m2, hR2.trans_le (le_max_right _ _), hμ, ?_⟩
  intro qcan hqcan
  set Cb := min Cb1 Cb2 with hCbdef
  have hCb : 0 < Cb := lt_min hCb1 hCb2
  set ρmax := min (Real.sqrt (Cb / (4 * qcan))) (Real.sqrt (a₀ / 2)) with hρdef
  have hρmax : 0 < ρmax := lt_min (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))
  have hρ₁ : ρmax ^ 2 ≤ Cb / (4 * qcan) := by
    have h := pow_le_pow_left₀ hρmax.le (min_le_left _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hρ₂ : ρmax ^ 2 ≤ a₀ / 2 := by
    have h := pow_le_pow_left₀ hρmax.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  refine ⟨min δ1 δ2, ρmax, min ζ1 ζ2, lt_min hδ1' hδ2, hρmax, lt_min hζ1 hζ2, ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδb hρb H hId hΛδ p records hrec k s Gk hGk hderiv t hkt
    hroom hcur y hcap hR
  obtain ⟨j, hl, A, b, x, hanchor, hxD, hage⟩ := hcap
  obtain ⟨hHI1, hHI2⟩ := hHI H.toHistory hId.some
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  obtain ⟨hbirth, haq⟩ := hrec.birth_scale_bounds hΛδ j b hqcan hCb ha₀ hρb hρ₁ hρ₂
  have hρbpos : 0 < ρbound := (p.neckRadius_pos _ (H.toHistory.time_nonneg j.succ)).trans_le
    (hrec.2.2.2.2.2.2.2 j)
  have hinvq : q⁻¹ < 2 * ρmax ^ 2 := by
    have h := hrec.inv_two_mul_sq_lt_static_scale hΛδ j b
    have h2 : q⁻¹ < 2 * ρbound ^ 2 := by
      rw [inv_lt_comm₀ hq (by positivity)]
      exact h
    have h3 : ρbound ^ 2 ≤ ρmax ^ 2 := pow_le_pow_left₀ hρbpos.le hρb 2
    exact h2.trans_le (mul_le_mul_of_nonneg_left h3 (by norm_num))
  set t' := t + μ / q with ht'def
  have hμq : μ / q < 2 * ρmax ^ 2 * μ := by
    rw [div_eq_mul_inv, mul_comm μ]
    exact mul_lt_mul_of_pos_right hinvq hμ
  have ht't : t ≤ t' := le_add_of_nonneg_right (div_nonneg hμ.le hq.le)
  have ht'room : t' < t + 2 * ρmax ^ 2 * μ := by
    rw [ht'def]
    linarith only [hμq]
  have ht's : t' < s := ht'room.trans hroom
  have hts : t < s := ht't.trans_lt ht's
  have hkt' : H.time k < t' := hkt.trans_le ht't
  have hba : H.time j.succ ≤ H.time k := H.time_strictMono.monotone hl
  have hderiv2 := eventSlabsDerivative_two_mul hqcan hderiv
  have hcur' : Gk.DerivativeBoundBefore (2 * Ctime) (2 * qcan) t' :=
    fun y' τ hτ hR' => hcur y' τ ⟨hτ.1, hτ.2.trans ht'room⟩ hR'
  have hcurt : Gk.DerivativeBoundBefore (2 * Ctime) (2 * qcan) t :=
    fun y' τ hτ hR' => hcur' y' τ ⟨hτ.1, hτ.2.trans_le ht't⟩ hR'
  have hθΘ : θcap ≤ Θ := le_max_left _ _
  have hage' : t' - H.time j.succ ≤ (Θ + μ) * q⁻¹ := by
    have h1 : θcap * q⁻¹ ≤ Θ * q⁻¹ := mul_le_mul_of_nonneg_right hθΘ (inv_nonneg.mpr hq.le)
    rw [ht'def, add_mul, div_eq_mul_inv]
    linarith only [hage, h1]
  have hxD' : ‖x.val‖ < DW + 1 := by linarith only [hxD, hDW]
  have hbirth1 : 2 * qcan ≤ Cb1 * q :=
    hbirth.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le)
  have hbirth2 : 2 * qcan ≤ Cb2 * q :=
    hbirth.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le)
  obtain ⟨G, L, hG, -, hL, -, -, -, -, -, -, -, z, hzx, hy, Ξ, hΞs, -, hΞmark, hΞ, gflow, S,
      -, hS2, hS3, -, hS5, -, -, Q, -, hclose⟩ :=
    hbr H p₀ δbound ρbound records hrec (hδb.trans (min_le_left _ _))
      ((le_max_left _ _).trans hrad) ((le_max_left _ _).trans hord) (hacc.trans (min_le_left _ _))
      (2 * qcan) a₀ (Θ + μ) (by positivity) le_rfl hHI1 hHI2 k s Gk hGk hderiv2 t' hkt' ht's hcur'
      j hl y A b x hanchor hage' hxD' hbirth1 haq
  have hyz : (Ξ z).val.val = y := congrArg Subtype.val hΞmark
  set T := q * (t - H.time j.succ) with hTdef
  have hjt : H.time j.succ < t := hba.trans_lt hkt
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr hjt.le)
  have hTθ : T ≤ θcap := by
    have h1 := mul_le_mul_of_nonneg_left hage hq.le
    rwa [mul_comm θcap, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
  have hTT' : T + μ = q * (t' - H.time j.succ) := by
    rw [hTdef, ht'def, add_sub_right_comm, mul_add, mul_div_cancel₀ _ hq.ne']
  have hTmem : T ∈ Icc 0 (q * (t' - H.time j.succ)) :=
    ⟨hT0, hTT' ▸ le_add_of_nonneg_right hμ.le⟩
  have htT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST := H.capWindow_flow_metric_eq Gk hl hΞ hq hG hL hS2 hS5 T hTmem
    (by rw [htT]; exact hkt.le)
  rw [htT] at hST
  have hRS : S.scalar T z = q⁻¹ * Gk.flow.scalar t y := by
    change metricScalarAt (S.metric T) z = _
    rw [hST, metricScalarAt_localPullMetric_scaleMetric, hyz]
    rfl
  have hRpos : 0 < Gk.flow.scalar t y := hqcan.trans hR
  have hTRS : T * S.scalar T z = Gk.flow.scalar t y * (t - H.time j.succ) := by
    rw [hRS, hTdef, mul_mul_mul_comm, mul_inv_cancel₀ hq.ne', one_mul, mul_comm]
  have hwit' : τQ ≤ T * S.scalar T z →
      ∀ o, OrientedWitness S (RealTimeInterval.closed 0 (q * (t' - H.time j.succ)) (by linarith only [hT0, hTT'.le, hμ])) o
        δ standardModelKappa z T := by
    intro hτ o
    exact hwit Q T (q * (t' - H.time j.succ)) _ hT0 hTT'.le
      (by linarith only [hTT', hTθ, hθΘ, hΘ'1]) S hS3
      (fun τ hτ' => (hclose τ hτ').1) o z (by rw [hzx]; linarith only [hxD, hDW]) hτ
  have hΦ := H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G hΞ
  have hderivClause : |derivWithin (fun v => Gk.flow.scalar v y) (Iic t) t| ≤
        Ctime * Gk.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential Gk.flow t y v| ≤
          Cgrad * Gk.flow.scalar t y * Real.sqrt (Gk.flow.scalar t y) *
            Real.sqrt ((Gk.flow.metric t).inner y v v) := by
    by_cases hyng : t - H.time j.succ ≤ Θ₃ * q⁻¹
    · obtain ⟨-, hd, hg⟩ := hyc H p₀ δbound ρbound records hrec (hδb.trans (min_le_right _ _))
        ((le_max_right _ _).trans hrad) ((le_max_right _ _).trans hord)
        (hacc.trans (min_le_right _ _)) (2 * qcan) a₀ Θ₃ (by positivity) le_rfl hHI1 hHI2 k s Gk
        hGk hderiv2 t hkt hts hcurt j hl y A b x hanchor hyng hxD hbirth2 haq
      have hCBt : CB ≤ (Ctime : ℝ) := (le_max_right _ _).trans hCt'
      have hCBg : CB ≤ (Cgrad : ℝ) := (le_max_right _ _).trans hCg'
      refine ⟨hd.trans (mul_le_mul_of_nonneg_right hCBt (sq_nonneg _)), fun v => (hg v).trans ?_⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCBg hRpos.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · have hTΘ₃ : Θ₃ ≤ T := by
        have h1 := mul_le_mul_of_nonneg_left (not_le.mp hyng).le hq.le
        rwa [mul_comm Θ₃, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
      have hT1 : T < 1 := by linarith only [hTθ, hθcap]
      have hlow := (hlower Q (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow DW) (S.metric T) T
        ⟨hT0, by linarith only [hTθ, hθΘ, hμ]⟩ z (fun i hi => ((hclose T hTmem).2 i hi z).le)).2
      rw [RicciRestriction.metricScalarAt_restrictOpen] at hlow
      have hτ := le_mul_of_half_standard_scalar_lower hτQ.le hc₀ hT1
        (hQlow Q z.val T ⟨hT0, hT1⟩) hlow hTΘ₃
      have h := hA Gk S hS3 hΦ hq hkt hts (by linarith only [hTT', hμ]) hST (hwit' hτ) hδ4
        Ctime Cgrad ((le_max_left _ _).trans hCt') ((le_max_left _ _).trans hCg')
      exact hyz ▸ h
  refine ⟨fun hageC => ?_, hderivClause⟩
  have hτmin' : max τQ δ⁻¹ + 1 ≤ τmin := hτmin
  have hmono : Gk.flow.scalar t y * (t - H.time k) ≤
      Gk.flow.scalar t y * (t - H.time j.succ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hba t) hRpos.le
  have hτ : τQ ≤ T * S.scalar T z := by
    rw [hTRS]
    linarith only [hmono, hageC, hτmin', le_max_left τQ δ⁻¹]
  have hage2 : (δ * Gk.flow.scalar t y)⁻¹ ≤ t - H.time k := by
    have h1 : δ⁻¹ ≤ Gk.flow.scalar t y * (t - H.time k) := by
      linarith only [hageC, hτmin', le_max_right τQ δ⁻¹]
    rw [inv_le_iff_one_le_mul₀ (mul_pos hδ hRpos)]
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    rw [mul_inv_cancel₀ hδ.ne'] at h2
    have h3 : (t - H.time k) * (δ * Gk.flow.scalar t y) =
        δ * (Gk.flow.scalar t y * (t - H.time k)) := by ring
    rw [h3]
    exact h2
  have hOW := H.orientedWitness_of_capWindow_flow Gk hl hΞ hq hkt ht't hts hG hL hS2 hS5 hΞs hyz
    (hwit' hτ) hage2
  refine hpipe Gk (H.stage k).orientation (min_le_left _ _) ?_ hOW C1 C2 hC1 hC2
  intro σ hσ
  exact ⟨by linarith only [hage2, hσ.1], hσ.2.trans hts⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end Continuation

section SliceComparison

open Set Function
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

theorem exists_capWindow_embedding_standard_close (C : ℝ≥0) :
    ∃ Cbirth : ℝ, 0 < Cbirth ∧
    ∀ (Dw D₂ ε : ℝ), 0 < Dw → Dw < D₂ → 0 < ε →
    ∃ R : ℝ, D₂ + 1 < R ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∃ ζ₀ δ₀ : ℝ, 0 < ζ₀ ∧ 0 < δ₀ ∧
    ∀ (H : RetainedCoreHistory.{u}) (p₀ : CutoffParameters)
      (δbound ρbound : ℝ) {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
      δbound ≤ δ₀ → R ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder → p₀.modelAccuracy ≤ ζ₀ →
    ∀ (qcan a₀ : ℝ), 0 < qcan →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ i b, qcan ≤ Cbirth * ((records i).static b).neck.scale ∧
        1 ≤ a₀ * ((records i).static b).neck.scale) →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative C qcan k →
    ∀ t : ℝ, H.time k < t → t < s → Gk.DerivativeBoundBefore C qcan t →
    ∀ w : (H.stage k).Carrier, H.CapWindowPoint records k w t Dw (1 / 2) →
    ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → (H.stage k).Carrier)
      (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
      Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dw + 1 ∧
      ∃ (i : Fin H.eventCount) (b : (H.toHistory.event i).RetainedBoundaryIndex)
        (Q : StandardSolution) (τw : ℝ), τw ∈ Icc (0 : ℝ) (1 / 2) ∧
        ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm m
            (localPullMetric (scaleMetric ((records i).static b).neck.scale
              ((records i).static b).neck.scale_pos (Gk.flow.metric t)) Ξ hΞ)
            ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
            (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < ε := by
  obtain ⟨Pb, Creset, Cbirth, -, -, hCbirth, hbridge⟩ :=
    exists_standard_comparison_of_cap_window_trace.{u} (1 / 2) C (by norm_num) (by norm_num)
  refine ⟨Cbirth, hCbirth, ?_⟩
  intro Dw D₂ ε hDw hD₂ hε
  obtain ⟨R, hR, m₀, hm₀, ζ₀, δ₀, hζ₀, -, hδ₀, hwin⟩ :=
    hbridge D₂ ε ε (hDw.trans hD₂) hε hε 2
  refine ⟨R, hR, m₀, hm₀, ζ₀, δ₀, hζ₀, hδ₀, ?_⟩
  intro H p₀ δbound ρbound p records hrec hδb hRp hmp hζp qcan a₀ hqcan hHI hlow hbirth
    k s Gk hGk hderiv t hkt hts hcur w hcap
  obtain ⟨j, hl, A, b, x, hanchor, hxD, hage⟩ := hcap
  obtain ⟨hb1, hb2⟩ := hbirth j b
  have hxD' : ‖x.val‖ < D₂ + 1 := hxD.trans
    (by simpa only [add_comm] using add_lt_add_right hD₂ (1 : ℝ))
  obtain ⟨G, L, hG, -, hL, -, -, -, -, -, -, -, z, hzx, hy, Ξ, hΞs, -, hΞmark, hΞ, gflow, S,
      -, hS2, -, -, hS5, -, -, Q, -, hclose⟩ :=
    hwin H p₀ δbound ρbound records hrec hδb hRp hmp hζp qcan a₀ (1 / 2) hqcan le_rfl hHI hlow
      k s Gk hGk hderiv t hkt hts hcur j hl w A b x hanchor hage hxD' hb1 hb2
  clear hbridge hwin
  set q := ((records j).static b).neck.scale with hqdef
  have hq : 0 < q := ((records j).static b).neck.scale_pos
  have hba : H.time j.succ ≤ H.time k := H.time_strictMono.monotone hl
  set T := q * (t - H.time j.succ) with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hq.le (sub_nonneg.mpr (hba.trans hkt.le))
  have hTθ : T ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hage hq.le
    rwa [mul_comm (1 / 2 : ℝ), ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h1
  have hTmem : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
  have htT : H.time j.succ + T / q = t := by
    rw [hTdef, mul_div_cancel_left₀ _ hq.ne']
    ring
  have hST := H.capWindow_flow_metric_eq Gk hl hΞ hq hG hL hS2 hS5 T hTmem
    (by rw [htT]; linarith only [hkt, hts])
  rw [htT] at hST
  refine ⟨fun v => (Ξ v).val.val,
    H.toHistory.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val j.succ k hl G hΞ, z,
    H.toHistory.injective_backwardSurvivorIncomingDomain_val_val j.succ k hl G
      hΞs.isEmbedding.injective, congrArg Subtype.val hΞmark, by rw [hzx]; exact hxD,
    j, b, Q, T, ⟨hT0, hTθ⟩, ?_⟩
  intro u m hm
  have h := (hclose T hTmem).2 m hm u
  exact hST ▸ h

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end SliceComparison
end
end CapWindowSliceComparisonSource
