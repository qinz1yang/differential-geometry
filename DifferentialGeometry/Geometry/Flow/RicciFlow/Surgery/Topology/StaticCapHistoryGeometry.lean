module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCapReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumSmooth
public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FreeFactor
public import DifferentialGeometry.Topology.FundamentalGroup.SigmaFundamentalGroup
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryCapPreservation

@[expose] public section

section CutCapFreeFactorSource

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.SphericalCutCapTransition
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.Surgery

theorem CutCapSumData.capComponent_freeFactor
    {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}
    (R : CutCapSumData E) (K : ConnectedComponents E.capped.Carrier)
    (x : (E.capped.component K).Carrier) :
    ∃ p : M.Carrier,
      DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup (E.capped.component K).Carrier x)
        (FundamentalGroup M.Carrier p) := by
  let L := fun w => (R.factors w).map E.capped.component ++
    List.replicate (R.sphereProducts w) (sphereTwoTimesCircleLift.ulift.{0, u})
  let V := fun w => (finiteConnectedSum (L w)).Carrier
  let w := R.assign K
  have hmem : E.capped.component K ∈ L w :=
    List.mem_append_left _ (List.mem_map.mpr
      ⟨K, (R.mem_factors w K).mpr rfl, rfl⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  let y : V w := chosenPoint (finiteConnectedSum (L w))
  have hf : DifferentialGeometry.GroupTheory.IsFreeFactor
      (FundamentalGroup (E.capped.component K).Carrier x)
      (FundamentalGroup (V w) y) := by
    have h := finiteConnectedSum_factor (L w) i
    rw [hi] at h
    exact h x y
  let a := DifferentialGeometry.Topology.fundamentalGroupSigmaEquiv V w y
  let D : (Σ v, V v) ≃ₜ M.Carrier := R.reconstruct.toHomeomorph.symm
  let b := fundamentalGroupMulEquivOfHomotopyEquiv D.toHomotopyEquiv
    (⟨w, y⟩ : Σ v, V v) (D ⟨w, y⟩) rfl
  exact ⟨D ⟨w, y⟩, hf.congr (MulEquiv.refl _) (a.trans b)⟩

theorem capComponent_freeFactor
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)
    (K : ConnectedComponents E.capped.Carrier) (x : (E.capped.component K).Carrier) :
    ∃ p : M.Carrier,
      DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup (E.capped.component K).Carrier x)
        (FundamentalGroup M.Carrier p) := by
  obtain ⟨R⟩ := cutCapSumData E
  exact R.capComponent_freeFactor K x

def componentFundamentalGroupEquiv (M : ClosedOrientedManifold.{u} 3)
    (K : ConnectedComponents M.Carrier) (x : (M.component K).Carrier) :
    FundamentalGroup (M.component K).Carrier x ≃* FundamentalGroup M.Carrier x.val :=
  (DifferentialGeometry.Topology.fundamentalGroupSigmaEquiv (fun K => (M.component K).Carrier) K x).trans
    (fundamentalGroupMulEquivOfHomotopyEquiv M.componentUnionHomeomorph.toHomotopyEquiv
      (⟨K, x⟩ : Σ K, (M.component K).Carrier) x.val rfl)

theorem finiteCutCapTrace_freeFactor (T : FiniteCutCapTrace.{u})
    (j : Fin (T.eventCount + 1)) (q : (T.stage j).Carrier) :
    ∃ p : (T.stage 0).Carrier,
      DifferentialGeometry.GroupTheory.IsFreeFactor (FundamentalGroup (T.stage j).Carrier q)
        (FundamentalGroup (T.stage 0).Carrier p) := by
  induction j using Fin.induction with
  | zero => exact ⟨q, DifferentialGeometry.GroupTheory.IsFreeFactor.refl _⟩
  | succ i ih =>
      obtain ⟨p, hp⟩ := retained_freeFactor (T.transition i) q
      obtain ⟨p₀, h₀⟩ := ih p
      exact ⟨p₀, hp.trans h₀⟩

end DifferentialGeometry.RicciFlow.Surgery
end

end CutCapFreeFactorSource

section PresentedStaticCapHistorySource

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
  (S : E.PresentedStaticCap fixed D m ε b)

def window : C(standardCapWindow D, Q.Carrier) := S.inclusion.comp S.witness.window

theorem window_smooth : IsSmoothEmbedding ThreeModel ThreeModel ∞ S.window :=
  S.inclusion_smooth.comp S.witness.window_smooth (by simp)

theorem window_inner (x : standardCapWindow D) (v w : TangentSpace ThreeModel x) :
    S.witness.windowMetric.inner x v w = S.neck.scale *
      E.outputMetric.inner (S.window x)
        (mfderiv ThreeModel ThreeModel S.window x v)
        (mfderiv ThreeModel ThreeModel S.window x w) := by
  rw [S.witness.window_inner, S.inclusion_metric]
  change _ = S.neck.scale * E.outputMetric.inner _
    (mfderiv ThreeModel ThreeModel (S.inclusion ∘ S.witness.window) x v)
    (mfderiv ThreeModel ThreeModel (S.inclusion ∘ S.witness.window) x w)
  rw [mfderiv_comp x (S.inclusion_smooth.contMDiff.mdifferentiableAt (by simp))
    (S.witness.window_smooth.contMDiff.mdifferentiableAt (by simp))]
  rfl

def toRetained (hOld : E.old = E.transition.trace.retainedCore) :
    (E.toRetainedCoreEvent hOld).toMetricCutCapEvent.PresentedStaticCap fixed D m ε b where
  delta := S.delta
  order := S.order
  neck := S.neck
  witness := S.witness
  inclusion := S.inclusion
  inclusion_smooth := S.inclusion_smooth
  inclusion_metric := S.inclusion_metric
  cap_eq := S.cap_eq
  attaching_eq := S.attaching_eq
  retainedPoint := S.retainedPoint
  retained_point_eq := S.retained_point_eq
  retained_eq := S.retained_eq

@[simp] theorem toRetained_window (hOld : E.old = E.transition.trace.retainedCore) :
    (S.toRetained hOld).window = S.window := rfl

end MetricCutCapEvent.PresentedStaticCap

theorem MetricCutCapEvent.range_oldOutput_toRetainedCoreEvent
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (hOld : E.old = E.transition.trace.retainedCore) :
    range (E.toRetainedCoreEvent hOld).toMetricCutCapEvent.oldOutput = range E.oldOutput := by
  let e := E.retainedOldDiffeomorph hOld
  change range (E.oldOutput ∘ e) = range E.oldOutput
  exact e.surjective.range_comp E.oldOutput

private theorem exists_static_family_of_event_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : MetricCutCapEvent P Q a s) (E' : MetricCutCapEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s)
    (hE : HEq E' E)
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b) :
    ∃ (e : E'.RetainedBoundaryIndex ≃ E.RetainedBoundaryIndex)
      (S' : ∀ b : E'.RetainedBoundaryIndex, E'.PresentedStaticCap fixed D m ε b),
      (∀ b, HEq b.val (e b).val) ∧
      (∀ b, HEq (S' b).neck (S (e b)).neck) ∧
      (∀ b, (S' b).neck.scale = (S (e b)).neck.scale) ∧
      (∀ b, HEq (S' b).witness (S (e b)).witness) ∧
      (∀ b, HEq (S' b).inclusion (S (e b)).inclusion) ∧
      (∀ b, HEq (S' b).window (S (e b)).window) ∧
      HEq E'.outputMetric E.outputMetric ∧
      HEq (range E'.oldOutput) (range E.oldOutput) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨Equiv.refl _, S, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => rfl,
    fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem exists_static_family_of_retainedEvent_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (E : MetricCutCapEvent P Q a s) (hOld : E.old = E.transition.trace.retainedCore)
    (E' : RetainedCoreEvent P' Q' a' s')
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s)
    (hE : HEq E' (E.toRetainedCoreEvent hOld))
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b) :
    ∃ (e : E'.toMetricCutCapEvent.RetainedBoundaryIndex ≃ E.RetainedBoundaryIndex)
      (S' : ∀ b : E'.toMetricCutCapEvent.RetainedBoundaryIndex,
        E'.toMetricCutCapEvent.PresentedStaticCap fixed D m ε b),
      (∀ b, HEq b.val (e b).val) ∧
      (∀ b, HEq (S' b).neck (S (e b)).neck) ∧
      (∀ b, (S' b).neck.scale = (S (e b)).neck.scale) ∧
      (∀ b, HEq (S' b).witness (S (e b)).witness) ∧
      (∀ b, HEq (S' b).inclusion (S (e b)).inclusion) ∧
      (∀ b, HEq (S' b).window (S (e b)).window) ∧
      HEq E'.outputMetric E.outputMetric ∧
      HEq (range E'.toMetricCutCapEvent.oldOutput) (range E.oldOutput) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨Equiv.refl _, fun b => (S b).toRetained hOld,
    fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => rfl, fun _ => HEq.rfl, fun _ => HEq.rfl,
    fun _ => HEq.rfl, HEq.rfl, heq_of_eq (E.range_oldOutput_toRetainedCoreEvent hOld)⟩

private theorem exists_window_of_stage_metric_heq
    {P Q : OrientedThreeStage.{u}} (hP : P = Q)
    (gP : P.Metric) (gQ : Q.Metric) (hg : HEq gP gQ)
    {D q : ℝ} (g : SmoothRiemannianMetric ThreeModel (standardCapWindow D))
    (J : C(standardCapWindow D, Q.Carrier))
    (hJ : IsSmoothEmbedding ThreeModel ThreeModel ∞ J)
    (hmetric : ∀ x v w, g.inner x v w = q * gQ.inner (J x)
      (mfderiv ThreeModel ThreeModel J x v) (mfderiv ThreeModel ThreeModel J x w)) :
    ∃ K : C(standardCapWindow D, P.Carrier), HEq K J ∧
      IsSmoothEmbedding ThreeModel ThreeModel ∞ K ∧
      ∀ x v w, g.inner x v w = q * gP.inner (K x)
        (mfderiv ThreeModel ThreeModel K x v) (mfderiv ThreeModel ThreeModel K x w) := by
  cases hP
  cases eq_of_heq hg
  exact ⟨J, HEq.rfl, hJ, hmetric⟩

theorem RetainedCoreHistory.exists_window_at_appendEvent
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {D q : ℝ} (g : SmoothRiemannianMetric ThreeModel (standardCapWindow D))
    (J : C(standardCapWindow D, Q.Carrier))
    (hJ : IsSmoothEmbedding ThreeModel ThreeModel ∞ J)
    (hmetric : ∀ x v w, g.inner x v w = q * E.outputMetric.inner (J x)
      (mfderiv ThreeModel ThreeModel J x v) (mfderiv ThreeModel ThreeModel J x w)) :
    let K := H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    ∃ J' : C(standardCapWindow D, (K.stage (Fin.last K.eventCount)).Carrier),
      HEq J' J ∧ IsSmoothEmbedding ThreeModel ThreeModel ∞ J' ∧
      ∀ x v w, g.inner x v w = q *
        (K.initialMetric (Fin.last K.eventCount)).inner (J' x)
          (mfderiv ThreeModel ThreeModel J' x v) (mfderiv ThreeModel ThreeModel J' x w) := by
  exact exists_window_of_stage_metric_heq
    (H.appendEvent_stage_last E.incoming.lt (E.toRetainedCoreEvent hOld) hinit)
    _ E.outputMetric
    (H.appendEvent_initialMetric_last_heq E.incoming.lt (E.toRetainedCoreEvent hOld) hinit)
    g J hJ hmetric

theorem RetainedCoreHistory.exists_static_window_at_appendEvent
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) :
    let K := H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    ∃ J : C(standardCapWindow D, (K.stage (Fin.last K.eventCount)).Carrier),
      HEq J S.window ∧ IsSmoothEmbedding ThreeModel ThreeModel ∞ J ∧
      ∀ x v w, S.witness.windowMetric.inner x v w = S.neck.scale *
        (K.initialMetric (Fin.last K.eventCount)).inner (J x)
          (mfderiv ThreeModel ThreeModel J x v) (mfderiv ThreeModel ThreeModel J x w) := by
  exact H.exists_window_at_appendEvent E hOld hinit
    S.witness.windowMetric S.window S.window_smooth S.window_inner

theorem RetainedCoreHistory.exists_static_cap_family_at_appendEvent
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b) :
    let K := H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    let i : Fin K.eventCount := Fin.last H.eventCount
    ∃ (e : (K.toHistory.event i).RetainedBoundaryIndex ≃ E.RetainedBoundaryIndex)
      (S' : ∀ b : (K.toHistory.event i).RetainedBoundaryIndex,
        (K.toHistory.event i).PresentedStaticCap fixed D m ε b),
      HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
      (∀ b, HEq b.val (e b).val) ∧
      (∀ b, HEq (S' b).neck (S (e b)).neck) ∧
      (∀ b, (S' b).neck.scale = (S (e b)).neck.scale) ∧
      (∀ b, HEq (S' b).witness (S (e b)).witness) ∧
      (∀ b, HEq (S' b).inclusion (S (e b)).inclusion) ∧
      (∀ b, HEq (S' b).window (S (e b)).window) ∧
      HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
      HEq (range (K.toHistory.event i).oldOutput) (range E.oldOutput) := by
  let F := E.toRetainedCoreEvent hOld
  let K := H.appendEvent E.incoming.lt F hinit
  let i : Fin K.eventCount := Fin.last H.eventCount
  have hE : HEq (K.coreEvent i) F := by
    change HEq ((H.appendEvent E.incoming.lt F hinit).coreEvent (Fin.last H.eventCount)) F
    refine (heq_of_eq (H.appendEvent_coreEvent_last E.incoming.lt F hinit)).trans ?_
    change HEq (H.extendCoreEventLast F) F
    unfold RetainedCoreHistory.extendCoreEventLast
    have ht {P₁ Q₁ P₂ Q₂ : OrientedThreeStage.{u}} {a₁ s₁ a₂ s₂ : ℝ}
        (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (ha : a₁ = a₂) (hs : s₁ = s₂)
        (T : RetainedCoreEvent P₁ Q₁ a₁ s₁) :
        HEq (RetainedCoreEvent.transport hP hQ ha hs T) T := by
      cases hP
      cases hQ
      cases ha
      cases hs
      exact HEq.rfl
    exact ht _ _ _ _ _
  obtain ⟨e, S', hlabel, hneck, hscale, hwitness, hinclusion, hwindow, _, hold⟩ :=
    exists_static_family_of_retainedEvent_heq E hOld (K.coreEvent i)
      (H.appendEvent_stage_castSucc E.incoming.lt F hinit (Fin.last H.eventCount))
      (H.appendEvent_stage_last E.incoming.lt F hinit)
      (H.appendEvent_time_castSucc E.incoming.lt F hinit (Fin.last H.eventCount))
      (H.appendEvent_time_last E.incoming.lt F hinit) hE S
  exact ⟨e, S', hE, hlabel, hneck, hscale, hwitness, hinclusion, hwindow,
    H.appendEvent_initialMetric_last_heq E.incoming.lt F hinit, hold⟩

theorem RetainedCoreHistory.exists_static_cap_family_before_appendEvent
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (i : Fin H.eventCount)
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ b : (H.toHistory.event i).RetainedBoundaryIndex,
      (H.toHistory.event i).PresentedStaticCap fixed D m ε b) :
    let K := H.appendEvent hs E hinit
    ∃ (e : (K.toHistory.event i.castSucc).RetainedBoundaryIndex ≃
        (H.toHistory.event i).RetainedBoundaryIndex)
      (S' : ∀ b : (K.toHistory.event i.castSucc).RetainedBoundaryIndex,
        (K.toHistory.event i.castSucc).PresentedStaticCap fixed D m ε b),
      HEq (K.toHistory.event i.castSucc) (H.toHistory.event i) ∧
      (∀ b, HEq b.val (e b).val) ∧
      (∀ b, HEq (S' b).neck (S (e b)).neck) ∧
      (∀ b, (S' b).neck.scale = (S (e b)).neck.scale) ∧
      (∀ b, HEq (S' b).witness (S (e b)).witness) ∧
      (∀ b, HEq (S' b).inclusion (S (e b)).inclusion) ∧
      (∀ b, HEq (S' b).window (S (e b)).window) ∧
      HEq (K.toHistory.event i.castSucc).outputMetric (H.toHistory.event i).outputMetric ∧
      HEq (range (K.toHistory.event i.castSucc).oldOutput)
        (range (H.toHistory.event i).oldOutput) := by
  let K := H.appendEvent hs E hinit
  have hE : HEq (K.toHistory.event i.castSucc) (H.toHistory.event i) := by
    change HEq ((H.extendCoreEventFamily E i.castSucc).toMetricCutCapEvent) (H.toHistory.event i)
    rw [H.extendCoreEventFamily_toMetricCutCapEvent]
    exact H.toHistory.appendEvent_event_castSucc_heq hs E.toMetricCutCapEvent hinit i
  obtain ⟨e, S', hrest⟩ := exists_static_family_of_event_heq (H.toHistory.event i)
    (K.toHistory.event i.castSucc)
    (H.appendEvent_stage_castSucc hs E hinit i.castSucc)
    (H.appendEvent_stage_castSucc hs E hinit i.succ)
    (H.appendEvent_time_castSucc hs E hinit i.castSucc)
    (H.appendEvent_time_castSucc hs E hinit i.succ) hE S
  exact ⟨e, S', hE, hrest⟩

theorem RetainedCoreHistory.exists_static_cap_families_at_appendEvent
    {Q : OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u}) {s : ℝ}
    (E : MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    (S : ∀ i : Fin H.eventCount, ∀ b : (H.toHistory.event i).RetainedBoundaryIndex,
      (H.toHistory.event i).PresentedStaticCap fixed D m ε b)
    (T : ∀ b : E.RetainedBoundaryIndex, E.PresentedStaticCap fixed D m ε b) :
    let K := H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit
    ∃ S' : ∀ i : Fin K.eventCount, ∀ b : (K.toHistory.event i).RetainedBoundaryIndex,
        (K.toHistory.event i).PresentedStaticCap fixed D m ε b,
      (∀ i : Fin H.eventCount,
        ∃ e : (K.toHistory.event i.castSucc).RetainedBoundaryIndex ≃
            (H.toHistory.event i).RetainedBoundaryIndex,
          HEq (K.toHistory.event i.castSucc) (H.toHistory.event i) ∧
          (∀ b, HEq b.val (e b).val) ∧
          (∀ b, HEq (S' i.castSucc b).neck (S i (e b)).neck) ∧
          (∀ b, (S' i.castSucc b).neck.scale = (S i (e b)).neck.scale) ∧
          (∀ b, HEq (S' i.castSucc b).witness (S i (e b)).witness) ∧
          (∀ b, HEq (S' i.castSucc b).inclusion (S i (e b)).inclusion) ∧
          (∀ b, HEq (S' i.castSucc b).window (S i (e b)).window) ∧
          HEq (K.toHistory.event i.castSucc).outputMetric (H.toHistory.event i).outputMetric ∧
          HEq (range (K.toHistory.event i.castSucc).oldOutput)
            (range (H.toHistory.event i).oldOutput)) ∧
      ∃ e : (K.toHistory.event (Fin.last H.eventCount)).RetainedBoundaryIndex ≃ E.RetainedBoundaryIndex,
        HEq (K.coreEvent (Fin.last H.eventCount)) (E.toRetainedCoreEvent hOld) ∧
        (∀ b, HEq b.val (e b).val) ∧
        (∀ b, HEq (S' (Fin.last H.eventCount) b).neck (T (e b)).neck) ∧
        (∀ b, (S' (Fin.last H.eventCount) b).neck.scale = (T (e b)).neck.scale) ∧
        (∀ b, HEq (S' (Fin.last H.eventCount) b).witness (T (e b)).witness) ∧
        (∀ b, HEq (S' (Fin.last H.eventCount) b).inclusion (T (e b)).inclusion) ∧
        (∀ b, HEq (S' (Fin.last H.eventCount) b).window (T (e b)).window) ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        HEq (range (K.toHistory.event (Fin.last H.eventCount)).oldOutput) (range E.oldOutput) := by
  classical
  let F := E.toRetainedCoreEvent hOld
  let K := H.appendEvent E.incoming.lt F hinit
  obtain ⟨eNew, T', hnew⟩ := H.exists_static_cap_family_at_appendEvent E hOld hinit T
  have hex (i : Fin H.eventCount) := H.exists_static_cap_family_before_appendEvent
    E.incoming.lt F hinit i (S i)
  choose eOld S₀ hold using hex
  let S' : ∀ i : Fin (H.eventCount + 1), ∀ b : (K.toHistory.event i).RetainedBoundaryIndex,
      (K.toHistory.event i).PresentedStaticCap fixed D m ε b := Fin.lastCases T' S₀
  have hOldFamily (i : Fin H.eventCount) : S' i.castSucc = S₀ i :=
    Fin.lastCases_castSucc i
  have hNewFamily : S' (Fin.last H.eventCount) = T' :=
    Fin.lastCases_last
  refine ⟨S', ?_, ?_⟩
  · intro i
    refine ⟨eOld i, ?_⟩
    exact (hOldFamily i).symm ▸ hold i
  · refine ⟨eNew, ?_⟩
    exact hNewFamily.symm ▸ hnew

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end PresentedStaticCapHistorySource
