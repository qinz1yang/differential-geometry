module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Metric.Family.CoefficientExtension
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Geometry.Neck.NeckBufferSigmaCompact
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section


open Set Manifold Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem event_heq_transport {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    (E : EventData.MetricCutCapEvent P Q a s) : HEq (E.transport hP hQ ha hs) E := by
  cases hP
  cases hQ
  cases ha
  cases hs
  rfl

private theorem appendEvent_event_castSucc_heq
    (H : EventData.ObservedHistory.{u}) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (j : Fin H.eventCount) :
    HEq ((H.appendEvent E.incoming.lt E hinit).event j.castSucc) (H.event j) := by
  rw [H.appendEvent_event_apply, H.extendEventFamily_castSucc]
  exact event_heq_transport _ _ _ _ _

private theorem appendEvent_event_last_heq
    (H : EventData.ObservedHistory.{u}) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    HEq ((H.appendEvent E.incoming.lt E hinit).event (Fin.last H.eventCount)) E := by
  rw [H.appendEvent_event_last]
  exact event_heq_transport _ _ _ _ _

private theorem exists_neck_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (hE : HEq E F) {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k) :
    ∃ N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck F.terminal.metric δ k, HEq N' N := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨N, HEq.rfl⟩

private def castStageMap {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q)
    {X : Type*} [TopologicalSpace X] (f : C(X, P.Carrier)) : C(X, Q.Carrier) := h ▸ f

private theorem castStageMap_smooth {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q)
    {δ : ℝ} (f : C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, P.Carrier))
    (hf : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f) :
    IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (castStageMap h f) := by
  cases h
  exact hf

private theorem neck_normalizedMetric_eq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (hE : HEq E F) {δ : ℝ} {k : ℕ}
    {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k} {N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck F.terminal.metric δ k}
    (hN : HEq N N') : N.normalizedMetric = N'.normalizedMetric := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hN
  rfl

private theorem neck_chart_transport
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (hE : HEq E F) {δ : ℝ} {k : ℕ}
    {N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k} {N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck F.terminal.metric δ k}
    (hN : HEq N N') (f : C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, P.Carrier))
    (hf : ∀ x, f x = (N.chart x).1) :
    ∀ x, castStageMap hP f x = (N'.chart x).1 := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  cases eq_of_heq hN
  exact hf

private theorem crossing_transport
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (hE : HEq E F) {δ : ℝ}
    (f : C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, P.Carrier)) (g : C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, Q.Carrier))
    (hf : ∀ x, E.RegularCrossing (f x) (g x)) :
    ∀ x, F.RegularCrossing (castStageMap hP f x) (castStageMap hQ g x) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact hf

private theorem metric_transport
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (hE : HEq E F) {δ : ℝ}
    (f : C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, P.Carrier)) (t : ℝ) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    (V W : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x) :
    (F.incoming.flow.metric t).inner (castStageMap hP f x)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (castStageMap hP f) x V)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (castStageMap hP f) x W) =
    (E.incoming.flow.metric t).inner (f x)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x V)
      (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x W) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  rfl

namespace ObservedHistory

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ∞ M] [T2Space M]
  (H : EventData.ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (J : (H.stage last).IncomingSlab (H.time last) s) (L : J.TerminalLimitMetric)
  (K : Set J.terminalRegularOpen)
  (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingFootprint first last hle J K))
  (Q : ℝ) (hQ : 0 < Q)
  (Phi : M → H.backwardSurvivorIncomingFootprint first last hle J K)
  (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.prospective_slab_metric_inner
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last)
    {t : ℝ} (ht : t < H.time j.succ)
    (hGt : G t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
      (H.backwardSurvivorIncomingDomain first last hle J)).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle J K))
    (x : M) (v w : TangentSpace I x) :
    (localPullMetric (scaleMetric Q hQ (G t)) Phi hPhi).inner x v w =
      Q * ((H.event j).incoming.flow.metric t).inner
        (H.backwardSurvivorMap first last hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) (Phi x).val.val)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first last hle
          j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Phi y).val.val) x v)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first last hle
          j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Phi y).val.val) x w) := by
  rw [localPullMetric_inner, scaleMetric_inner, hGt,
    SmoothRiemannianMetric.restrictOpen_inner]
  erw [SmoothRiemannianMetric.restrictOpen_inner,
    H.backwardSurvivorSlabMetric_before first last hle j hf hl ht,
    localPullMetric_inner]
  let psi : M → H.backwardSurvivorDomain first last hle := fun y => (Phi y).val.val
  have hpsi : MDifferentiable I DifferentialGeometry.Topology.Manifold.Background.ThreeModel psi :=
    ((contMDiff_subtype_val.comp contMDiff_subtype_val).comp hPhi.contMDiff).mdifferentiable
      (by decide)
  have hdp : mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel psi x = mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel Phi x := by
    exact (mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (fun y => (Phi y).val) x).trans
        (mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Phi x)
  have hd := mfderiv_comp x
    ((H.backwardSurvivorMap_isLocalDiffeomorph first last hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl)).mdifferentiable (by decide) (psi x))
    (hpsi x)
  rw [hdp] at hd
  change mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first last hle
    j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Phi y).val.val) x = _ at hd
  rw [hd]
  rfl

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.prospective_final_metric_inner
    {t : ℝ} (ht : t < s)
    (hGt : G t = (H.backwardSurvivorIncomingMetric first last hle J L t).restrictOpen
      (H.backwardSurvivorIncomingFootprint first last hle J K))
    (x : M) (v w : TangentSpace I x) :
    (localPullMetric (scaleMetric Q hQ (G t)) Phi hPhi).inner x v w =
      Q * (J.flow.metric t).inner
        (H.backwardSurvivorMap first last hle last hle le_rfl (Phi x).val.val)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first last hle
          last hle le_rfl (Phi y).val.val) x v)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first last hle
          last hle le_rfl (Phi y).val.val) x w) := by
  rw [localPullMetric_inner, scaleMetric_inner, hGt,
    H.backwardSurvivorIncomingMetric_before first last hle J L ht]
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  erw [SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have he : H.backwardSurvivorMap first last hle last hle le_rfl =
      Subtype.val := by
    funext z
    exact H.backwardSurvivorMap_last first last hle z
  rw [he]
  have hd : mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => (Phi y).val.val.val) x =
      mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel Phi x := by
    exact (mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (fun y => (Phi y).val.val) x).trans
      ((mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (fun y => (Phi y).val) x).trans
          (mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Phi x))
  rw [hd]
  rfl

end ObservedHistory

theorem first_le_stage_of_time_lt
    {H : EventData.ObservedHistory.{u}} {first : Fin (H.eventCount + 1)} {a : ℝ}
    (hstart : H.time first ≤ a) (j : Fin H.eventCount)
    (ha : a < H.time j.succ) : first ≤ j.castSucc := by
  by_contra hn
  have hj : j.succ ≤ first := by
    apply Fin.le_iff_val_le_val.mpr
    have hh := Fin.lt_def.mp (lt_of_not_ge hn)
    change j.val + 1 ≤ first.val
    exact hh
  exact (not_lt_of_ge ((H.time_strictMono.monotone hj).trans hstart)) ha

variable {δ θ : ℝ} (hθ : 1 < θ)

private theorem solution_metric_smooth_on_neckBuffer
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith))) :
    ∀ p : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, ∀ t ∈ Icc (-1 : ℝ) 0,
      ∃ U : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsOpen U ∧ p ∈ U ∧
        U ⊆ (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
          (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ A : ℝ × DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → (EuclideanSpace ℝ (Fin 2) × ℝ) →
          (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ,
        (∀ v w, ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) 𝓘(ℝ, ℝ) ∞
          (fun z => A z v w) (V ×ˢ U)) ∧
        ∀ s ∈ V ∩ Icc (-1 : ℝ) 0, ∀ x ∈ U, ∀ v w,
          A (s, x) v w = (S.metric s).inner x
            ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
              (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x v)
            ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
              (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x w) := by
  intro p t ht
  have hg := solution_metricCLMSection_contMDiffOn_closed S hS
    (show -θ < (-1 : ℝ) by linarith) (show (-1 : ℝ) < 0 by norm_num)
    (show Icc (-θ) 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)).carrier from Subset.rfl)
    (show Ioo (-θ) 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)).regular from Subset.rfl)
  obtain ⟨U, hU, hp, hUb, A, hA, hEq⟩ :=
    Geometry.Metric.exists_local_metric_coefficient_extension S.metric
      (by norm_num : (-1 : ℝ) < 0) hg p
  exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
    fun s hs x hx v w => hEq s hs.2 x hx v w⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_incomingBackwardNeck_appendEvent
    (H : EventData.ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (hle : first ≤ Fin.last H.eventCount) {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ k)
    (K : Set E.incoming.terminalRegularOpen)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first
      (Fin.last H.eventCount) hle E.incoming K)
    (hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
    (hmap : H.backwardSurvivorIncomingFootprintMap first
      (Fin.last H.eventCount) hle E.incoming K ∘ Φ = N.chart)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K))
    {θ : ℝ} (hθ : 1 < θ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)))
    (hterminal : S.metric 0 = N.normalizedMetric)
    (hmetric : ∀ t ∈ Ico (-1 : ℝ) 0, S.metric t = localPullMetric
      (scaleMetric N.scale N.scale_pos (G (s + t / N.scale))) Φ hΦ)
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc)
      (hl : j.succ ≤ Fin.last H.eventCount),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = ((H.backwardSurvivorSlabMetric first (Fin.last H.eventCount) hle
          j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) hle
            E.incoming)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K))
    (hlast : ∀ t ∈ Icc (H.time (Fin.last H.eventCount)) s,
      G t = (H.backwardSurvivorIncomingMetric first (Fin.last H.eventCount) hle
        E.incoming E.terminal t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K))
    (hstart : H.time first ≤ s - N.scale⁻¹)
    (Z : (b : ℕ) → (v : Icc (-1 : ℝ) 0) →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ b v x, Z b v x = iteratedDerivWithin b
      (fun t => metricTensorField (S.metric t) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x)
      (Icc (-1 : ℝ) 0) v.1)
    (hclose : ∃ η : ℝ, η < δ ∧ ∀ a b : ℕ, a + 2*b ≤ k →
      ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (a + 2) (cylinderTensorCovDeriv g (Z b v) a x)) ≤ η) :
    ∃ N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck
      ((H.appendEvent E.incoming.lt E hinit).event (Fin.last H.eventCount)).terminal.metric δ k,
      HEq N' N ∧ ∃ B : IncomingBackwardNeck (H.appendEvent E.incoming.lt E hinit)
        (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹),
        B.metric = S.metric ∧ B.timeDifferenceJet = Z := by
  let J : EventData.ObservedHistory.{u} := H.appendEvent E.incoming.lt E hinit
  let r : ℝ := Real.sqrt N.scale⁻¹
  have hrsq : r ^ 2 = N.scale⁻¹ := Real.sq_sqrt (inv_nonneg.mpr N.scale_pos.le)
  have htime : J.time (Fin.last H.eventCount).succ = s :=
    H.appendEvent_time_last E.incoming.lt E hinit
  have hstage (j : Fin (H.eventCount + 1)) : J.stage j.castSucc = H.stage j :=
    H.appendEvent_stage_castSucc E.incoming.lt E hinit j
  have htimeOld (j : Fin (H.eventCount + 1)) : J.time j.castSucc = H.time j :=
    H.appendEvent_time_castSucc E.incoming.lt E hinit j
  have htimeCastSucc (j : Fin H.eventCount) : J.time j.castSucc.succ = H.time j.succ :=
    htimeOld j.succ
  have hevent : HEq (J.event (Fin.last H.eventCount)) E :=
    appendEvent_event_last_heq H E hinit
  obtain ⟨N', hneck⟩ := exists_neck_heq
    (E := E) (F := J.event (Fin.last H.eventCount))
    (hstage (Fin.last H.eventCount)).symm
    (H.extendStage_last Q E.outputMetric).symm
    (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm N
  refine ⟨N', hneck, ?_⟩
  have hf (j : Fin (H.eventCount + 1))
      (ha : J.time (Fin.last H.eventCount).succ - r^2 < J.time j.succ) :
      first ≤ j := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · apply first_le_stage_of_time_lt hstart j
      simpa only [htime, hrsq, htimeCastSucc] using ha
    · exact hle
  let Ψ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorDomain first (Fin.last H.eventCount) hle :=
    fun x => (Φ x).val.val
  have hPhiEmb : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ := by
    apply Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective hΦ
    intro x y hxy
    apply N.chart_smooth.isEmbedding.injective
    rw [← hmap]
    exact congrArg (H.backwardSurvivorIncomingFootprintMap first
      (Fin.last H.eventCount) hle E.incoming K) hxy
  have hΨ : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
      DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) hle E.incoming)
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
      DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K) Φ hPhiEmb
  let baseChart (j : Fin (H.eventCount + 1)) (hj : first ≤ j) :
      C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (H.stage j).Carrier) :=
    ⟨H.backwardSurvivorMap first (Fin.last H.eventCount) hle j hj (Fin.le_last j) ∘ Ψ,
      ((H.backwardSurvivorMap_isSmoothEmbedding first (Fin.last H.eventCount) hle j hj
        (Fin.le_last j)).contMDiff.comp hΨ.contMDiff).continuous⟩
  let chart (j : Fin J.eventCount) (_hj : j.val ≤ (Fin.last H.eventCount).val)
      (ha : J.time (Fin.last H.eventCount).succ - r^2 < J.time j.succ) :
      C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (J.stage j.castSucc).Carrier) :=
    castStageMap (hstage j).symm (baseChart j (hf j ha))
  change ∃ B : IncomingBackwardNeck J (Fin.last H.eventCount) N' r,
    B.metric = S.metric ∧ B.timeDifferenceJet = Z
  refine ⟨{
    radius_pos := Real.sqrt_pos.mpr (inv_pos.mpr N.scale_pos)
    left_nonneg := (congrArg (fun t : ℝ => 0 ≤ t)
      (congrArg₂ (fun a b : ℝ => a - b) htime hrsq)).mpr
        ((H.time_nonneg first).trans hstart)
    stageChart := chart
    stageChart_smooth := ?_
    terminal_chart := ?_
    crossing := ?_
    metric := S.metric
    terminal_metric := hterminal.trans ?_
    metric_on_slab := ?_
    timeDifferenceJet := Z
    timeDifferenceJet_eq := hZ
    parabolic_closeness := hclose
    metric_smooth := ?_ }, rfl, rfl⟩
  · intro j hj ha
    exact castStageMap_smooth (hstage j).symm (baseChart j (hf j ha))
      ((H.backwardSurvivorMap_isSmoothEmbedding first (Fin.last H.eventCount) hle j
        (hf j ha) (Fin.le_last j)).comp hΨ (by decide))
  · intro ha
    apply neck_chart_transport (E := E) (F := J.event (Fin.last H.eventCount))
      (N := N) (N' := N') (hstage (Fin.last H.eventCount)).symm
      (H.extendStage_last Q E.outputMetric).symm
      (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm hneck.symm
    intro x
    change H.backwardSurvivorMap first (Fin.last H.eventCount) hle
      (Fin.last H.eventCount) _ _ (Ψ x) = _
    rw [H.backwardSurvivorMap_last]
    exact congrArg Subtype.val (congrFun hmap x)
  · intro j hj next ha hn
    let j₀ : Fin H.eventCount := ⟨j.val, hj⟩
    exact crossing_transport (E := H.event j₀) (F := J.event j₀.castSucc)
      (hstage j₀.castSucc).symm (hstage j₀.succ).symm
      (htimeOld j₀.castSucc).symm (htimeOld j₀.succ).symm
      (appendEvent_event_castSucc_heq H E hinit j₀).symm
      (baseChart j₀.castSucc (hf j ha)) (baseChart j₀.succ (hf next hn))
      (fun x => H.backwardSurvivorMap_crossing first (Fin.last H.eventCount) hle j₀
        (hf j ha) (Fin.le_last j₀.succ) (Ψ x))
  · exact neck_normalizedMetric_eq (E := E) (F := J.event (Fin.last H.eventCount))
      (N := N) (N' := N') (hstage (Fin.last H.eventCount)).symm
      (H.extendStage_last Q E.outputMetric).symm
      (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm hneck.symm
  · intro j hj ha v hv htlo hthi x V W
    have hnormalized : s + r ^ 2 * v = s + v / N.scale := by
      rw [hrsq, div_eq_mul_inv, mul_comm]
    have hscale : (r ^ 2)⁻¹ = N.scale := by rw [hrsq, inv_inv]
    have htimeNormalized : J.time (Fin.last H.eventCount).succ + r ^ 2 * v =
        s + v / N.scale :=
      (congrArg (fun t : ℝ => t + r ^ 2 * v) htime).trans hnormalized
    replace htlo := (congrArg (fun t : ℝ => J.time j.castSucc ≤ t)
      htimeNormalized).mp htlo
    replace hthi := (congrArg (fun t : ℝ => t < J.time j.succ)
      htimeNormalized).mp hthi
    refine Eq.trans ?_ (congrArg (fun t : ℝ => (r ^ 2)⁻¹ *
      ((J.event j).incoming.flow.metric t).inner (chart j hj ha x)
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (chart j hj ha) x V)
        (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (chart j hj ha) x W))
      htimeNormalized).symm
    rw [hmetric v hv, hscale]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
    · have hlo : H.time j₀.castSucc ≤ s + v / N.scale :=
        (congrArg (fun t : ℝ => t ≤ s + v / N.scale) (htimeOld j₀.castSucc)).mp htlo
      have hhi : s + v / N.scale < H.time j₀.succ :=
        (congrArg (fun t : ℝ => s + v / N.scale < t) (htimeCastSucc j₀)).mp hthi
      have hm := H.prospective_slab_metric_inner first (Fin.last H.eventCount) hle
        E.incoming K G N.scale N.scale_pos Φ hΦ j₀ (hf j₀.castSucc ha) (Fin.le_last j₀.succ)
        hhi (hslabs j₀ _ _ _ ⟨hlo, hhi.le⟩) x V W
      have hc := metric_transport (E := H.event j₀) (F := J.event j₀.castSucc)
        (hstage j₀.castSucc).symm (hstage j₀.succ).symm
        (htimeOld j₀.castSucc).symm (htimeOld j₀.succ).symm
        (appendEvent_event_castSucc_heq H E hinit j₀).symm
        (baseChart j₀.castSucc (hf j₀.castSucc ha)) (s + v / N.scale) x V W
      exact hm.trans (congrArg (N.scale * ·) hc.symm)
    · have hlo : H.time (Fin.last H.eventCount) ≤ s + v / N.scale :=
        (congrArg (fun t : ℝ => t ≤ s + v / N.scale)
          (htimeOld (Fin.last H.eventCount))).mp htlo
      have hhi : s + v / N.scale < s :=
        (congrArg (fun t : ℝ => s + v / N.scale < t) htime).mp hthi
      have hm := H.prospective_final_metric_inner first (Fin.last H.eventCount) hle
        E.incoming E.terminal K G N.scale N.scale_pos Φ hΦ hhi (hlast _ ⟨hlo, hhi.le⟩) x V W
      have hc := metric_transport (E := E) (F := J.event (Fin.last H.eventCount))
        (hstage (Fin.last H.eventCount)).symm
        (H.extendStage_last Q E.outputMetric).symm
        (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm
        (baseChart (Fin.last H.eventCount) (hf (Fin.last H.eventCount) ha))
        (s + v / N.scale) x V W
      exact hm.trans (congrArg (N.scale * ·) hc.symm)
  · exact solution_metric_smooth_on_neckBuffer hθ S hS

end DifferentialGeometry.RicciFlow.Surgery.Topology
