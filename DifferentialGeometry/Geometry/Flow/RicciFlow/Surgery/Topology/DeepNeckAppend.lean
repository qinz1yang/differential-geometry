module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongWindowDeep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardNeckAppend
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardNeckAppend
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Manifold Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (appendEvent_event_castSucc_heq appendEvent_event_last_heq exists_neck_heq castStageMap castStageMap_smooth neck_normalizedMetric_eq neck_chart_transport crossing_transport metric_transport solution_metric_smooth_on_neckBuffer)
open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (prospective_slab_metric_inner prospective_final_metric_inner)
open DifferentialGeometry.RicciFlow.Surgery.Topology (first_le_stage_of_time_lt)

private local instance deepNeckBufferSigmaCompact {δ : ℝ} :
    SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)

private theorem solution_metric_smooth_on_neckBuffer_deep {δ θ θS : ℝ} (hθ : 0 < θ)
    (hθS : θ < θS)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (RealTimeInterval.closed (-θS) 0 (by linarith))) :
    ∀ p : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, ∀ t ∈ Icc (-θ) 0,
      ∃ U : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsOpen U ∧ p ∈ U ∧
        U ⊆ (trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
          (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ A : ℝ × DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → (EuclideanSpace ℝ (Fin 2) × ℝ) →
          (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ,
        (∀ v w, ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) 𝓘(ℝ, ℝ) ∞
          (fun z => A z v w) (V ×ˢ U)) ∧
        ∀ s ∈ V ∩ Icc (-θ) 0, ∀ x ∈ U, ∀ v w,
          A (s, x) v w = (S.metric s).inner x
            ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
              (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x v)
            ((trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
              (TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) p).symmL ℝ x w) := by
  intro p t _
  have hg := solution_metricCLMSection_contMDiffOn_closed S hS
    (show -θS < -θ by linarith) (show -θ < (0 : ℝ) by linarith)
    (show Icc (-θS) 0 ⊆ (RealTimeInterval.closed (-θS) 0 (by linarith)).carrier from
      Subset.rfl)
    (show Ioo (-θS) 0 ⊆ (RealTimeInterval.closed (-θS) 0 (by linarith)).regular from
      Subset.rfl)
  obtain ⟨U, hU, hp, hUb, A, hA, hEq⟩ :=
    Geometry.Metric.exists_local_metric_coefficient_extension S.metric
      (show -θ < (0 : ℝ) by linarith) hg p
  exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
    fun s hs x hx v w => hEq s hs.2 x hx v w⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_incomingBackwardNeckDeep_appendEvent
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
    {θ θS : ℝ} (hθ : 1 < θ) (hθS : θ < θS)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (hS : IsSolutionOn S (RealTimeInterval.closed (-θS) 0 (by linarith)))
    (hterminal : S.metric 0 = N.normalizedMetric)
    (hmetric : ∀ t ∈ Ico (-θ) 0, S.metric t = localPullMetric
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
    (hstart : H.time first ≤ s - θ * N.scale⁻¹)
    (Z : (b : ℕ) → (v : Icc (-1 : ℝ) 0) →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ b v x, Z b v x = iteratedDerivWithin b
      (fun t => metricTensorField (S.metric t) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x)
      (Icc (-1 : ℝ) 0) v.1)
    (hclose : ∃ η : ℝ, η < δ ∧ ∀ a b : ℕ, a + 2 * b ≤ k →
      ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (a + 2) (cylinderTensorCovDeriv g (Z b v) a x)) ≤ η)
    (Zd : (b : ℕ) → (v : Icc (-θ) 0) →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZd : ∀ b v x, Zd b v x = iteratedDerivWithin b
      (fun t => metricTensorField (S.metric t) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x)
      (Icc (-θ) 0) v.1)
    (hcloseD : ∃ η : ℝ, η < δ ∧ ∀ a b : ℕ, a + 2 * b ≤ k →
      ∀ v : Icc (-θ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (a + 2) (cylinderTensorCovDeriv g (Zd b v) a x)) ≤ η) :
    ∃ N' : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck
      ((H.appendEvent E.incoming.lt E hinit).event (Fin.last H.eventCount)).terminal.metric δ k,
      HEq N' N ∧ ∃ D : IncomingBackwardNeckDeep (H.appendEvent E.incoming.lt E hinit)
        (Fin.last H.eventCount) N' (Real.sqrt N.scale⁻¹) θ,
        D.metric = S.metric := by
  let J := H.appendEvent E.incoming.lt E hinit
  let r := Real.sqrt N.scale⁻¹
  have hrsq : r ^ 2 = N.scale⁻¹ := Real.sq_sqrt (inv_nonneg.mpr N.scale_pos.le)
  have hinvpos : 0 < N.scale⁻¹ := inv_pos.mpr N.scale_pos
  have hstart1 : H.time first ≤ s - N.scale⁻¹ :=
    hstart.trans (sub_le_sub_left (le_mul_of_one_le_left hinvpos.le hθ.le) s)
  have htime : J.time (Fin.last H.eventCount).succ = s :=
    H.appendEvent_time_last E.incoming.lt E hinit
  have hstage (j : Fin (H.eventCount + 1)) : J.stage j.castSucc = H.stage j :=
    H.appendEvent_stage_castSucc E.incoming.lt E hinit j
  have htimeOld (j : Fin (H.eventCount + 1)) : J.time j.castSucc = H.time j :=
    H.appendEvent_time_castSucc E.incoming.lt E hinit j
  have htimeCastSucc (j : Fin H.eventCount) : J.time j.castSucc.succ = H.time j.succ :=
    htimeOld j.succ
  have hevent := appendEvent_event_last_heq H E hinit
  obtain ⟨N', hneck⟩ := exists_neck_heq (hstage (Fin.last H.eventCount)).symm
    (H.extendStage_last Q E.outputMetric).symm
    (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm N
  refine ⟨N', hneck, ?_⟩
  have hf (j : Fin (H.eventCount + 1))
      (ha : J.time (Fin.last H.eventCount).succ - r ^ 2 < J.time j.succ) :
      first ≤ j := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
    · apply first_le_stage_of_time_lt hstart1 j
      simpa only [htime, hrsq, htimeCastSucc] using ha
    · exact hle
  have hfd (j : Fin (H.eventCount + 1))
      (ha : J.time (Fin.last H.eventCount).succ - θ * r ^ 2 < J.time j.succ) :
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
    exact (congrFun hmap x).symm.trans
      ((congrArg (H.backwardSurvivorIncomingFootprintMap first
        (Fin.last H.eventCount) hle E.incoming K) hxy).trans (congrFun hmap y))
  have hΨ : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
      DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingDomain first (Fin.last H.eventCount) hle E.incoming)
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
      DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount) hle E.incoming K) Φ
      hPhiEmb
  let baseChart (j : Fin (H.eventCount + 1)) (hj : first ≤ j) :
      C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (H.stage j).Carrier) :=
    ⟨H.backwardSurvivorMap first (Fin.last H.eventCount) hle j hj (Fin.le_last j) ∘ Ψ,
      ((H.backwardSurvivorMap_isSmoothEmbedding first (Fin.last H.eventCount) hle j hj
        (Fin.le_last j)).contMDiff.comp hΨ.contMDiff).continuous⟩
  let chart (j : Fin J.eventCount) (_hj : j.val ≤ (Fin.last H.eventCount).val)
      (ha : J.time (Fin.last H.eventCount).succ - r ^ 2 < J.time j.succ) :
      C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (J.stage j.castSucc).Carrier) :=
    castStageMap (hstage j).symm (baseChart j (hf j ha))
  let deepChart (j : Fin J.eventCount) (_hj : j.val ≤ (Fin.last H.eventCount).val)
      (ha : J.time (Fin.last H.eventCount).succ - θ * r ^ 2 < J.time j.succ) :
      C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (J.stage j.castSucc).Carrier) :=
    castStageMap (hstage j).symm (baseChart j (hfd j ha))
  have baseChartSmooth (j : Fin (H.eventCount + 1)) (hfj : first ≤ j) :
      IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
        (castStageMap (hstage j).symm (baseChart j hfj)) := by
    apply castStageMap_smooth
    exact (H.backwardSurvivorMap_isSmoothEmbedding first (Fin.last H.eventCount) hle j
      hfj (Fin.le_last j)).comp hΨ (by decide)
  have baseCrossing (j : Fin H.eventCount)
      (hfj : first ≤ j.castSucc) (hfn : first ≤ j.succ) :
      ∀ x, (J.event j.castSucc).RegularCrossing
        (castStageMap (hstage j.castSucc).symm (baseChart j.castSucc hfj) x)
        (castStageMap (hstage j.succ).symm (baseChart j.succ hfn) x) :=
    crossing_transport (hstage j.castSucc).symm (hstage j.succ).symm
      (htimeOld j.castSucc).symm (htimeOld j.succ).symm
      (appendEvent_event_castSucc_heq H E hinit j).symm
      (baseChart j.castSucc hfj) (baseChart j.succ hfn)
      (fun x => H.backwardSurvivorMap_crossing first (Fin.last H.eventCount) hle j
        hfj (Fin.le_last j.succ) (Ψ x))
  have hnormalized (v : ℝ) : s + r ^ 2 * v = s + v / N.scale := by
    rw [hrsq, div_eq_mul_inv, mul_comm]
  have hscale : (r ^ 2)⁻¹ = N.scale := by rw [hrsq, inv_inv]
  have slabMetric (j : Fin (H.eventCount + 1)) (hfj : first ≤ j)
      (v : ℝ) (hv : v ∈ Ico (-θ) 0)
      (htlo : J.time j.castSucc ≤ J.time (Fin.last H.eventCount).succ + r ^ 2 * v)
      (hthi : J.time (Fin.last H.eventCount).succ + r ^ 2 * v < J.time j.succ)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) (V W : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x) :
      (S.metric v).inner x V W = (r ^ 2)⁻¹ *
        ((J.event j).incoming.flow.metric
          (J.time (Fin.last H.eventCount).succ + r ^ 2 * v)).inner
          (castStageMap (hstage j).symm (baseChart j hfj) x)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (castStageMap (hstage j).symm (baseChart j hfj)) x V)
          (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (castStageMap (hstage j).symm (baseChart j hfj)) x W) := by
    have harg : J.time (Fin.last H.eventCount).succ + r ^ 2 * v = s + v / N.scale := by
      rw [htime, hnormalized v]
    rw [harg] at htlo hthi ⊢
    rw [hscale]
    refine (congrArg (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) =>
      g.inner x V W) (hmetric v hv)).trans ?_
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
    · have hlo : H.time j₀.castSucc ≤ s + v / N.scale := by
        simpa only [htimeOld] using htlo
      have hhi : s + v / N.scale < H.time j₀.succ := by
        simpa only [htimeCastSucc] using hthi
      have hm := EventData.ObservedHistory.prospective_slab_metric_inner H first (Fin.last H.eventCount)
        hle E.incoming K G N.scale N.scale_pos Φ hΦ j₀ hfj
        (Fin.le_last j₀.succ) hhi (hslabs j₀ _ _ _ ⟨hlo, hhi.le⟩) x V W
      have hc := metric_transport (hstage j₀.castSucc).symm (hstage j₀.succ).symm
        (htimeOld j₀.castSucc).symm (htimeOld j₀.succ).symm
        (appendEvent_event_castSucc_heq H E hinit j₀).symm
        (baseChart j₀.castSucc hfj) (s + v / N.scale) x V W
      exact hm.trans (congrArg (N.scale * ·) hc.symm)
    · have hlo : H.time (Fin.last H.eventCount) ≤ s + v / N.scale := by
        simpa only [htimeOld] using htlo
      have hhi : s + v / N.scale < s := by
        simpa only [htime] using hthi
      have hm := EventData.ObservedHistory.prospective_final_metric_inner H first (Fin.last H.eventCount)
        hle E.incoming E.terminal K G N.scale N.scale_pos Φ hΦ hhi (hlast _ ⟨hlo, hhi.le⟩)
        x V W
      have hc := metric_transport (hstage (Fin.last H.eventCount)).symm
        (H.extendStage_last Q E.outputMetric).symm
        (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm
        (baseChart (Fin.last H.eventCount) hfj)
        (s + v / N.scale) x V W
      exact hm.trans (congrArg (N.scale * ·) hc.symm)
  change ∃ D : IncomingBackwardNeckDeep J (Fin.last H.eventCount) N' r θ,
    D.metric = S.metric
  refine ⟨{
    radius_pos := Real.sqrt_pos.mpr hinvpos
    left_nonneg := by erw [htime, hrsq]; exact (H.time_nonneg first).trans hstart1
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
    metric_smooth := solution_metric_smooth_on_neckBuffer (lt_trans hθ hθS) S hS
    one_le_depth := hθ.le
    deep_left_nonneg := by erw [htime, hrsq]; exact (H.time_nonneg first).trans hstart
    deepChart := deepChart
    deepChart_smooth := ?_
    deepChart_eq := fun _ _ _ _ => rfl
    deep_crossing := ?_
    deep_metric_on_slab := ?_
    deepJet := Zd
    deepJet_eq := hZd
    deep_closeness := hcloseD
    deep_metric_smooth :=
      solution_metric_smooth_on_neckBuffer_deep (by linarith) hθS S hS }, rfl⟩
  · intro j hj ha
    exact baseChartSmooth j (hf j ha)
  · intro ha
    apply neck_chart_transport (hstage (Fin.last H.eventCount)).symm
      (H.extendStage_last Q E.outputMetric).symm
      (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm hneck.symm
    intro x
    change H.backwardSurvivorMap first (Fin.last H.eventCount) hle
      (Fin.last H.eventCount) _ _ (Ψ x) = _
    rw [H.backwardSurvivorMap_last]
    exact congrArg Subtype.val (congrFun hmap x)
  · intro j hj next ha hn
    let j₀ : Fin H.eventCount := ⟨j.val, hj⟩
    exact baseCrossing j₀ (hf j ha) (hf next hn)
  · exact neck_normalizedMetric_eq (hstage (Fin.last H.eventCount)).symm
      (H.extendStage_last Q E.outputMetric).symm
      (htimeOld (Fin.last H.eventCount)).symm htime.symm hevent.symm hneck.symm
  · intro j hj ha v hv htlo hthi x V W
    exact slabMetric j (hf j ha) v ⟨(neg_le_neg hθ.le).trans hv.1, hv.2⟩ htlo hthi x V W
  · intro j hj ha
    exact baseChartSmooth j (hfd j ha)
  · intro j hj next ha hn
    let j₀ : Fin H.eventCount := ⟨j.val, hj⟩
    exact baseCrossing j₀ (hfd j ha) (hfd next hn)
  · intro j hj ha v hv htlo hthi x V W
    exact slabMetric j (hfd j ha) v hv htlo hthi x V W

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
