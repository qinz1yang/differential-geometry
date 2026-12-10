module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GlobalSurgeryPath
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPathState
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPathStep

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem pathState_initial (H : EventData.ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} (hat : a < t)
    (hregular : H.time (H.activeStage t) < t.val)
    {y x : (H.stageAt t).Carrier}
    (Y : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat.le) y)
    {r B : ℝ} (hr : 0 < r)
    (hbound : ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (20 * r),
      Real.sqrt (normSq0S (H.stageMetric (H.activeStage t) t) q 4
        (metricRm04At (H.stageMetric (H.activeStage t) t) q)) ≤ B)
    (γ : ℝ → (H.stageAt t).Carrier) (hγ0 : γ 0 = y) (hγ1 : γ 1 = x)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hclip : ∀ z, γ z = γ (projIcc (0 : ℝ) 1 zero_le_one z))
    (hlen : metricPathELength (H.stageMetric (H.activeStage t) t) γ 0 1 ≤ ENNReal.ofReal (3 * r)) :
    Nonempty (PathState H a t hat.le Y x B r (H.activeStage t)) := by
  let C := H.closedPrefixAt t hregular
  let G := C.restrictIncoming le_rfl C.lt le_rfl
  let L := C.endpointTerminalLimitMetric (H.stageAt t)
  have hfull : G.terminalRegularRegion = univ := C.terminalRegularRegion_eq_univ (H.stageAt t)
  let η : ℝ → G.terminalRegularOpen := fun z => ⟨γ z, by
    change γ z ∈ G.terminalRegularRegion
    rw [hfull]
    trivial⟩
  have hη : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η :=
    (contMDiff_subtypeVal_comp_iff G.terminalRegularOpen η).mp hγ
  have hL : L.metric = (H.stageMetric (H.activeStage t) t).restrictOpen G.terminalRegularOpen := by
    change (C.flow.metric t).restrictOpen G.terminalRegularOpen = _
    rw [H.closedPrefixAt_metric]
  have hcurv : ∀ z ∈ Icc (0 : ℝ) 1,
      Real.sqrt (normSq0S (H.stageMetric (H.activeStage t) t) (γ z) 4
        (metricRm04At (H.stageMetric (H.activeStage t) t) (γ z))) ≤ B := by
    intro z hz
    apply hbound
    have hd := edistOf_le_metricPathELength (H.stageMetric (H.activeStage t) t) hz.1
      (hγ.contMDiffOn.mono (Icc_subset_Icc le_rfl hz.2))
    rw [hγ0] at hd
    exact (hd.trans ((metricPathELength_mono _ _ le_rfl hz.2).trans hlen)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 20 * r)).mpr (by linarith))
  refine ⟨{
    lower := H.activeStage_mono hat.le
    upper := le_rfl
    top := t.val
    after_lower := hat
    before_top := le_rfl
    slab := G
    terminal := L
    active := fun v hv hvt => le_antisymm (H.activeStage_mono hvt.le) (H.le_activeStage v _ hv)
    metric := fun v _ => (H.closedPrefixAt_metric t hregular v).symm
    trace := BackwardPointTrace.singleton H (H.activeStage t) x
    curve := η
    smooth := hη
    clip := fun z => Subtype.ext (hclip z)
    center := by change γ 0 = _; rw [Y.endpoint_eq]; exact hγ0
    endpoint := hγ1
    length := ?_
    terminal_bound := ?_
    above := ?_
    seams := ?_ }⟩
  · rw [hL, metricPathELength_restrictOpen _ _ _ hη]
    have hηval : (Subtype.val : G.terminalRegularOpen → (H.stageAt t).Carrier) ∘ η = γ := rfl
    rw [hηval]
    simpa only [pathBudget, sub_self, mul_zero, Real.exp_zero, mul_one] using hlen
  · intro z hz
    rw [hL, Geometry.Neck.rmNormSq_restrictOpen]
    exact hcurv z hz
  · intro v _ hvt htv
    have h : v = t := Subtype.ext (le_antisymm hvt htv)
    subst v
    change normSq0S (H.stageMetric (H.activeStage t) t) x 4
      (metricRm04At (H.stageMetric (H.activeStage t) t) x) ≤ B ^ 2
    have hc := hcurv 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ1] at hc
    exact (Real.sqrt_le_iff.mp hc).2
  · intro i hf hl
    exact (not_le_of_gt i.castSucc_lt_succ (hl.trans hf)).elim

theorem bounded_trace_of_seed_path (H : EventData.ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} (hat : a < t)
    (hregular : H.time (H.activeStage t) < t.val)
    {y p : (H.stageAt t).Carrier}
    (Y : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat.le) y)
    {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hy : y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r)
    (hroom : pathBudget B r t a < 20 * r)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) (20 * r),
      Real.sqrt (normSq0S (H.stageMetric (H.activeStage v) v) q 4
        (metricRm04At (H.stageMetric (H.activeStage v) v) q)) ≤ B)
    (hprotect : ∀ (i : Fin H.eventCount), H.activeStage a ≤ i.castSucc → i.succ ≤ H.activeStage t →
      ∀ γ : ℝ → (H.stage i.succ).Carrier,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ →
      (∀ z, γ z = γ (projIcc (0 : ℝ) 1 zero_le_one z)) →
      (∀ z ∈ Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S (H.event i).outputMetric (γ z) 4
          (metricRm04At (H.event i).outputMetric (γ z))) ≤ B) →
      ∀ q : (H.event i).incoming.terminalRegularOpen,
        (H.event i).RegularCrossing q.val (γ 0) →
      ∃ η : ℝ → (H.event i).incoming.terminalRegularOpen,
        ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧
        (∀ z, η z = η (projIcc (0 : ℝ) 1 zero_le_one z)) ∧ η 0 = q ∧
        (∀ z ∈ Icc (0 : ℝ) 1, (H.event i).RegularCrossing (η z).val (γ z)) ∧
        metricPathELength (H.event i).terminal.metric η 0 1 =
          metricPathELength (H.event i).outputMetric γ 0 1 ∧
        ∀ z ∈ Icc (0 : ℝ) 1,
          Real.sqrt (normSq0S (H.event i).terminal.metric (η z) 4
            (metricRm04At (H.event i).terminal.metric (η z))) ≤ B)
    (x : (H.stageAt t).Carrier) (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (2 * r)) :
    ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat.le) x,
      A.isRmBoundedBy (hat := hat.le) B := by
  have hfinish (j : Fin (H.eventCount + 1)) :
      PathState H a t hat.le Y x B r j →
      ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat.le) x,
        A.isRmBoundedBy (hat := hat.le) B := by
    induction j using Fin.inductionOn with
    | zero =>
      intro S
      have hj : (0 : Fin (H.eventCount + 1)) = H.activeStage a :=
        le_antisymm (Fin.zero_le _) S.lower
      let S' : PathState H a t hat.le Y x B r (H.activeStage a) :=
        cast (congrArg (PathState H a t hat.le Y x B r) hj) S
      exact ⟨S'.trace, pathState_finish hr hB hroom hbound S'⟩
    | succ i ih =>
      intro S
      by_cases hj : i.succ = H.activeStage a
      · let S' : PathState H a t hat.le Y x B r (H.activeStage a) :=
          cast (congrArg (PathState H a t hat.le Y x B r) hj) S
        exact ⟨S'.trace, pathState_finish hr hB hroom hbound S'⟩
      · have hai : H.activeStage a ≤ i.castSucc := by
          apply Fin.le_iff_val_le_val.mpr
          change (H.activeStage a).val ≤ i.val
          have hlo : (H.activeStage a).val ≤ i.val + 1 := S.lower
          have hne : i.val + 1 ≠ (H.activeStage a).val := fun h => hj (Fin.ext h)
          omega
        obtain ⟨S'⟩ := pathState_prepend hr hB hroom hbound i hai S (hprotect i hai S.upper)
        exact ih S'
  obtain ⟨γ, hγ0, hγ1, hγ, hclip, hlen⟩ := exists_global_seed_path (H.stageAt t)
    (H.stageMetric (H.activeStage t) t) hr hy hx
  have htop : ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (20 * r),
      Real.sqrt (normSq0S (H.stageMetric (H.activeStage t) t) q 4
        (metricRm04At (H.stageMetric (H.activeStage t) t) q)) ≤ B := by
    have h := hbound t hat.le le_rfl
    rw [Y.endpoint_eq] at h
    exact h
  obtain ⟨S⟩ := pathState_initial H hat hregular Y hr htop γ hγ0 hγ1 hγ hclip hlen.le
  exact hfinish _ S

end DifferentialGeometry.RicciFlow.LongTime
