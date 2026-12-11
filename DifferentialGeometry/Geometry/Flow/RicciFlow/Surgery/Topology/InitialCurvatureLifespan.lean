module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.History
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.CurvatureBlowupRateIntrinsic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity

public section

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff
noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private theorem intrinsic_curvature_heat_subsolution :
    IsHeatPotSubsolutionOn (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt) (DifferentialGeometry.Geometry.Metric.Family.flowG G.flow)
      (fun t x => RicciFlow.rmTowerCost 3 0 * Real.sqrt (RicciFlow.nablaKRm04NormSqIntrinsic G.flow 0 t x))
      (RicciFlow.nablaKRm04NormSqIntrinsic G.flow 0) := by
  refine
    { jointSmooth := RicciFlow.towerNorm_joint G.equation 0
      jointCont := ?_
      sliceSmooth := fun t _ => RicciFlow.nablaKNorm_smooth G.flow t 0
      timeDiff := ?_
      equation_le := ?_ }
  · simpa only [RicciFlow.nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, Nat.add_zero,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
      P.tensorFamily_normSq_continuousOn G.equation.smoothMetric.metricTensor_cont
        G.equation.rm04Cont
  · intro t ht x
    obtain ⟨t1, hat1, ht1t⟩ := exists_between ht.1
    have h := RicciFlow.isHeatPotSubsolutionOn_nablaKRm04NormSqIntrinsic_of_solution
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) G.equation hat1 (ht1t.trans ht.2)
    exact h.timeDiff t ⟨ht1t, ht.2⟩ x
  · intro t ht x
    obtain ⟨t1, hat1, ht1t⟩ := exists_between ht.1
    have h := RicciFlow.isHeatPotSubsolutionOn_nablaKRm04NormSqIntrinsic_of_solution
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) G.equation hat1 (ht1t.trans ht.2)
    simpa using h.equation_le t ⟨ht1t, ht.2⟩ x

private theorem intrinsic_curvature_unbounded (h : G.SingularEndpoint) :
    RicciFlow.Rm04NormSqUnboundedOn G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) := by
  intro K
  obtain ⟨t, ht, x, hx⟩ := h (Real.sqrt (max K 0) + 1)
    (by positivity) a ⟨le_rfl, G.lt⟩
  refine ⟨t, x, ⟨ht.1.le, ht.2⟩, ?_⟩
  have hsqrt := Real.sq_sqrt (show 0 ≤ max K 0 from le_max_right _ _)
  have hnorm : G.riemannNorm t x ^ 2 = RicciFlow.nablaKRm04NormSqIntrinsic G.flow 0 t x := by
    simpa only [riemannNorm, RicciFlow.nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero,
      Nat.add_zero] using Real.sq_sqrt
      (normSq0S_nonneg (G.flow.metric t) x 4 (G.flow.rm04 t x))
  nlinarith [Real.sqrt_nonneg (max K 0), le_max_left K 0]

theorem one_div_le_endpoint_sub_of_initial_curvature_bound
    (hsing : G.SingularEndpoint) {Q : ℝ} (hQ : 0 < Q)
    (hinit : ∀ x : P.Carrier, G.riemannNorm a x ≤ Q) :
    1 / (2592 * Q) ≤ s - a := by
  have hbound : ∀ x : P.Carrier, RicciFlow.nablaKRm04NormSqIntrinsic G.flow 0 a x ≤ Q ^ 2 := by
    intro x
    have hnorm : G.riemannNorm a x ^ 2 = RicciFlow.nablaKRm04NormSqIntrinsic G.flow 0 a x := by
      simpa only [riemannNorm, RicciFlow.nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero,
        Nat.add_zero] using Real.sq_sqrt
        (normSq0S_nonneg (G.flow.metric a) x 4 (G.flow.rm04 a x))
    have hn : 0 ≤ G.riemannNorm a x := Real.sqrt_nonneg _
    nlinarith [hinit x]
  have hcost : RicciFlow.rmTowerCost 3 0 = 2592 := by
    rw [RicciFlow.rmTowerCost_zero]
    norm_num
  have hc : 0 < RicciFlow.rmTowerCost 3 0 := by rw [hcost]; norm_num
  have h := RicciFlow.curvatureDoublingSpan_le_of_rm04NormSqUnbounded G.flow hc hQ
    (intrinsic_curvature_heat_subsolution G) (intrinsic_curvature_unbounded G hsing)
    ⟨le_rfl, G.lt⟩ hbound
  simpa only [Analysis.Parabolic.cubicDoublingTime, hcost] using h

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
end

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

private theorem initial_curvature_bound_of_identification
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}
    (A : InitialIdentification P g H) {K : ℝ}
    (hbound : ∀ x : P.Carrier, normSq0S g x 4 (metricRm04At g x) ≤ K) :
    ∀ x : (H.stage 0).Carrier,
      normSq0S (H.initialMetric 0) x 4 (metricRm04At (H.initialMetric 0) x) ≤ K := by
  have hg : localPullMetric (H.initialMetric 0) A.map A.map.isLocalDiffeomorph = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    exact A.metric_eq x v w
  intro y
  obtain ⟨x,rfl⟩ := A.map.surjective y
  have heq := normSq0S_metricRm04At_localPullMetric (H.initialMetric 0) A.map
    A.map.isLocalDiffeomorph x
  rw [hg] at heq
  exact heq ▸ hbound x

theorem exists_pos_le_singular_incoming_time_of_initialIdentification
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
      (∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint) →
      ∀ (last : Fin (H.eventCount + 1)) (s : ℝ)
        (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.metric (H.time last) = H.initialMetric last →
      G.SingularEndpoint → a ≤ s := by
  obtain ⟨K, hK, hbound⟩ := exists_normSq_metricRm04_bound g
  let Q := Real.sqrt K + 1
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨1/(2592*Q), by positivity, ?_⟩
  intro H A hsing last s G hinit hG
  have hzero := initial_curvature_bound_of_identification A hbound
  have hzero' (x : (H.stage 0).Carrier) :
      Real.sqrt (normSq0S (H.initialMetric 0) x 4 (metricRm04At (H.initialMetric 0) x)) ≤ Q := by
    exact (Real.sqrt_le_sqrt (hzero x)).trans (by dsimp [Q]; linarith)
  cases last using Fin.cases with
  | zero =>
    have hh := G.one_div_le_endpoint_sub_of_initial_curvature_bound hG hQ
      (fun x => by
        change Real.sqrt (normSq0S (G.flow.metric (H.time 0)) x 4
          (metricRm04At (G.flow.metric (H.time 0)) x)) ≤ Q
        rw [hinit]
        exact hzero' x)
    simpa only [H.time_zero, sub_zero] using hh
  | succ i =>
    let j : Fin H.eventCount := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hj : j.castSucc = 0 := Fin.ext rfl
    have hh := (H.event j).incoming.one_div_le_endpoint_sub_of_initial_curvature_bound
      (hsing j) hQ (fun x => by
        change Real.sqrt (normSq0S ((H.event j).incoming.flow.metric (H.time j.castSucc)) x 4
          (metricRm04At ((H.event j).incoming.flow.metric (H.time j.castSucc)) x)) ≤ Q
        rw [H.event_initial j]
        have hz : ∀ y : (H.stage j.castSucc).Carrier,
            Real.sqrt (normSq0S (H.initialMetric j.castSucc) y 4
              (metricRm04At (H.initialMetric j.castSucc) y)) ≤ Q := by
          exact hj.symm ▸ hzero'
        exact hz x)
    have hjtime : H.time j.castSucc = 0 := hj ▸ H.time_zero
    rw [hjtime, sub_zero] at hh
    exact hh.trans ((H.time_strictMono.monotone
      (show j.succ ≤ i.succ from Nat.succ_le_succ (Nat.zero_le _))).trans G.lt.le)

end DifferentialGeometry.RicciFlow.Surgery.Topology
