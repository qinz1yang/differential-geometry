module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistorySurvivorIncomingDerivatives2Window
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.ParabolicTerminalBallFlowWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TerminalCurvatureDerivativeBoundsWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem guard_le_of_start_bound {q Q Rz s c t cg : ℝ} (hq : 0 < q) (hqQ : q ≤ Q)
    (hRz : Rz ≤ 2 * Q) (hct : c ≤ t) (hcs : c ≤ s) (hcg : 2 * Q * (s - c) ≤ cg) :
    (s - t) * max q Rz ≤ cg := by
  have hM0 : 0 ≤ max q Rz := hq.le.trans (le_max_left _ _)
  have hM : max q Rz ≤ 2 * Q := max_le (by linarith) hRz
  calc (s - t) * max q Rz ≤ (s - c) * max q Rz :=
        mul_le_mul_of_nonneg_right (by linarith) hM0
    _ ≤ (s - c) * (2 * Q) := mul_le_mul_of_nonneg_left hM (by linarith)
    _ = 2 * Q * (s - c) := by ring
    _ ≤ cg := hcg

private theorem window_budget {s θ Q A cg : ℝ} (hQ : 0 < Q) (h : 2 * (A * θ) ≤ cg) :
    2 * (A * Q) * (s - (s - θ / Q)) ≤ cg := by
  have heq : 2 * (A * Q) * (s - (s - θ / Q)) = 2 * (A * θ) := by field_simp; ring
  rw [heq]
  exact h

private theorem window_budget_one {s θ Q cg : ℝ} (hQ : 0 < Q) (h : 2 * θ ≤ cg) :
    2 * Q * (s - (s - θ / Q)) ≤ cg := by
  have heq : 2 * Q * (s - (s - θ / Q)) = 2 * θ := by field_simp; ring
  rw [heq]
  exact h

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_backwardSurvivorIncomingFootprint_curvature_bound_window_local
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (K : Set G.terminalRegularOpen) (U : Set (H.stage last).Carrier)
    (hKU : ∀ x ∈ K, x.val ∈ U) {c : ℝ} {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Rt : (H.stage last).Carrier → ℝ) {cg : ℝ}
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), c ≤ t →
      (s - t) * max q (Rt z) ≤ cg →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ x ∈ K, ∀ t ∈ Ioo (H.time last) s, c ≤ t → q < G.flow.scalar t x.val →
      |derivWithin (fun v => G.flow.scalar v x.val) (Iic t) t| ≤ C * G.flow.scalar t x.val ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici c) Phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s ∩ Ici c) Phi)
    (hscalar : ∀ x ∈ K, metricScalarAt L.metric x ≤ 2 * Q)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val))
    (hRt : ∀ x ∈ K, Rt x.val ≤ 2 * Q) (hcg : 2 * Q * (s - c) ≤ cg)
    (hc : H.time first ≤ c) (hcs : c < s)
    (htime : 6 * C * (s - c) * Q ≤ 1) :
    range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
    ∃ gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingFootprint first last hle G K),
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      gflow s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      IsSolutionOn ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorIncomingFootprint first last hle G K)) (Analysis.TimeInterval.RealTimeInterval.closed c s hcs.le) ∧
      ∀ t ∈ Icc c s, ∀ z : H.backwardSurvivorIncomingFootprint first last hle G K,
        normSq0S (gflow t) z 4 (metricRm04At (gflow t) z) ≤
          (4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0)) ^ 2 := by
  exact H.exists_backwardSurvivorIncomingFootprint_curvature_bound_window first last hle G L
    hinit K (U ∩ {z | Rt z ≤ 2 * Q}) (fun x hx => ⟨hKU x hx, hRt x hx⟩) hq hqQ hPhi
    (fun j hf hl z hz A t ht hct => hbound j hf hl z hz.1 A t ht hct
      (LongTime.guard_le_of_start_bound hq hqQ hz.2 hct hcs.le hcg))
    hfinal hpinch hpinchFinal hscalar htrace hc hcs htime

theorem curvDerivNorm_scaleMetric_terminal_le_of_backwardPointTrace_window_local
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) {r q Q θ : ℝ} {C : ℝ≥0}
    (hr : 0 < r) (hq : 0 < q) (hqQ : q ≤ Q) (hQ : 1 ≤ Q) (hθ : 0 < θ)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric x (r / Real.sqrt Q)))
    (U : Set (H.stage last).Carrier)
    (hKU : ∀ y ∈ riemannianClosedBallOf L.metric x (r / Real.sqrt Q), y.val ∈ U)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Rt : (H.stage last).Carrier → ℝ) {cg : ℝ}
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), s - θ / Q ≤ t →
      (s - t) * max q (Rt z) ≤ cg →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ y ∈ riemannianClosedBallOf L.metric x (r / Real.sqrt Q),
      ∀ t ∈ Ioo (H.time last) s, s - θ / Q ≤ t →
      q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (s - θ / Q)) Phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time last) s ∩ Ici (s - θ / Q)) Phi)
    (hscalar : ∀ y ∈ riemannianClosedBallOf L.metric x (r / Real.sqrt Q),
      metricScalarAt L.metric y ≤ 2 * Q)
    (htrace : ∀ y ∈ riemannianClosedBallOf L.metric x (r / Real.sqrt Q),
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val))
    (hRt : ∀ y ∈ riemannianClosedBallOf L.metric x (r / Real.sqrt Q),
      Rt y.val ≤ metricScalarAt L.metric y) (hcg : 2 * θ ≤ cg)
    (hc : H.time first ≤ s - θ / Q) (htime : 6 * C * θ ≤ 1) :
    let B := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
    ∀ m : ℕ, curvDerivNorm m (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x ≤
      shiLocalUniformBound 3 m (B * (θ / 4))
        (((r / 2) / (4 * Real.exp (9 * B * θ))) * Real.sqrt B /
          (4 * Real.exp (9 * B * (θ / 4)))) * B / Real.sqrt (θ / 4) ^ m := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hcs : s - θ / Q ≤ s := sub_le_self _ (div_nonneg hθ.le hQpos.le)
  exact H.curvDerivNorm_scaleMetric_terminal_le_of_backwardPointTrace_window first last hle G
    L hinit x hr hq hqQ hQ hθ hcompact (U ∩ {z | Rt z ≤ 2 * Q})
    (fun y hy => ⟨hKU y hy, (hRt y hy).trans (hscalar y hy)⟩) hPhi
    (fun j hf hl z hz A t ht hct => hbound j hf hl z hz.1 A t ht hct
      (LongTime.guard_le_of_start_bound hq hqQ hz.2 hct hcs (LongTime.window_budget_one hQpos hcg)))
    hfinal hpinch hpinchFinal hscalar htrace hc htime

theorem curvDerivNorm_scaleMetric_terminal_le_on_closedBall_of_backwardPointTrace_window_local
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) {a r q Q θ : ℝ} {C : ℝ≥0}
    (ha : 0 ≤ a) (hr : 0 < r) (hq : 0 < q) (hqQ : q ≤ Q) (hQ : 1 ≤ Q) (hθ : 0 < θ)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q)))
    (U : Set (H.stage last).Carrier)
    (hKU : ∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q), y.val ∈ U)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Rt : (H.stage last).Carrier → ℝ) {cg : ℝ}
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), s - θ / Q ≤ t →
      (s - t) * max q (Rt z) ≤ cg →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q),
      ∀ t ∈ Ioo (H.time last) s, s - θ / Q ≤ t →
      q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (s - θ / Q)) Phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time last) s ∩ Ici (s - θ / Q)) Phi)
    (hscalar : ∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q),
      metricScalarAt L.metric y ≤ 2 * Q)
    (htrace : ∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q),
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val))
    (hRt : ∀ y ∈ riemannianClosedBallOf L.metric x ((a + r) / Real.sqrt Q),
      Rt y.val ≤ metricScalarAt L.metric y) (hcg : 2 * θ ≤ cg)
    (hc : H.time first ≤ s - θ / Q) (htime : 6 * C * θ ≤ 1) :
    let B := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
    ∀ y ∈ riemannianClosedBallOf L.metric x (a / Real.sqrt Q),
    ∀ m : ℕ, curvDerivNorm m (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) y ≤
      shiLocalUniformBound 3 m (B * (θ / 4))
        (((r / 2) / (4 * Real.exp (9 * B * θ))) * Real.sqrt B /
          (4 * Real.exp (9 * B * (θ / 4)))) * B / Real.sqrt (θ / 4) ^ m := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hcs : s - θ / Q ≤ s := sub_le_self _ (div_nonneg hθ.le hQpos.le)
  exact H.curvDerivNorm_scaleMetric_terminal_le_on_closedBall_of_backwardPointTrace_window
    first last hle G L hinit x ha hr hq hqQ hQ hθ hcompact (U ∩ {z | Rt z ≤ 2 * Q})
    (fun y hy => ⟨hKU y hy, (hRt y hy).trans (hscalar y hy)⟩) hPhi
    (fun j hf hl z hz A t ht hct => hbound j hf hl z hz.1 A t ht hct
      (LongTime.guard_le_of_start_bound hq hqQ hz.2 hct hcs (LongTime.window_budget_one hQpos hcg)))
    hfinal hpinch hpinchFinal hscalar htrace hc htime

theorem exists_parabolically_controlled_incoming_terminal_ball_window_local
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (x : G.terminalRegularOpen) {r : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric x r))
    (U : Set (H.stage last).Carrier)
    (hKU : ∀ y ∈ riemannianClosedBallOf L.metric x r, y.val ∈ U)
    {c : ℝ} {q Q : ℝ} {C : ℝ≥0} (hq : 0 < q) (hqQ : q ≤ Q)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Rt : (H.stage last).Carrier → ℝ) {cg : ℝ}
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), c ≤ t →
      (s - t) * max q (Rt z) ≤ cg →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ y ∈ riemannianClosedBallOf L.metric x r, ∀ t ∈ Ioo (H.time last) s, c ≤ t →
      q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici c) Phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s ∩ Ici c) Phi)
    (hscalar : ∀ y ∈ riemannianClosedBallOf L.metric x r, metricScalarAt L.metric y ≤ 2 * Q)
    (htrace : ∀ y ∈ riemannianClosedBallOf L.metric x r,
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val))
    (hRt : ∀ y ∈ riemannianClosedBallOf L.metric x r, Rt y.val ≤ metricScalarAt L.metric y)
    (hcg : 2 * Q * (s - c) ≤ cg)
    (hc : H.time first ≤ c) (hcs : c ≤ s)
    (htime : 6 * C * (s - c) * Q ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hwindow : ρ ^ 2 ≤ s - c)
    (hscale : ρ ^ 4 * (4 * Real.sqrt 3 * (Q + Phi (4 * Q) + Phi 0)) ^ 2 ≤ 1) :
    let K := riemannianClosedBallOf L.metric x r
    ∃ (p : H.backwardSurvivorIncomingFootprint first last hle G K)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := H.backwardSurvivorIncomingFootprint first last hle G K)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K p = x ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed c s hcs) ∧
      S.metric s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          S.metric t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        S.metric t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∃ B : Noncollapsing.FlowMetricBall (D := (Analysis.TimeInterval.RealTimeInterval.closed c s hcs)) S ⟨s, hcs, le_rfl⟩,
        B.center = p ∧ B.radius = ρ ∧ B.IsParabolicallyRmControlled ∧
        B.set = riemannianBallOf (S.metric s) p ρ ∧
        H.backwardSurvivorIncomingFootprintMap first last hle G K '' B.set =
          riemannianBallOf L.metric x ρ ∧
        B.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric x ρ) ∧
        IsCompact (riemannianClosedBallOf (S.metric s) p ρ) := by
  exact H.exists_parabolically_controlled_incoming_terminal_ball_window first last hle G L
    hinit x hr hcompact (U ∩ {z | Rt z ≤ 2 * Q})
    (fun y hy => ⟨hKU y hy, (hRt y hy).trans (hscalar y hy)⟩) hq hqQ hPhi
    (fun j hf hl z hz A t ht hct => hbound j hf hl z hz.1 A t ht hct
      (LongTime.guard_le_of_start_bound hq hqQ hz.2 hct hcs hcg))
    hfinal hpinch hpinchFinal hscalar htrace hc hcs htime hρ hρr hwindow hscale

theorem exists_uniform_parabolically_controlled_incoming_terminal_ball_radius_window_local
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ^ 2 ≤ θ ∧
    ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
      {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
      (x : G.terminalRegularOpen) {r q Q : ℝ} {C : ℝ≥0} (hQ : 1 ≤ Q),
    G.flow.metric (H.time last) = H.initialMetric last →
    0 < r → IsCompact (riemannianClosedBallOf L.metric x r) →
    ∀ U : Set (H.stage last).Carrier, (∀ y ∈ riemannianClosedBallOf L.metric x r, y.val ∈ U) →
    0 < q → q ≤ Q →
    ∀ (Rt : (H.stage last).Carrier → ℝ) (cg : ℝ),
    (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), s - θ / Q ≤ t →
      (s - t) * max q (Rt z) ≤ cg →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2) →
    (∀ y ∈ riemannianClosedBallOf L.metric x r, ∀ t ∈ Ioo (H.time last) s, s - θ / Q ≤ t →
      q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (s - θ / Q)) Phi) →
    (Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s ∩ Ici (s - θ / Q)) Phi) →
    (∀ y ∈ riemannianClosedBallOf L.metric x r, metricScalarAt L.metric y ≤ 2 * Q) →
    (∀ y ∈ riemannianClosedBallOf L.metric x r,
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val)) →
    (∀ y ∈ riemannianClosedBallOf L.metric x r, Rt y.val ≤ metricScalarAt L.metric y) →
    2 * θ ≤ cg →
    H.time first ≤ s - θ / Q →
    6 * C * θ ≤ 1 →
    α / Real.sqrt Q < r →
    let K := riemannianClosedBallOf L.metric x r
    ∃ (p : H.backwardSurvivorIncomingFootprint first last hle G K)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := H.backwardSurvivorIncomingFootprint first last hle G K)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K p = x ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s - θ / Q) s
          (sub_le_self s (div_nonneg hθ.le (zero_le_one.trans hQ)))) ∧
      S.metric s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          S.metric t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        S.metric t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∃ B : Noncollapsing.FlowMetricBall (D := (Analysis.TimeInterval.RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (zero_le_one.trans hQ))))) S
          ⟨s, sub_le_self s (div_nonneg hθ.le (zero_le_one.trans hQ)), le_rfl⟩,
        B.center = p ∧ B.radius = α / Real.sqrt Q ∧ B.IsParabolicallyRmControlled ∧
        B.set = riemannianBallOf (S.metric s) p (α / Real.sqrt Q) ∧
        H.backwardSurvivorIncomingFootprintMap first last hle G K '' B.set =
          riemannianBallOf L.metric x (α / Real.sqrt Q) ∧
        B.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric x (α / Real.sqrt Q)) ∧
        IsCompact (riemannianClosedBallOf (S.metric s) p (α / Real.sqrt Q)) := by
  obtain ⟨α, hα, hα1, hαθ, hchoice⟩ :=
    exists_uniform_parabolically_controlled_incoming_terminal_ball_radius_window hPhi hθ
  refine ⟨α, hα, hα1, hαθ, ?_⟩
  intro H first last hle s G L x r q Q C hQ hinit hr hcompact U hKU hq hqQ Rt cg
    hbound hfinal hpinch hpinchFinal hscalar htrace hRt hcg hc htime hradius
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hcs : s - θ / Q ≤ s := sub_le_self _ (div_nonneg hθ.le hQpos.le)
  exact hchoice H first last hle G L x hQ hinit hr hcompact (U ∩ {z | Rt z ≤ 2 * Q})
    (fun y hy => ⟨hKU y hy, (hRt y hy).trans (hscalar y hy)⟩) hq hqQ
    (fun j hf hl z hz A t ht hct => hbound j hf hl z hz.1 A t ht hct
      (LongTime.guard_le_of_start_bound hq hqQ hz.2 hct hcs (LongTime.window_budget_one hQpos hcg)))
    hfinal hpinch hpinchFinal hscalar htrace hc htime hradius

variable {E XH M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace M] [ChartedSpace XH M] [IsManifold I ∞ M] [T2Space M]

theorem curvDerivNorm_historical_localPullback_le_of_backwardPointTrace_window_local
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K))
    (hlast : ∀ t ∈ Icc (H.time last) s,
      gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle G K))
    (Ψ : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hΨ : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {r q Q θ A : ℝ} {C : ℝ≥0}
    (hr : 0 < r) (hq : 0 < q) (hqQ : q ≤ A * Q) (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hθ : 0 < θ)
    (hmetric : ∀ t ∈ Icc (-(θ / 2)) 0, S.metric t =
      localPullMetric (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow (s + t / Q))) Ψ hΨ)
    (z : M)
    (hcompact : IsCompact (riemannianClosedBallOf L.metric
      (H.backwardSurvivorIncomingFootprintMap first last hle G K (Ψ z)) (r / Real.sqrt Q)))
    (hball : riemannianBallOf L.metric
      (H.backwardSurvivorIncomingFootprintMap first last hle G K (Ψ z)) (r / Real.sqrt Q) ⊆
        interior K)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (U : Set (H.stage last).Carrier) (hKU : ∀ y ∈ K, y.val ∈ U)
    (Rt : (H.stage last).Carrier → ℝ) {cg : ℝ}
    (hbound : ∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), s - θ / Q ≤ t →
      (s - t) * max q (Rt z) ≤ cg →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ y ∈ K,
      ∀ t ∈ Ioo (H.time last) s, s - θ / Q ≤ t →
      q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (s - θ / Q)) Phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time last) s ∩ Ici (s - θ / Q)) Phi)
    (hscalar : ∀ y ∈ K,
      metricScalarAt L.metric y ≤ 2 * (A * Q))
    (htrace : ∀ y ∈ K,
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val))
    (hRt : ∀ y ∈ K, Rt y.val ≤ metricScalarAt L.metric y) (hcg : 2 * (A * θ) ≤ cg)
    (hc : H.time first ≤ s - θ / Q) (htime : 6 * C * θ * A ≤ 1) :
    let B := 4 * Real.sqrt 3 * A * (1 + Phi 4 + Phi 0)
    ∀ m : ℕ, ∀ t ∈ Icc (-(θ / 2)) 0, curvDerivNorm m (S.metric t) z ≤
      shiLocalUniformBound 3 m (B * (θ / 4))
        (((r / 2) / (4 * Real.exp (9 * B * θ))) * Real.sqrt B /
          (4 * Real.exp (9 * B * (θ / 4)))) * B / Real.sqrt (θ / 4) ^ m := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hcs : s - θ / Q ≤ s := sub_le_self _ (div_nonneg hθ.le hQpos.le)
  exact H.curvDerivNorm_historical_localPullback_le_of_backwardPointTrace_window first last
    hle G L hinit K gflow hslabs hlast Ψ hΨ S hr hq hqQ hQ hA hθ hmetric z hcompact hball hPhi
    (U ∩ {w | Rt w ≤ 2 * (A * Q)}) (fun y hy => ⟨hKU y hy, (hRt y hy).trans (hscalar y hy)⟩)
    (fun j hf hl w hw B t ht hct => hbound j hf hl w hw.1 B t ht hct
      (LongTime.guard_le_of_start_bound hq hqQ hw.2 hct hcs (LongTime.window_budget hQpos hcg)))
    hfinal hpinch hpinchFinal hscalar htrace hc htime

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

end DifferentialGeometry.RicciFlow.LongTime
