module

public import DifferentialGeometry.Geometry.Metric.Ball
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.IncompleteLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.OpenExhaustion
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ParabolicTerminalBallFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingFootprintVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncomingPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureEscape
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTraceSequence

public section

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem exists_normalized_curvature_derivative_bounds_of_buffered_backward_traces
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    {a r A θ : ℝ} {C : ℝ≥0} (ha : 0 ≤ a) (hr : 0 < r) (hA : 1 ≤ A)
    (hθ : 0 < θ) (htime : 6 * C * (A * θ) ≤ 1) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
    ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
      {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
    G.flow.metric (H.time last) = H.initialMetric last →
    ∀ (x : G.terminalRegularOpen) {q Q : ℝ}, 0 < q → q ≤ Q → ∀ hQ : 1 ≤ Q,
    IsCompact (riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r)) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) →
    Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) Phi →
    (∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r),
      metricScalarAt L.metric y ≤ 2 * (A * Q)) →
    (∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r),
      Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val)) →
    H.time first ≤ s - θ / Q →
    ∀ m : ℕ, ∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x a,
      CurvatureOperator.Derivatives.curvDerivNorm m (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) y ≤ B m := by
  let K := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
  let B := fun m => (shiLocalUniformBound 3 m (K * (A * θ / 4))
    (((r * Real.sqrt A / 2) / (4 * Real.exp (9 * K * (A * θ)))) * Real.sqrt K /
      (4 * Real.exp (9 * K * (A * θ / 4)))) * K / Real.sqrt (A * θ / 4) ^ m) *
        (A * Real.sqrt A ^ m)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hK : 0 < K := by dsimp only [K]; positivity [hPhi.pos 4, hPhi.pos 0]
  refine ⟨B, ?_, ?_⟩
  · intro m
    exact mul_nonneg (div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le)
      (by positivity)) (by positivity)
  intro H first last hle s G L hinit x q Q hq hqQ hQ hcompact hderiv hfinal hpinch hpinchFinal
    hscalar htrace hstart m y hy
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hAQ : 1 ≤ A * Q := hQ.trans (le_mul_of_one_le_left hQp.le hA)
  have hqAQ : q ≤ A * Q := hqQ.trans (le_mul_of_one_le_left hQp.le hA)
  have hradius (b : ℝ) : b * Real.sqrt A / Real.sqrt (A * Q) = b / Real.sqrt Q := by
    rw [Real.sqrt_mul hAp.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hAp)]
  have hball (b : ℝ) : riemannianClosedBallOf (scaleMetric Q hQp L.metric) x b =
      riemannianClosedBallOf L.metric x (b / Real.sqrt Q) := by
    conv_lhs => rw [show b = Real.sqrt Q * (b / Real.sqrt Q) by field_simp]
    exact riemannianClosedBallOf_scaleMetric Q hQp L.metric x _
  have houter : (a * Real.sqrt A + r * Real.sqrt A) / Real.sqrt (A * Q) = (a + r) / Real.sqrt Q := by
    rw [← add_mul, hradius]
  have ht : A * θ / (A * Q) = θ / Q := by field_simp
  have hbound := H.curvDerivNorm_scaleMetric_terminal_le_on_closedBall_of_backwardPointTrace
    first last hle G L hinit x (mul_nonneg ha (Real.sqrt_nonneg _))
    (mul_pos hr (Real.sqrt_pos.mpr hAp)) hq hqAQ hAQ (mul_pos hAp hθ)
    (by rw [houter, ← hball]; exact hcompact) hPhi hderiv (fun y _ => hfinal y.val)
    hpinch hpinchFinal (by simpa only [houter, ← hball] using hscalar)
    (by simpa only [houter, ← hball] using htrace) (by simpa only [ht] using hstart) htime y
      (by rw [hradius, ← hball]; exact hy) m
  have hmetric : scaleMetric (A * Q) (zero_lt_one.trans_le hAQ) L.metric =
      scaleMetric A hAp (scaleMetric Q hQp L.metric) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    simp only [scaleMetric_inner]
    ring
  rw [hmetric, CurvatureOperator.Derivatives.curvDerivNorm_scaleMetric] at hbound
  exact (div_le_iff₀ (by positivity : 0 < A * Real.sqrt A ^ m)).mp hbound

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_terminal_normalized_inner_ball_curvature_derivative_bounds_of_backward_traces
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1))
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (last n)) = (H n).initialMetric (last n))
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      j.succ ≤ last n →
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (last n)).Carrier,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n)) Phi)
    {rho : ℝ}
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p B := by
  dsimp only
  intro R hR hRrho p
  obtain ⟨r, A, θ, hr, _hRr, hA, hθ, htime, hbuf⟩ := hbuffer R hR hRrho
  obtain ⟨B, hB, hbound⟩ := exists_normalized_curvature_derivative_bounds_of_buffered_backward_traces
    Phi hPhi hR.le hr hA hθ htime
  refine ⟨B p, hB p, ?_⟩
  filter_upwards [hbuf] with n hn
  intro y hy
  obtain ⟨first, hle, htrace, hstart⟩ := hn.2.2
  exact hbound (H n) first (last n) hle (G n) (L n) (hinit n) (x n)
    (hq n) (hqQ n) (hQ n) hn.1 (fun j _ hj => hderiv n j hj) (hfinal n)
    (fun j _ hj => hpinch n j hj) (hpinchFinal n) hn.2.1 htrace hstart p y hy

theorem exists_terminal_pointed_convergence_of_buffered_backward_traces
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1))
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (last n)) = (H n).initialMetric (last n))
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      j.succ ≤ last n →
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (last n)).Carrier,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n)) Phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    (hvol : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ENNReal.ofReal (κ * a ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G n).terminalRegularOpen
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
            (riemannianBallOf (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) y a)) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ M : Convergence.MetricConvergenceData F',
        (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ z ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (1 - eps) * P.metric.inner z v v ≤
            (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ∧
          (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ≤
            (1 + eps) * P.metric.inner z v v := by
  dsimp only
  let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
  have hcompact : ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R) := by
    intro R hR hRrho
    obtain ⟨r, A, θ, hr, _, _, _, _, hbuf⟩ := hbuffer R hR hRrho
    filter_upwards [hbuf] with n hn
    exact hn.1.of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (X.obj n).metric (X.obj n).basepoint)
        continuous_const) (riemannianClosedBallOf_mono _ _ (by linarith))
  have hjets := exists_terminal_normalized_inner_ball_curvature_derivative_bounds_of_backward_traces
    Phi hPhi H last s G L hinit x q Q hq hqQ hQ hderiv hfinal hpinch hpinchFinal hbuffer
  have hvolX : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric y a) := by
    simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin] using hvol
  exact exists_pointed_convergence_with_uniform_metric_bounds_on_base_components
    X hrho hcompact hjets hvolX

theorem exists_normalized_terminal_pointed_convergence_of_backward_traces_and_volume_tests
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1))
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (last n)) = (H n).initialMetric (last n))
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hscale : ∀ n, Q n = metricScalarAt (L n).metric (x n))
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      j.succ ≤ last n →
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (last n)).Carrier,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n)) Phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    (hvolume : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop,
        ∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ∀ b : ℝ, 0 < b → b < a / Real.sqrt (Q n) → ∀ᶠ t in 𝓝[<] s n,
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stage (last n)).Carrier
              ((G n).flow.metric t) (riemannianBallOf ((G n).flow.metric t) y.val b)) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ M : Convergence.MetricConvergenceData F',
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ z ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (1 - eps) * P.metric.inner z v v ≤
            (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ∧
          (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ≤
            (1 + eps) * P.metric.inner z v v := by
  dsimp only
  let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
  have hcompact : ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R) := by
    intro R hR hRrho
    obtain ⟨r, A, θ, hr, _, _, _, _, hbuf⟩ := hbuffer R hR hRrho
    filter_upwards [hbuf] with n hn
    exact hn.1.of_isClosed_subset
      (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (X.obj n).metric (X.obj n).basepoint)
        continuous_const) (riemannianClosedBallOf_mono _ _ (by linarith))
  have hjets := exists_terminal_normalized_inner_ball_curvature_derivative_bounds_of_backward_traces
    Phi hPhi H last s G L hinit x q Q hq hqQ hQ hderiv hfinal hpinch hpinchFinal hbuffer
  have hvol := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.normalized_inner_ball_volume_lower_bound_of_eventually_volume_ball_ge
    (fun n => (H n).stage (last n)) (fun n => (H n).time (last n)) s G L x Q
      (fun n => zero_lt_one.trans_le (hQ n)) rho hcompact hvolume
  have hvolX : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric y a) := by
    simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin] using hvol
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hM, hradial, hcompactP, hcapture, hbounds⟩ :=
    exists_pointed_convergence_with_uniform_metric_bounds_on_base_components X hrho hcompact hjets hvolX
  have hbase : metricScalarAt P.metric P.basepoint = 1 :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains M hM (by
      intro n
      change metricScalarAt (scaleMetric (Q (f n)) (zero_lt_one.trans_le (hQ (f n)))
        (L (f n)).metric) (x (f n)) = 1
      rw [metricScalarAt_scaleMetric, ← hscale (f n), inv_mul_cancel₀]
      exact ne_of_gt (zero_lt_one.trans_le (hQ (f n))))
  exact ⟨f, hf, r, hr, hrlim, P, F, M, hbase, hM, hradial, hcompactP, hcapture, hbounds⟩

theorem exists_normalized_terminal_pointed_convergence_at_scalar_escape_radius
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1))
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (last n)) = (H n).initialMetric (last n))
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hscale : ∀ n, Q n = metricScalarAt (L n).metric (x n))
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      j.succ ≤ last n →
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (last n)).Carrier,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n)) Phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hinner : ∀ R : ℝ, 0 < R → R < rho → ∃ A : ℝ, ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) R) ∧
      ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) R,
        metricScalarAt (L n).metric y / Q n ≤ A)
    (htrace : ∀ R : ℝ, 0 < R → R < rho → ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n in atTop,
      ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) R,
          Nonempty (Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
        (H n).time first ≤ s n - θ / Q n)
    (z : ∀ n, (G n).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (z n)).toReal)
      atTop (𝓝 rho))
    (hescape : Tendsto (fun n => metricScalarAt (L n).metric (z n) / Q n) atTop atTop)
    (hvolume : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop,
        ∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ∀ b : ℝ, 0 < b → b < a / Real.sqrt (Q n) → ∀ᶠ t in 𝓝[<] s n,
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stage (last n)).Carrier
              ((G n).flow.metric t) (riemannianBallOf ((G n).flow.metric t) y.val b)) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ M : Convergence.MetricConvergenceData F',
        (∀ (k : ℕ → ℕ), StrictMono k →
          (∀ n, riemannianEDistOf (X.obj (f (k n))).metric (X.obj (f (k n))).basepoint
            (z (f (k n))) ≠ ⊤) ∧
          Tendsto (fun n => (riemannianEDistOf (X.obj (f (k n))).metric
            (X.obj (f (k n))).basepoint (z (f (k n)))).toReal) atTop (𝓝 rho) ∧
          Tendsto (fun n => metricScalarAt (L (f (k n))).metric (z (f (k n))) / Q (f (k n)))
            atTop atTop) ∧
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ z ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (1 - eps) * P.metric.inner z v v ≤
            (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ∧
          (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ≤
            (1 + eps) * P.metric.inner z v v := by
  have hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n := by
    intro R hR hRrho
    let r := (rho - R) / 2
    have hr : 0 < r := by dsimp [r]; linarith only [hRrho]
    have hS : R + r < rho := by dsimp [r]; linarith only [hRrho]
    have hSR : 0 < R + r := add_pos hR hr
    obtain ⟨B, hB⟩ := hinner (R + r) hSR hS
    obtain ⟨θ0, hθ0, htr⟩ := htrace (R + r) hSR hS
    let A := max 1 B
    have hA : 1 ≤ A := le_max_left _ _
    have hAp : 0 < A := zero_lt_one.trans_le hA
    let θ := min θ0 (1 / (6 * (C + 1) * A))
    have hθ : 0 < θ := by dsimp [θ]; positivity
    have hθ0' : θ ≤ θ0 := min_le_left _ _
    have hθbudget : θ * (6 * (C + 1) * A) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hbudget : 6 * C * (A * θ) ≤ 1 := by
      nlinarith [mul_nonneg hAp.le hθ.le]
    refine ⟨r, A, θ, hr, hS, hA, hθ, hbudget, ?_⟩
    filter_upwards [hB, htr] with n hn ht
    obtain ⟨first, hle, htrace, hstart⟩ := ht
    refine ⟨hn.1, ?_, first, hle, htrace, ?_⟩
    · intro y hy
      have hscalar := (div_le_iff₀ (zero_lt_one.trans_le (hQ n))).mp (hn.2 y hy)
      have hBA : B ≤ A := le_max_right _ _
      have hQp : 0 < Q n := zero_lt_one.trans_le (hQ n)
      nlinarith
    · have hdiv := div_le_div_of_nonneg_right hθ0' (zero_lt_one.trans_le (hQ n)).le
      exact hstart.trans (sub_le_sub_left hdiv _)
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hbase, hM, hradial, hcompactP, hcapture, hbounds⟩ :=
    exists_normalized_terminal_pointed_convergence_of_backward_traces_and_volume_tests
      Phi hPhi H last s G L hinit x q Q hscale hq hqQ hQ hderiv hfinal hpinch hpinchFinal
      hrho hbuffer hvolume
  refine ⟨f, hf, r, hr, hrlim, P, F, M, ?_, hbase, hM, hradial, hcompactP, hcapture, hbounds⟩
  intro k hk
  exact ⟨fun n => hfinite (f (k n)), hdist.comp (hf.comp hk).tendsto_atTop,
    hescape.comp (hf.comp hk).tendsto_atTop⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem RetainedCoreHistory.normalized_inner_ball_volume_lower_bound_of_tested_backward_traces
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hs : ∀ n, (H n).horizon < s n)
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).toHistory.event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (Fin.last (H n).eventCount)).Carrier,
      ∀ t ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount,
      Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) Phi)
    {rho : ℝ}
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ first : Fin ((H n).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (htested : ∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n),
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ (y : (A.toHistory.stageAt time).Carrier) (b : ℝ), 0 < b → b ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) y b)) :
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ENNReal.ofReal (κ' * a ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G n).terminalRegularOpen
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
          (riemannianBallOf (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) y a) := by
  intro r R hr hrR hRrho J hJ
  obtain ⟨b, A, θ0, hb, _, hA, hθ0, hbudget, hbuf⟩ := hbuffer r hr (hrR.trans hRrho)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hAp
  have hgap : 0 < R - r := sub_pos.mpr hrR
  let a0 := min (b / 2) (min (R - r) (min σ (min 1 (1 / (J + 1)))))
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have ha0b : a0 ≤ b / 2 := min_le_left _ _
  have ha0R : a0 ≤ R - r := (min_le_right _ _).trans (min_le_left _ _)
  have ha0σ : a0 ≤ σ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha01 : a0 ≤ 1 := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha0J : a0 ≤ 1 / (J + 1) := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let θ := min (A * θ0) ((a0 * Real.sqrt A) ^ 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθA : θ ≤ A * θ0 := min_le_left _ _
  obtain ⟨α, hα, _, hαθ, hball⟩ :=
    EventData.ObservedHistory.exists_uniform_parabolically_controlled_incoming_terminal_ball_radius hPhi hθ
  have hαa0 : α ≤ a0 * Real.sqrt A := by
    have hh : α ^ 2 ≤ (a0 * Real.sqrt A) ^ 2 := hαθ.trans (min_le_right _ _)
    nlinarith [mul_pos ha0 hsqrtA]
  let a := α / Real.sqrt A
  have ha : 0 < a := div_pos hα hsqrtA
  have haa0 : a ≤ a0 := (div_le_iff₀ hsqrtA).mpr hαa0
  have hab : a < b := (haa0.trans ha0b).trans_lt (half_lt_self hb)
  have haJ : a * (J + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (haa0.trans ha0J)
  have ha1 : a ≤ 1 := haa0.trans ha01
  have hasmall : a ^ 4 * J ^ 2 ≤ 1 := by
    have h1 : a ^ 2 ≤ a := by nlinarith
    have h2 : a ^ 2 * J ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 hJ).trans (by linarith)
    have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hJ) h2 2
    nlinarith only [hh]
  refine ⟨a, κ, ha, hκ, by linarith only [haa0.trans ha0R], hasmall, ?_⟩
  filter_upwards [hbuf] with n hn y hy
  obtain ⟨first, htrace, hstart⟩ := hn.2.2
  have hQp : 0 < Q n := zero_lt_one.trans_le (hQ n)
  have hAQ : 1 ≤ A * Q n := (hQ n).trans (le_mul_of_one_le_left hQp.le hA)
  have hsqrtQ : 0 < Real.sqrt (Q n) := Real.sqrt_pos.mpr hQp
  have hsub : riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)) ⊆
      riemannianClosedBallOf (scaleMetric (Q n) hQp (L n).metric) (x n) (r + b) := by
    have heq : riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)) =
        riemannianClosedBallOf (scaleMetric (Q n) hQp (L n).metric) y b := by
      rw [← riemannianClosedBallOf_scaleMetric (Q n) hQp]
      congr 1
      field_simp
    rw [heq]
    exact riemannianClosedBallOf_subset_of_add_radius_le _ hr.le hb.le le_rfl hy
  have hcompact : IsCompact (riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n))) :=
    hn.1.of_isClosed_subset (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (L n).metric y)
      continuous_const) hsub
  have hradius : α / Real.sqrt (A * Q n) = a / Real.sqrt (Q n) := by
    rw [Real.sqrt_mul hAp.le]
    dsimp [a]
    field_simp
  have hstart' : (H n).time first ≤ s n - θ / (A * Q n) := by
    have hh : θ / (A * Q n) ≤ θ0 / Q n := by
      have hh := div_le_div_of_nonneg_right hθA (mul_pos hAp hQp).le
      have heq : A * θ0 / (A * Q n) = θ0 / Q n := by field_simp
      rwa [heq] at hh
    exact hstart.trans (sub_le_sub_left hh _)
  have hbudget' : 6 * C * θ ≤ 1 := (mul_le_mul_of_nonneg_left hθA (by positivity)).trans hbudget
  obtain ⟨p, S, _, _, _, _, hslabs, hlast, B, _, hBRadius, hB, _, himage, _, _⟩ :=
    hball (H n).toHistory first (Fin.last (H n).eventCount) (Fin.le_last first) (G n) (L n) y
      hAQ (hinit n) (div_pos hb hsqrtQ) hcompact (hq n)
      ((hqQ n).trans (le_mul_of_one_le_left hQp.le hA))
      (fun j _ _ => hderiv n j) (fun z _ => hfinal n z.val)
      (fun j _ _ => hpinch n j) (hpinchFinal n)
      (fun z hz => hn.2.1 z (hsub hz)) (fun z hz => htrace z (hsub hz)) hstart' hbudget'
      (by rw [hradius]; exact (div_lt_div_iff_of_pos_right hsqrtQ).mpr hab)
  have hBr : B.radius = a / Real.sqrt (Q n) := hBRadius.trans hradius
  have hBσ : B.radius ≤ σ := by
    rw [hBr]
    have hsq : 1 ≤ Real.sqrt (Q n) := Real.one_le_sqrt.mpr (hQ n)
    exact (div_le_self ha.le hsq).trans (haa0.trans ha0σ)
  exact (H n).normalized_terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball
    (G n) (L n) (hinit n) (hs n) first
    (riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n))) hstart'
    (sub_le_self _ (div_nonneg hθ.le (mul_pos hAp hQp).le)) S
    (fun j hf => hslabs j hf (Fin.le_last _)) hlast (x n) y hQp hr.le
    (by linarith only [hab.le]) B hB hBr hn.1 hy (by simpa only [hBRadius] using himage) hBσ (htested n)

theorem RetainedCoreHistory.exists_normalized_terminal_pointed_convergence_of_tested_backward_traces
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) = (H n).initialMetric (Fin.last (H n).eventCount))
    (hs : ∀ n, (H n).horizon < s n)
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (hscale : ∀ n, Q n = metricScalarAt (L n).metric (x n))
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).toHistory.event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (Fin.last (H n).eventCount)).Carrier,
      ∀ t ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount,
      Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) Phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ first : Fin ((H n).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (htested : ∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n),
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ (y : (A.toHistory.stageAt time).Carrier) (b : ℝ), 0 < b → b ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) y b)) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ M : Convergence.MetricConvergenceData F',
        metricScalarAt P.metric P.basepoint = 1 ∧
        (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ z ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (1 - eps) * P.metric.inner z v v ≤
            (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ∧
          (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ≤
            (1 + eps) * P.metric.inner z v v := by
  have hbuffer' : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ Fin.last (H n).eventCount),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n := by
    intro R hR hRrho
    obtain ⟨r, A, θ, hr, hrrho, hA, hθ, hbudget, hb⟩ := hbuffer R hR hRrho
    refine ⟨r, A, θ, hr, hrrho, hA, hθ, hbudget, ?_⟩
    filter_upwards [hb] with n hn
    obtain ⟨first, htrace, hstart⟩ := hn.2.2
    exact ⟨hn.1, hn.2.1, first, Fin.le_last first, htrace, hstart⟩
  have hvol := RetainedCoreHistory.normalized_inner_ball_volume_lower_bound_of_tested_backward_traces
    Phi hPhi H s G L hinit hs x q Q hq hqQ hQ hderiv hfinal hpinch hpinchFinal
      hbuffer hκ hσ htested
  obtain ⟨f, hf, r, hr, hrlim, P, F, M, hM, hradial, hcompactP, hcapture, hbounds⟩ :=
    EventData.ObservedHistory.exists_terminal_pointed_convergence_of_buffered_backward_traces
      Phi hPhi (fun n => (H n).toHistory) (fun n => Fin.last (H n).eventCount) s G L hinit
      x q Q hq hqQ hQ (fun n j _ => hderiv n j) hfinal (fun n j _ => hpinch n j)
      hpinchFinal hrho hbuffer' hvol
  have hbase : metricScalarAt P.metric P.basepoint = 1 :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains M hM (by
      intro n
      change metricScalarAt (scaleMetric (Q (f n)) (zero_lt_one.trans_le (hQ (f n)))
        (L (f n)).metric) (x (f n)) = 1
      rw [metricScalarAt_scaleMetric, ← hscale (f n), inv_mul_cancel₀]
      exact ne_of_gt (zero_lt_one.trans_le (hQ (f n))))
  exact ⟨f, hf, r, hr, hrlim, P, F, M, hbase, hM, hradial, hcompactP, hcapture, hbounds⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

end





section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_eventually_incomingFootprintLift_of_pointed_convergence
    (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    {s : ℕ → ℝ} (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (x : ∀ i, (G i).terminalRegularOpen)
    (g : ∀ i, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G i).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps
      { obj := fun i => { M := (G i).terminalRegularOpen, basepoint := x i, metric := g i } } P phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf P.metric P.basepoint R))
    (hupper : ∀ K : Set P.M, IsCompact K → ∀ C : ℝ, 1 < C → ∀ᶠ i in atTop,
      ∀ z ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (g (phi i)).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v) ≤ C ^ 2 * P.metric.inner z v v)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ i in atTop,
      ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
        (∀ y ∈ riemannianClosedBallOf (g (phi i)) (x (phi i)) R,
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
        (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i))
    (V : Opens P.M) (hV : IsCompact (closure (V : Set P.M))) :
    ∃ R θ : ℝ, 0 < R ∧ R < rho ∧ 0 < θ ∧ (∀ i, 0 < θ / Q i) ∧ ∀ᶠ i in atTop,
      ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
      ∃ Ψ : V → (H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
        (G (phi i)) (riemannianClosedBallOf (g (phi i)) (x (phi i)) R),
        (∀ y ∈ riemannianClosedBallOf (g (phi i)) (x (phi i)) R,
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
        (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i) ∧
        IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ ∧ Function.Injective Ψ ∧
        (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
          (G (phi i)) (riemannianClosedBallOf (g (phi i)) (x (phi i)) R) ∘ Ψ =
            (fun z : V => F.map i z.val) := by
  obtain ⟨R, hR, hRrho, hmaps⟩ :=
    F.exists_eventually_image_compact_subset_inner_ball hrho hradial hcompact hupper hV
  obtain ⟨θ, hθ, hbuffer⟩ := hbuffer R hR hRrho
  refine ⟨R, θ, hR, hRrho, hθ, fun i => div_pos hθ (hQ i), ?_⟩
  filter_upwards [hmaps, hbuffer] with i hi hbi
  obtain ⟨first, hle, htrace, hstart⟩ := hbi
  let Fv : V → (G (phi i)).terminalRegularOpen := fun z => F.map i z.val
  have hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Fv := by
    apply DifferentialGeometry.isLocalDiffeomorph_restrict_open V
    intro z
    exact (F.partialDiffeomorph i).isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (hi.1 (subset_closure z.property))
  have hFvinj : Function.Injective Fv := by
    intro z w hzw
    apply Subtype.ext
    exact (F.partialDiffeomorph i).toPartialEquiv.injOn
      (hi.1 (subset_closure z.property)) (hi.1 (subset_closure w.property)) hzw
  let K := riemannianClosedBallOf (g (phi i)) (x (phi i)) R
  have himage (z : V) : Fv z ∈ interior K :=
    Geometry.Metric.riemannianBallOf_subset_interior_riemannianClosedBallOf
      (g (phi i)) (x (phi i)) R (hi.2 ⟨z.val, subset_closure z.property, rfl⟩)
  exact ⟨first, hle,
    (H (phi i)).backwardSurvivorIncomingFootprintLift first (last (phi i)) hle
      (G (phi i)) K htrace Fv himage, htrace, hstart,
    (H (phi i)).backwardSurvivorIncomingFootprintLift_isLocalDiffeomorph first (last (phi i)) hle
      (G (phi i)) K htrace Fv himage hFv,
    (H (phi i)).backwardSurvivorIncomingFootprintLift_injective first (last (phi i)) hle
      (G (phi i)) K htrace Fv himage hFvinj,
    rfl⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_eventually_historical_solution_of_pointed_convergence
    (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    {s : ℕ → ℝ} (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (x : ∀ i, (G i).terminalRegularOpen)
    (L : ∀ i, (G i).TerminalLimitMetric)
    (hinit : ∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps
      { obj := fun i => { M := (G i).terminalRegularOpen, basepoint := x i, metric := scaleMetric (Q i) (hQ i) (L i).metric } } P phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf P.metric P.basepoint R))
    (hupper : ∀ K : Set P.M, IsCompact K → ∀ C : ℝ, 1 < C → ∀ᶠ i in atTop,
      ∀ z ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v) ≤ C ^ 2 * P.metric.inner z v v)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ i in atTop,
      ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
        (∀ y ∈ riemannianClosedBallOf (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R,
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
        (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i))
    (V : Opens P.M) (hV : IsCompact (closure (V : Set P.M))) :
    ∃ R θ : ℝ, ∃ hθ : 0 < θ, 0 < R ∧ R < rho ∧ (∀ i, 0 < θ / Q i) ∧ ∀ᶠ i in atTop,
      ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
      ∃ (Ψ : V → (H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
        (G (phi i)) (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R))
        (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
        (hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : V => F.map i z.val))
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R)))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)),
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R,
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
        (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i) ∧
        Function.Injective Ψ ∧
        (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
          (G (phi i)) (riemannianClosedBallOf
            (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R) ∘ Ψ =
              (fun z : V => F.map i z.val) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        S.metric 0 = localPullMetric
          (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric)
          (fun z : V => F.map i z.val) hFv ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric (Q (phi i)) (hQ (phi i)) (gflow (s (phi i) + t / Q (phi i)))) Ψ hΨ) ∧
        (∀ (j : Fin (H (phi i)).eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last (phi i)),
          ∀ t ∈ Icc ((H (phi i)).time j.castSucc) ((H (phi i)).time j.succ),
            gflow t = (((H (phi i)).backwardSurvivorSlabMetric first (last (phi i)) hle j hf hl t).restrictOpen ((H (phi i)).backwardSurvivorIncomingDomain first (last (phi i)) hle
                (G (phi i)))).restrictOpen
                  ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
                    (G (phi i)) (riemannianClosedBallOf
                      (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R))) ∧
        (∀ t ∈ Icc ((H (phi i)).time (last (phi i))) (s (phi i)),
          gflow t = ((H (phi i)).backwardSurvivorIncomingMetric first (last (phi i)) hle
            (G (phi i)) (L (phi i)) t).restrictOpen
              ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
                (G (phi i)) (riemannianClosedBallOf
                  (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R))) ∧
        gflow (s (phi i)) = localPullMetric (L (phi i)).metric
          ((H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R))
          ((H (phi i)).backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R)) := by
  obtain ⟨R, θ, hR, hRrho, hθ, hdepth, hlifts⟩ :=
    exists_eventually_incomingFootprintLift_of_pointed_convergence H last G x
      (fun i => scaleMetric (Q i) (hQ i) (L i).metric) Q hQ F hrho hradial hcompact hupper hbuffer V hV
  refine ⟨R, θ, hθ, hR, hRrho, hdepth, ?_⟩
  filter_upwards [hlifts] with i hi
  obtain ⟨first, hle, Ψ, htrace, hstart, hΨ, hinj, hmap⟩ := hi
  let K := riemannianClosedBallOf
    (scaleMetric (Q (phi i)) (hQ (phi i)) (L (phi i)).metric) (x (phi i)) R
  let Fv : V → (G (phi i)).terminalRegularOpen := fun z => F.map i z.val
  have hmapF : (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
      (G (phi i)) K ∘ Ψ = Fv := hmap
  have hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Fv := by
    rw [← hmapF]
    exact DifferentialGeometry.isLocalDiffeomorph_comp
      ((H (phi i)).backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (last (phi i)) hle
        (G (phi i)) K) hΨ
  have himage (z : V) : Fv z ∈ interior K := by
    have hz := (Ψ z).property
    change (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
      (G (phi i)) K (Ψ z) ∈ interior K at hz
    exact (congrFun hmapF z) ▸ hz
  obtain ⟨Ψ', hΨ', gflow, S, _, hmap', hS, hzero, hmetric, hslabs, hlast, hterminal⟩ :=
    (H (phi i)).exists_historical_localPullback_solution_from_incoming_slab first (last (phi i)) hle
      (G (phi i)) (L (phi i)) (hinit (phi i)) K htrace Fv hFv himage
      (hQ (phi i)) hθ.le hstart
  have heq : Ψ' = Ψ := by
    funext z
    apply (H (phi i)).backwardSurvivorIncomingFootprintMap_injective first (last (phi i)) hle
      (G (phi i)) K
    exact (congrFun hmap' z).trans (congrFun hmap z).symm
  have hmetric' (t : ℝ) : S.metric t = localPullMetric
      (scaleMetric (Q (phi i)) (hQ (phi i)) (gflow (s (phi i) + t / Q (phi i)))) Ψ hΨ := by
    simpa only [heq] using hmetric t
  exact ⟨first, hle, Ψ, hΨ, hFv, gflow, S, htrace, hstart, hinj, hmap, hS, hzero, hmetric', hslabs, hlast, hterminal⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_eventually_historical_solution_with_curvature_bounds_of_pointed_convergence
    (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    {s : ℕ → ℝ} (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (x : ∀ i, (G i).terminalRegularOpen)
    (L : ∀ i, (G i).TerminalLimitMetric)
    (hinit : ∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
    (q Q : ℕ → ℝ) (hq : ∀ i, 0 < q i) (hqQ : ∀ i, q i ≤ Q i)
    (hQ : ∀ i, 1 ≤ Q i)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps
      { obj := fun i => { M := (G i).terminalRegularOpen, basepoint := x i, metric := scaleMetric (Q i) (zero_lt_one.trans_le (hQ i)) (L i).metric } } P phi)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf P.metric P.basepoint R))
    (hupper : ∀ K : Set P.M, IsCompact K → ∀ C : ℝ, 1 < C → ∀ᶠ i in atTop,
      ∀ z ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v) ≤ C ^ 2 * P.metric.inner z v v)
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (last n)).Carrier,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n)) Phi)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧ ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r), metricScalarAt (L (phi i)).metric y ≤ 2 * (A * Q (phi i))) ∧
        ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
            (x (phi i)) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
          (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i))
    (V : Opens P.M) (hV : IsCompact (closure (V : Set P.M))) :
    ∃ R r A θ : ℝ, ∃ hθ : 0 < θ, ∃ B : ℕ → ℝ,
      0 < R ∧ 0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 6 * C * (A * θ) ≤ 1 ∧
      (∀ m, 0 ≤ B m) ∧ ∀ᶠ i in atTop,
      ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
      ∃ (Ψ : V → (H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
        (G (phi i)) (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r)))
        (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
        (hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : V => F.map i z.val))
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r))))
        (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)),
        (V : Set P.M) ⊆ F.source i ∧
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r), metricScalarAt (L (phi i)).metric y ≤ 2 * (A * Q (phi i))) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r),
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
        (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i) ∧
        Function.Injective Ψ ∧
        (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
          (G (phi i)) (riemannianClosedBallOf
            (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r)) ∘ Ψ =
              (fun z : V => F.map i z.val) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        S.metric 0 = localPullMetric
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (fun z : V => F.map i z.val) hFv ∧
        (∀ t, S.metric t = localPullMetric
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (gflow (s (phi i) + t / Q (phi i)))) Ψ hΨ) ∧
        (∀ (j : Fin (H (phi i)).eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last (phi i)),
          ∀ t ∈ Icc ((H (phi i)).time j.castSucc) ((H (phi i)).time j.succ),
            gflow t = (((H (phi i)).backwardSurvivorSlabMetric first (last (phi i)) hle j hf hl t).restrictOpen ((H (phi i)).backwardSurvivorIncomingDomain first (last (phi i)) hle
                (G (phi i)))).restrictOpen
                  ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
                    (G (phi i)) (riemannianClosedBallOf
                      (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r)))) ∧
        (∀ t ∈ Icc ((H (phi i)).time (last (phi i))) (s (phi i)),
          gflow t = ((H (phi i)).backwardSurvivorIncomingMetric first (last (phi i)) hle
            (G (phi i)) (L (phi i)) t).restrictOpen
              ((H (phi i)).backwardSurvivorIncomingFootprint first (last (phi i)) hle
                (G (phi i)) (riemannianClosedBallOf
                  (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r)))) ∧
        gflow (s (phi i)) = localPullMetric (L (phi i)).metric
          ((H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r)))
          ((H (phi i)).backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (last (phi i)) hle
            (G (phi i)) (riemannianClosedBallOf
              (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric) (x (phi i)) (R + r))) ∧
        ∀ m : ℕ, ∀ t ∈ Icc (-(θ / 2)) 0, ∀ z : V,
          CurvatureOperator.Derivatives.curvDerivNorm m (S.metric t) z ≤ B m := by
  obtain ⟨R, hR, hRrho, hmaps⟩ :=
    F.exists_eventually_image_compact_subset_inner_ball hrho hradial hcompact hupper hV
  obtain ⟨r, A, θ, hr, hRr, hA, hθ, htime, hbuffer⟩ := hbuffer R hR hRrho
  let b := 4 * Real.sqrt 3 * A * (1 + Phi 4 + Phi 0)
  let B : ℕ → ℝ := fun m => shiLocalUniformBound 3 m (b * (θ / 4))
    (((r / 2) / (4 * Real.exp (9 * b * θ))) * Real.sqrt b /
      (4 * Real.exp (9 * b * (θ / 4)))) * b / Real.sqrt (θ / 4) ^ m
  have hb : 0 < b := by dsimp only [b]; positivity [hPhi.pos 4, hPhi.pos 0]
  refine ⟨R, r, A, θ, hθ, B, hR, hr, hRr, hA, htime, fun m => ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hb.le) (by positivity)
  filter_upwards [hmaps, hbuffer] with i hi hbi
  obtain ⟨hK, hscalar, first, hle, htrace, hstart⟩ := hbi
  let K := riemannianClosedBallOf
    (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
    (x (phi i)) (R + r)
  let Fv : V → (G (phi i)).terminalRegularOpen := fun z => F.map i z.val
  have hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Fv := by
    apply DifferentialGeometry.isLocalDiffeomorph_restrict_open V
    intro z
    exact (F.partialDiffeomorph i).isLocalDiffeomorphAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (hi.1 (subset_closure z.property))
  have hinjF : Function.Injective Fv := by
    intro z w heq
    apply Subtype.ext
    exact (F.partialDiffeomorph i).toPartialEquiv.injOn
      (hi.1 (subset_closure z.property)) (hi.1 (subset_closure w.property)) heq
  have hnear (z : V) : riemannianEDistOf
      (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
      (x (phi i)) (Fv z) < ENNReal.ofReal R := hi.2 ⟨z.val, subset_closure z.property, rfl⟩
  have himage (z : V) : Fv z ∈ interior K := by
    apply Geometry.Metric.riemannianBallOf_subset_interior_riemannianClosedBallOf _ _ _
    exact (hnear z).trans_le (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hr.le : R ≤ R + r))
  obtain ⟨Ψ, hΨ, gflow, S, hPsi, hmap, hS, hzero, hmetric, hslabs, hlast, hterminal⟩ :=
    (H (phi i)).exists_historical_localPullback_solution_from_incoming_slab first (last (phi i)) hle
      (G (phi i)) (L (phi i)) (hinit (phi i)) K htrace Fv hFv himage
      (zero_lt_one.trans_le (hQ (phi i))) hθ.le hstart
  have hinj : Function.Injective Ψ := by
    rw [hPsi]
    exact (H (phi i)).backwardSurvivorIncomingFootprintLift_injective first (last (phi i)) hle
      (G (phi i)) K htrace Fv himage hinjF
  refine ⟨first, hle, Ψ, hΨ, hFv, gflow, S, (fun z hz => hi.1 (subset_closure hz)), hK, hscalar, htrace, hstart, hinj, hmap, hS, hzero,
    hmetric, hslabs, hlast, hterminal, ?_⟩
  intro m t ht z
  obtain ⟨hcompactZ, hballZ⟩ := Geometry.Metric.isCompact_riemannianClosedBallOf_and_subset_interior_scaledClosedBall_of_mem_scaledBall (L (phi i)).metric
    (zero_lt_one.trans_le (hQ (phi i))) hR hr hK (hnear z)
  have hpoint : (H (phi i)).backwardSurvivorIncomingFootprintMap first (last (phi i)) hle
      (G (phi i)) K (Ψ z) = Fv z := congrFun hmap z
  have hqAQ : q (phi i) ≤ A * Q (phi i) :=
    (hqQ (phi i)).trans (le_mul_of_one_le_left (zero_le_one.trans (hQ (phi i))) hA)
  have h := (H (phi i)).curvDerivNorm_historical_localPullback_le_of_backwardPointTrace
    first (last (phi i)) hle (G (phi i)) (L (phi i)) (hinit (phi i)) K gflow hslabs hlast Ψ hΨ S
    (C := C)
    hr (hq (phi i)) hqAQ (hQ (phi i)) hA hθ (fun t _ => hmetric t) z
    (by simpa only [hpoint] using hcompactZ) (by simpa only [hpoint] using hballZ) hPhi
    (fun j _ hl => hderiv (phi i) j hl)
    (fun y _ => hfinal (phi i) y.val)
    (fun j _ hl => hpinch (phi i) j hl) (hpinchFinal (phi i)) hscalar htrace hstart
    (by nlinarith [htime])
  exact h m t ht

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem metricCInfConvergenceOnCompacts_terminal_of_pointed_localPullback
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (V : TopologicalSpace.Opens P.M) (N : ℕ)
    (hsource : ∀ i, (V : Set P.M) ⊆ F.source (i + N))
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V))
    (hF : ∀ i, IsLocalDiffeomorph I I ∞
      (fun z : V => F.map (i + N) z.val))
    (hterminal : ∀ i, (S i).metric 0 =
      localPullMetric (X.obj (f (i + N))).metric (fun z : V => F.map (i + N) z.val) (hF i)) :
    DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S i).metric 0)
      (P.metric.restrictOpen V) (P.metric.restrictOpen V) := by
  apply Convergence.metricCInfConvergenceOnCompacts_of_pointed_pullback F C hcanonical V N hsource
  intro i z v w
  rw [hterminal i, localPullMetric_inner]
  have hval : MDifferentiableAt I I (Subtype.val : V → P.M) z := (contMDiff_subtype_val (I := I) (U := V) (n := ∞)).mdifferentiableAt (by decide)
  have hmap := (F.partialDiffeomorph (i + N)).mdifferentiableAt (by decide) (hsource i z.property)
  have hv := mfderiv_comp_apply z hmap hval v
  have hw := mfderiv_comp_apply z hmap hval w
  simp only [mfderiv_subtype_val_apply] at hv hw
  change (X.obj (f (i + N))).metric.inner (F.map (i + N) z.val) _ _ = _
  exact congrArg₂ (fun v' w' => (X.obj (f (i + N))).metric.inner (F.map (i + N) z.val) v' w') hv hw

end DifferentialGeometry.RicciFlow

end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : ObservedHistory.{u}} {first next last : Fin (H.eventCount + 1)}
  {hfirst : first ≤ last} {hnext : next ≤ last} {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s)
  (KLong KShort : Set G.terminalRegularOpen)
  {E XH M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace XH] {I : ModelWithCorners ℝ E XH}
  [TopologicalSpace M] [ChartedSpace XH M] [IsManifold I ∞ M] [T2Space M]
  {U V W : Opens M} (hWU : W ≤ U) (hWV : W ≤ V)
  (FLong : U → H.backwardSurvivorIncomingFootprint first last hfirst G KLong)
  (FShort : V → H.backwardSurvivorIncomingFootprint next last hnext G KShort)
  (hLong : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ FLong)
  (hShort : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ FShort)
  (hmap : H.backwardSurvivorIncomingFootprintMap first last hfirst G KLong ∘
      FLong ∘ Opens.inclusion hWU =
    H.backwardSurvivorIncomingFootprintMap next last hnext G KShort ∘
      FShort ∘ Opens.inclusion hWV)

include hmap in
private theorem historical_scaled_localPullback_overlap_of_terminal_map_eq
    (L : G.TerminalLimitMetric)
    (gLong : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint first last hfirst G KLong))
    (gShort : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorIncomingFootprint next last hnext G KShort))
    (hLongSlabs : ∀ (j : Fin H.eventCount) (hj : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gLong t = ((H.backwardSurvivorSlabMetric first last hfirst j hj hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hfirst G)).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hfirst G KLong))
    (hShortSlabs : ∀ (j : Fin H.eventCount) (hj : next ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gShort t = ((H.backwardSurvivorSlabMetric next last hnext j hj hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain next last hnext G)).restrictOpen
          (H.backwardSurvivorIncomingFootprint next last hnext G KShort))
    (hLongLast : ∀ t ∈ Icc (H.time last) s,
      gLong t = (H.backwardSurvivorIncomingMetric first last hfirst G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hfirst G KLong))
    (hShortLast : ∀ t ∈ Icc (H.time last) s,
      gShort t = (H.backwardSurvivorIncomingMetric next last hnext G L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint next last hnext G KShort))
    {Q : ℝ} (hQ : 0 < Q) {t : ℝ}
    (htfirst : H.time first ≤ s + t / Q) (htnext : H.time next ≤ s + t / Q) (ht : t ≤ 0) :
    (localPullMetric (scaleMetric Q hQ (gLong (s + t / Q))) FLong hLong).restrictOpenOfSubset hWU =
      (localPullMetric (scaleMetric Q hQ (gShort (s + t / Q))) FShort hShort).restrictOpenOfSubset hWV := by
  have hclock : s + t / Q ≤ s := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht hQ.le)
  have heq : (localPullMetric (gLong (s + t / Q)) FLong hLong).restrictOpenOfSubset hWU =
      (localPullMetric (gShort (s + t / Q)) FShort hShort).restrictOpenOfSubset hWV := by
    rcases le_total first next with hfn | hnf
    · exact localPullMetric_backwardSurvivorIncomingFootprint_overlap_of_terminal_eq
        hfn G KLong KShort hWU hWV FLong FShort hLong hShort hmap L gLong gShort
        hLongSlabs hShortSlabs hLongLast hShortLast ⟨htnext, hclock⟩
    · exact (localPullMetric_backwardSurvivorIncomingFootprint_overlap_of_terminal_eq
        hnf G KShort KLong hWV hWU FShort FLong hShort hLong hmap.symm L gShort gLong
        hShortSlabs hLongSlabs hShortLast hLongLast ⟨htfirst, hclock⟩).symm
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have h := congrArg (fun g => g.inner z v w) heq
  simp only [SmoothRiemannianMetric.restrictSubset_inner] at h ⊢
  change Q * _ = Q * _
  exact congrArg (Q * ·) h

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end

section

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem exists_compatible_solution_limits_of_pointed_terminal_pullbacks
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (V : ℕ → TopologicalSpace.Opens P.M) (N : ℕ → ℕ)
    (hsource : ∀ n i, (V n : Set P.M) ⊆ F.source (i + N n))
    (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n)
    (S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V n))
    (hS : ∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ n)) 0 (neg_nonpos.mpr (hθ n).le)))
    (hF : ∀ n i, IsLocalDiffeomorph I I ∞ (fun z : V n => F.map (i + N n) z.val))
    (hterminal : ∀ n i, (S n i).metric 0 = localPullMetric
      (X.obj (f (i + N n))).metric (fun z : V n => F.map (i + N n) z.val) (hF n i))
    (hcurv : ∀ n m, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop,
      ∀ t ∈ Icc (-(θ n / 2)) 0, ∀ z : V n, CurvatureOperator.Derivatives.curvDerivNorm m ((S n i).metric t) z ≤ B)
    (hcompat : ∀ n m t, t ∈ Icc (-(θ n / 4)) 0 → t ∈ Icc (-(θ m / 4)) 0 →
      (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
        (inf_le_left : V n ⊓ V m ≤ V n)) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
        (inf_le_right : V n ⊓ V m ≤ V m))) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∃ g : ∀ n, ℝ → SmoothRiemannianMetric I (V n),
        (∀ n, g n 0 = P.metric.restrictOpen (V n)) ∧
        (∀ n, IsSolutionOn ({ metric := g n } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := V n)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ n / 4)) 0 (by linarith [hθ n]))) ∧
        (∀ n, ∀ K : Set (V n), IsCompact K → ∀ q : ℕ, ∀ ε : ℝ, 0 < ε →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(θ n / 4)) 0,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K q ((S n (rho i - N n)).metric t)
              (g n t) (P.metric.restrictOpen (V n)) < ε) ∧
        ∀ n m t, t ∈ Icc (-(θ n / 4)) 0 → t ∈ Icc (-(θ m / 4)) 0 →
          (g n t).restrictOpenOfSubset (inf_le_left : V n ⊓ V m ≤ V n) =
            (g m t).restrictOpenOfSubset (inf_le_right : V n ⊓ V m ≤ V m) := by
  have ht : ∀ n, DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (fun i => (S n i).metric 0)
      (P.metric.restrictOpen (V n)) (P.metric.restrictOpen (V n)) :=
    fun n => metricCInfConvergenceOnCompacts_terminal_of_pointed_localPullback
      F C hcanonical (V n) (N n) (hsource n) (S n) (hF n) (hterminal n)
  apply exists_common_compatible_solution_subsequence_on_open_sets_and_intervals_of_terminal_convergence
    V (fun n => Analysis.TimeInterval.RealTimeInterval.closed (-(θ n)) 0 (neg_nonpos.mpr (hθ n).le))
    S hS (fun n => P.metric.restrictOpen (V n)) (fun n => -(θ n / 4)) (fun _ => 0)
    (fun n => by linarith [hθ n]) ?_ ?_ ht ?_ N hcompat
  · intro n t ht
    exact ⟨by linarith [ht.1, hθ n], ht.2⟩
  · intro n t ht
    exact ⟨by linarith [ht.1, hθ n], ht.2⟩
  · intro n K _ m
    obtain ⟨B, hB, hb⟩ := hcurv n m
    refine ⟨B, hB, hb.mono ?_⟩
    intro i hi t ht z _
    exact hi t ⟨by linarith [ht.1, hθ n], ht.2⟩ z

end DifferentialGeometry.RicciFlow

end
end

section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_compatible_historical_solution_limits_of_pointed_convergence
    (H : ℕ → ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
    {s : ℕ → ℝ} (G : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
    (x : ∀ i, (G i).terminalRegularOpen)
    (L : ∀ i, (G i).TerminalLimitMetric)
    (hinit : ∀ i, (G i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
    (q Q : ℕ → ℝ) (hq : ∀ i, 0 < q i) (hqQ : ∀ i, q i ≤ Q i)
    (hQ : ∀ i, 1 ≤ Q i)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} {phi : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps
      { obj := fun i => { M := (G i).terminalRegularOpen, basepoint := x i, metric := scaleMetric (Q i) (zero_lt_one.trans_le (hQ i)) (L i).metric } } P phi)
    (Mconv : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ i, Mconv.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {rho : ℝ} (hrho : 0 < rho)
    (hradial : ∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf P.metric P.basepoint R))
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      ∀ y : ((H n).stage j.castSucc).Carrier,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      q n < ((H n).event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t y ^ 2)
    (hfinal : ∀ n, ∀ y : ((H n).stage (last n)).Carrier,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ)) Phi)
    (hpinchFinal : ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n)) Phi)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧ ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
          (x (phi i)) (R + r), metricScalarAt (L (phi i)).metric y ≤ 2 * (A * Q (phi i))) ∧
        ∃ first : Fin ((H (phi i)).eventCount + 1), ∃ hle : first ≤ last (phi i),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric)
            (x (phi i)) (R + r),
            Nonempty (Surgery.Topology.BackwardPointTrace (H (phi i)) first (last (phi i)) hle y.val)) ∧
          (H (phi i)).time first ≤ s (phi i) - θ / Q (phi i))
    (V : ℕ → TopologicalSpace.Opens P.M) (hV : ∀ n, IsCompact (closure (V n : Set P.M))) :
    ∃ R r A θ : ℕ → ℝ, ∃ hθ : ∀ n, 0 < θ n, ∃ B : ℕ → ℕ → ℝ, ∃ N : ℕ → ℕ,
    ∃ S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V n),
      (∀ n, 0 < R n ∧ 0 < r n ∧ R n + r n < rho ∧ 1 ≤ A n ∧
        6 * C * (A n * θ n) ≤ 1 ∧ ∀ m, 0 ≤ B n m) ∧
      (∀ n i,
      ∃ first : Fin ((H (phi (i + N n))).eventCount + 1), ∃ hle : first ≤ last (phi (i + N n)),
      ∃ (Ψ : (V n) → (H (phi (i + N n))).backwardSurvivorIncomingFootprint first (last (phi (i + N n))) hle
        (G (phi (i + N n))) (riemannianClosedBallOf
          (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n))))
        (hΨ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ)
        (hFv : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : (V n) => F.map (i + N n) z.val))
        (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H (phi (i + N n))).backwardSurvivorIncomingFootprint first (last (phi (i + N n))) hle
            (G (phi (i + N n))) (riemannianClosedBallOf
              (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n))))),
        ((V n) : Set P.M) ⊆ F.source (i + N n) ∧
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric)
          (x (phi (i + N n))) ((R n) + (r n))) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric)
          (x (phi (i + N n))) ((R n) + (r n)), metricScalarAt (L (phi (i + N n))).metric y ≤ 2 * ((A n) * Q (phi (i + N n)))) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n)),
          Nonempty (Surgery.Topology.BackwardPointTrace (H (phi (i + N n))) first (last (phi (i + N n))) hle y.val)) ∧
        (H (phi (i + N n))).time first ≤ s (phi (i + N n)) - (θ n) / Q (phi (i + N n)) ∧
        Function.Injective Ψ ∧
        (H (phi (i + N n))).backwardSurvivorIncomingFootprintMap first (last (phi (i + N n))) hle
          (G (phi (i + N n))) (riemannianClosedBallOf
            (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n))) ∘ Ψ =
              (fun z : (V n) => F.map (i + N n) z.val) ∧
        IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ n)) 0 (neg_nonpos.mpr (hθ n).le)) ∧
        (S n i).metric 0 = localPullMetric
          (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric)
          (fun z : (V n) => F.map (i + N n) z.val) hFv ∧
        (∀ t, (S n i).metric t = localPullMetric
          (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (gflow (s (phi (i + N n)) + t / Q (phi (i + N n))))) Ψ hΨ) ∧
        (∀ (j : Fin (H (phi (i + N n))).eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last (phi (i + N n))),
          ∀ t ∈ Icc ((H (phi (i + N n))).time j.castSucc) ((H (phi (i + N n))).time j.succ),
            gflow t = (((H (phi (i + N n))).backwardSurvivorSlabMetric first (last (phi (i + N n))) hle j hf hl t).restrictOpen ((H (phi (i + N n))).backwardSurvivorIncomingDomain first (last (phi (i + N n))) hle
                (G (phi (i + N n))))).restrictOpen
                  ((H (phi (i + N n))).backwardSurvivorIncomingFootprint first (last (phi (i + N n))) hle
                    (G (phi (i + N n))) (riemannianClosedBallOf
                      (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n))))) ∧
        (∀ t ∈ Icc ((H (phi (i + N n))).time (last (phi (i + N n)))) (s (phi (i + N n))),
          gflow t = ((H (phi (i + N n))).backwardSurvivorIncomingMetric first (last (phi (i + N n))) hle
            (G (phi (i + N n))) (L (phi (i + N n))) t).restrictOpen
              ((H (phi (i + N n))).backwardSurvivorIncomingFootprint first (last (phi (i + N n))) hle
                (G (phi (i + N n))) (riemannianClosedBallOf
                  (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n))))) ∧
        gflow (s (phi (i + N n))) = localPullMetric (L (phi (i + N n))).metric
          ((H (phi (i + N n))).backwardSurvivorIncomingFootprintMap first (last (phi (i + N n))) hle
            (G (phi (i + N n))) (riemannianClosedBallOf
              (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n))))
          ((H (phi (i + N n))).backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (last (phi (i + N n))) hle
            (G (phi (i + N n))) (riemannianClosedBallOf
              (scaleMetric (Q (phi (i + N n))) (zero_lt_one.trans_le (hQ (phi (i + N n)))) (L (phi (i + N n))).metric) (x (phi (i + N n))) ((R n) + (r n)))) ∧
        ∀ m : ℕ, ∀ t ∈ Icc (-((θ n) / 2)) 0, ∀ z : (V n),
          CurvatureOperator.Derivatives.curvDerivNorm m ((S n i).metric t) z ≤ (B n) m ) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ g : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (V n),
        (∀ n, g n 0 = P.metric.restrictOpen (V n)) ∧
        (∀ n, IsSolutionOn ({ metric := g n } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V n)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ n / 4)) 0 (by linarith [hθ n]))) ∧
        (∀ n, ∀ K : Set (V n), IsCompact K → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
          ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(θ n / 4)) 0,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K k ((S n (ψ i - N n)).metric t)
              (g n t) (P.metric.restrictOpen (V n)) < ε) ∧
        ∀ n m t, t ∈ Icc (-(θ n / 4)) 0 → t ∈ Icc (-(θ m / 4)) 0 →
          (g n t).restrictOpenOfSubset (inf_le_left : V n ⊓ V m ≤ V n) =
            (g m t).restrictOpenOfSubset (inf_le_right : V n ⊓ V m ≤ V m) := by
  classical
  have hupper : ∀ K : Set P.M, IsCompact K → ∀ C : ℝ, 1 < C → ∀ᶠ i in atTop,
      ∀ z ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
        (scaleMetric (Q (phi i)) (zero_lt_one.trans_le (hQ (phi i))) (L (phi i)).metric).inner (F.map i z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map i) z v) ≤ C ^ 2 * P.metric.inner z v v := by
    intro K hK C hC
    have hconv : Convergence.metricSourceConvergesOn F (CanonicalMetricCompactness.canonicalSourceData F) K 0 := by
      have heq : Mconv.domain = CanonicalMetricCompactness.canonicalSourceData F := funext hcanonical
      rw [← heq]
      exact Mconv.converges K hK 0
    filter_upwards [Convergence.pointed_metric_eventually_quadratic_bounds hK hconv
      (by nlinarith : 0 < C ^ 2 - 1)] with i hi
    intro z hz v
    simpa only [add_sub_cancel] using (hi.2 z hz v).2
  have rows (n : ℕ) := exists_eventually_historical_solution_with_curvature_bounds_of_pointed_convergence
    H last G x L hinit q Q hq hqQ hQ F hrho hradial hcompact hupper Phi hPhi
    hderiv hfinal hpinch hpinchFinal hbuffer (V n) (hV n)
  choose R r A θ hθ B hR hr hRr hA hbudget hB hevent using rows
  choose N hN using fun n => eventually_atTop.mp (hevent n)
  have hrow (n : ℕ) (i : {k : ℕ // N n ≤ k}) := hN n i.val i.property
  choose first hle Ψ hΨ hFv gflow rowS hsource hK hscalar htrace hstart hinj hmap hS hzero hmetric
    hslabs hlast hterminal hcurv using hrow
  let S (n i : ℕ) := rowS n ⟨i + N n, Nat.le_add_left _ _⟩
  refine ⟨R, r, A, θ, hθ, B, N, S,
    (fun n => ⟨hR n, hr n, hRr n, hA n, hbudget n, hB n⟩), ?_, ?_⟩
  · intro n i
    let j : {k : ℕ // N n ≤ k} := ⟨i + N n, Nat.le_add_left _ _⟩
    exact ⟨first n j, hle n j, Ψ n j, hΨ n j, hFv n j, gflow n j,
      hsource n j, hK n j, hscalar n j, htrace n j, hstart n j, hinj n j,
      hmap n j, hS n j, hzero n j, hmetric n j, hslabs n j, hlast n j,
      hterminal n j, hcurv n j⟩
  · have hcompat : ∀ n m t, t ∈ Icc (-(θ n / 4)) 0 → t ∈ Icc (-(θ m / 4)) 0 →
        (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
          (inf_le_left : V n ⊓ V m ≤ V n)) =ᶠ[atTop]
        (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
          (inf_le_right : V n ⊓ V m ≤ V m)) := by
      intro n m t htn htm
      filter_upwards [eventually_ge_atTop (N n), eventually_ge_atTop (N m)] with i hin him
      have ein : (⟨i - N n + N n, Nat.le_add_left (N n) (i - N n)⟩ : {k : ℕ // N n ≤ k}) =
          ⟨i, hin⟩ := Subtype.ext (Nat.sub_add_cancel hin)
      have eim : (⟨i - N m + N m, Nat.le_add_left (N m) (i - N m)⟩ : {k : ℕ // N m ≤ k}) =
          ⟨i, him⟩ := Subtype.ext (Nat.sub_add_cancel him)
      change ((rowS n ⟨i - N n + N n, Nat.le_add_left _ _⟩).metric t).restrictOpenOfSubset
          (inf_le_left : V n ⊓ V m ≤ V n) =
        ((rowS m ⟨i - N m + N m, Nat.le_add_left _ _⟩).metric t).restrictOpenOfSubset
          (inf_le_right : V n ⊓ V m ≤ V m)
      rw [ein, eim, hmetric n ⟨i, hin⟩ t, hmetric m ⟨i, him⟩ t]
      have hclockn : (H (phi i)).time (first n ⟨i, hin⟩) ≤ s (phi i) + t / Q (phi i) := by
        have ht : -(θ n) ≤ t := by linarith only [htn.1, hθ n]
        have hh := div_le_div_of_nonneg_right ht (zero_lt_one.trans_le (hQ (phi i))).le
        rw [neg_div] at hh
        linarith only [hh, hstart n ⟨i, hin⟩]
      have hclockm : (H (phi i)).time (first m ⟨i, him⟩) ≤ s (phi i) + t / Q (phi i) := by
        have ht : -(θ m) ≤ t := by linarith only [htm.1, hθ m]
        have hh := div_le_div_of_nonneg_right ht (zero_lt_one.trans_le (hQ (phi i))).le
        rw [neg_div] at hh
        linarith only [hh, hstart m ⟨i, him⟩]
      apply historical_scaled_localPullback_overlap_of_terminal_map_eq (G (phi i))
        _ _ (inf_le_left : V n ⊓ V m ≤ V n) (inf_le_right : V n ⊓ V m ≤ V m)
        (Ψ n ⟨i, hin⟩) (Ψ m ⟨i, him⟩) (hΨ n ⟨i, hin⟩) (hΨ m ⟨i, him⟩)
        (by
          funext z
          have hn := congrFun (hmap n ⟨i, hin⟩)
            (TopologicalSpace.Opens.inclusion (inf_le_left : V n ⊓ V m ≤ V n) z)
          have hm := congrFun (hmap m ⟨i, him⟩)
            (TopologicalSpace.Opens.inclusion (inf_le_right : V n ⊓ V m ≤ V m) z)
          exact hn.trans hm.symm)
        (L (phi i)) (gflow n ⟨i, hin⟩) (gflow m ⟨i, him⟩)
        (hslabs n ⟨i, hin⟩) (hslabs m ⟨i, him⟩) (hlast n ⟨i, hin⟩) (hlast m ⟨i, him⟩)
        (zero_lt_one.trans_le (hQ (phi i))) hclockn hclockm htn.2
    exact DifferentialGeometry.RicciFlow.exists_compatible_solution_limits_of_pointed_terminal_pullbacks F Mconv hcanonical V N
      (fun n i => hsource n ⟨i + N n, Nat.le_add_left _ _⟩) θ hθ S
      (fun n i => hS n ⟨i + N n, Nat.le_add_left _ _⟩)
      (fun n i => hFv n ⟨i + N n, Nat.le_add_left _ _⟩)
      (fun n i => hzero n ⟨i + N n, Nat.le_add_left _ _⟩)
      (fun n m => ⟨B n m, hB n m, Eventually.of_forall
        (fun i t ht z => hcurv n ⟨i + N n, Nat.le_add_left _ _⟩ m t ht z)⟩) hcompat

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
end
