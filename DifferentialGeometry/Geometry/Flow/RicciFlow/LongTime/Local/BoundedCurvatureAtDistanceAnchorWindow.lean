module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceAnchor
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence

universe u

theorem hscal_of_window_dichotomy :
    ∃ η₃ Cup Lc : ℝ, 0 < η₃ ∧ 0 < Cup ∧ 0 < Lc ∧
    ∀ (Hs : ℕ → ObservedHistory.{u}) (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
      (y : ∀ n, ((Hs n).stageAt (s n)).Carrier) (aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
      (R : ℕ → ℝ), (∀ᶠ n in atTop, 0 < R n) →
    (∀ D T : ℝ, 0 < D → 0 < T → ∃ A QB Dcap D₂ : ℝ, 1 ≤ A ∧ 0 ≤ QB ∧
      Dcap + 1 + (2 * Lc * Real.sqrt (2 * A) + 1) ≤ D₂ ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x ≤ A * R n ∧
        ∃ CWP : ((Hs n).stageAt (s n)).Carrier → Prop,
          (∀ w, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ)
              (x) w <
              ENNReal.ofReal (1 / Real.sqrt (R n)) →
            ¬ CWP w → R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) w →
            ∀ x',
            riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) w x' <
              ENNReal.ofReal ((2 * Real.sqrt A + 1) /
                Real.sqrt (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) w)) →
            metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x' ≤
              QB * metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) w) ∧
          (∀ w, riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ)
              (x) w <
              ENNReal.ofReal (1 / Real.sqrt (R n)) → CWP w →
            ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → ((Hs n).stageAt (s n)).Carrier)
              (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ)) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η₃)) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        metricScalarAt ((Hs n).stageMetric e.castSucc t')
          (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) ≤ A * R n ∧
        ∃ CWP : ((Hs n).stage e.castSucc).Carrier → Prop,
          (∀ w, riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) w <
              ENNReal.ofReal (1 / Real.sqrt (R n)) →
            ¬ CWP w → R n ≤ metricScalarAt ((Hs n).stageMetric e.castSucc t') w →
            ∀ x',
            riemannianEDistOf ((Hs n).stageMetric e.castSucc t') w x' <
              ENNReal.ofReal ((2 * Real.sqrt A + 1) /
                Real.sqrt (metricScalarAt ((Hs n).stageMetric e.castSucc t') w)) →
            metricScalarAt ((Hs n).stageMetric e.castSucc t') x' ≤
              QB * metricScalarAt ((Hs n).stageMetric e.castSucc t') w) ∧
          (∀ w, riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) w <
              ENNReal.ofReal (1 / Real.sqrt (R n)) → CWP w →
            ∃ (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂ → ((Hs n).stage e.castSucc).Carrier)
              (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂),
              Injective Ξ ∧ Ξ z₀ = w ∧ ‖z₀.val‖ < Dcap + 1 ∧
              ∃ (lam : ℝ) (hlam : 0 < lam) (Q : StandardSolution) (τw : ℝ),
                τw ∈ Icc (0 : ℝ) (1 / 2) ∧
                ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂) (m : ℕ), m ≤ 2 →
                  metricDerivNorm m (localPullMetric (scaleMetric lam hlam
                      ((Hs n).stageMetric e.castSucc t')) Ξ hΞ)
                    ((Q.val.metric τw).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂))
                    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D₂)) u < η₃))) →
    ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n) := by
  obtain ⟨η₃, Cup, Lc, hη₃, hCup, hLc, hP3⟩ :=
    exists_scalar_metric_comparison_of_standard_close (1 / 2) (by norm_num) (by norm_num)
  refine ⟨η₃, Cup, Lc, hη₃, hCup, hLc, ?_⟩
  intro Hs s y aSeed R hR hW D T hD hT
  obtain ⟨A, QB, Dcap, D₂, hA, hQB, hD₂, hev⟩ := hW D T hD hT
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨A * (QB + 2 * Cup + 1), by positivity, ?_⟩
  have hsA : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hsL : 0 ≤ Lc * Real.sqrt (2 * A) := mul_nonneg hLc.le (Real.sqrt_nonneg _)
  filter_upwards [hev, hR] with n hn hRn
  refine ⟨fun x hx τ h1 h2 h3 z hz => ?_, fun x hx v hav hvs hv tr e h3 h4 t' h5 h6 h7 z hz => ?_⟩
  · obtain ⟨hcen, CWP, hB3e, hP1⟩ := hn.1 x hx τ h1 h2 h3
    exact LongTime.Local.scalar_le_of_rebase_capWindow_dichotomy _ CWP x (AB := 2 * Real.sqrt A + 1)
      (r := 2 * Lc * Real.sqrt (2 * A) + 1) hRn hA one_pos hQB hCup hLc (by linarith)
      (by linarith) hD₂ hB3e hP1 hP3 z hcen hz
  · obtain ⟨hcen, CWP, hB3e, hP1⟩ := hn.2 x hx v hav hvs hv tr e h3 h4 t' h5 h6 h7
    exact LongTime.Local.scalar_le_of_rebase_capWindow_dichotomy _ CWP _ (AB := 2 * Real.sqrt A + 1)
      (r := 2 * Lc * Real.sqrt (2 * A) + 1) hRn hA one_pos hQB hCup hLc (by linarith)
      (by linarith) hD₂ hB3e hP1 hP3 z hcen hz

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
