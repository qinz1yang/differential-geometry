module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.LineFromSeparatingSet

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Comparison.Distance
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_line_of_scaled_pointed_limit_of_separating_set
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (R n) (hR n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∀ {f : ℕ → ℕ}, StrictMono f → ∀ {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
      (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F),
      (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) →
      MetricComplete P → ConnectedSpace P.M →
    ∀ (S V W : ∀ n, Set ((H n).stageAt (t n)).Carrier), (∀ n, IsOpen (V n)) →
      (∀ n, IsOpen (W n)) → (∀ n, Disjoint (V n) (W n)) → ∀ {B : ℝ}, 0 ≤ B →
    (∀ n, ∀ z ∈ S n,
      riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) z ≤
        ENNReal.ofReal (B / Real.sqrt (R n))) →
    (∀ A : ℝ, B < A → ∀ᶠ n in atTop,
      riemannianClosedBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (3 * A / Real.sqrt (R n)) \ S n ⊆ V n ∪ W n ∧
      ∃ p ∈ V n, ∃ q ∈ W n,
        ENNReal.ofReal (A / Real.sqrt (R n)) ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) p ∧
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) p <
          ENNReal.ofReal (3 * A / Real.sqrt (R n)) ∧
        ENNReal.ofReal (A / Real.sqrt (R n)) ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) q ∧
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) q <
          ENNReal.ofReal (3 * A / Real.sqrt (R n))) →
    ∃ line : ℝ → P.M, ∀ a b : ℝ,
      riemannianEDistOf P.metric (line a) (line b) = ENNReal.ofReal |a - b| := by
  intro X f hf P F C hcan hPc hconn S V W hV hW hVW B hB hS hpoints
  let g : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier :=
    fun n => (H n).stageMetric ((H n).activeStage (t n)) (t n)
  have hsq : ∀ n, 0 < Real.sqrt (R n) := fun n => Real.sqrt_pos.mpr (hR n)
  have hscaled : ∀ n (z : ((H n).stageAt (t n)).Carrier),
      riemannianEDistOf (scaleMetric (R n) (hR n) (g n)) (y n) z =
        ENNReal.ofReal (Real.sqrt (R n)) * riemannianEDistOf (g n) (y n) z := fun n z =>
    edistOf_scale (R n) (hR n) (g n) (y n) z
  have hmulA : ∀ n (a : ℝ), ENNReal.ofReal (Real.sqrt (R n)) *
      ENNReal.ofReal (a / Real.sqrt (R n)) = ENNReal.ofReal a := by
    intro n a
    rw [← ENNReal.ofReal_mul (hsq n).le, mul_div_cancel₀ _ (hsq n).ne']
  have href : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcan]
    rfl
  refine exists_pointed_metric_line_of_separating_sets
    (subseq := f) (Phi := F) X P C href hPc hconn
    (S := fun n => S (f n)) (V := fun n => V (f n)) (W := fun n => W (f n))
    (fun n => hV (f n)) (fun n => hW (f n)) (fun n => hVW (f n)) hB ?_ ?_ ?_
  · intro n z hz
    change riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) z ≤ _
    rw [hscaled (f n), ← hmulA (f n) B]
    gcongr
    exact hS (f n) z hz
  · intro n A hA
    change IsCompact {z | riemannianEDistOf (X.obj (f n)).metric (y (f n)) z ≤
      ENNReal.ofReal (3 * A + 1)}
    exact (isClosed_le (continuous_riemannianEDist (X.obj (f n)).metric (y (f n)))
      continuous_const).isCompact
  · intro A hA
    filter_upwards [hf.tendsto_atTop.eventually (hpoints A hA)] with n hn
    obtain ⟨hcov, p, hpV, q, hqW, hpa, hpc, hqa, hqc⟩ := hn
    have hball : riemannianClosedBallOf
        (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) (3 * A) =
        riemannianClosedBallOf (g (f n)) (y (f n))
          (3 * A / Real.sqrt (R (f n))) := by
      rw [← riemannianClosedBallOf_scaleMetric (R (f n)) (hR (f n)) (g (f n))
        (y (f n)) (3 * A / Real.sqrt (R (f n))), mul_div_cancel₀ _ (hsq (f n)).ne']
    refine ⟨?_, p, hpV, q, hqW, ?_, ?_, ?_, ?_⟩
    · rw [hball]
      exact hcov
    · change ENNReal.ofReal A ≤
        riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) p
      rw [hscaled (f n), ← hmulA (f n) A]
      exact mul_le_mul' le_rfl hpa
    · change riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) p <
        ENNReal.ofReal (3 * A)
      rw [hscaled (f n), ← hmulA (f n) (3 * A)]
      exact (ENNReal.mul_lt_mul_iff_right
        (ENNReal.ofReal_ne_zero_iff.mpr (hsq (f n))) ENNReal.ofReal_ne_top).mpr hpc
    · change ENNReal.ofReal A ≤
        riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) q
      rw [hscaled (f n), ← hmulA (f n) A]
      exact mul_le_mul' le_rfl hqa
    · change riemannianEDistOf (scaleMetric (R (f n)) (hR (f n)) (g (f n))) (y (f n)) q <
        ENNReal.ofReal (3 * A)
      rw [hscaled (f n), ← hmulA (f n) (3 * A)]
      exact (ENNReal.mul_lt_mul_iff_right
        (ENNReal.ofReal_ne_zero_iff.mpr (hsq (f n))) ENNReal.ofReal_ne_top).mpr hqc
end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end
