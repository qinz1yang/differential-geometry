module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward

@[expose] public section

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def ExitGuard (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (n : ℕ) (h1 : (Kh n).activeStage (aSeed n) ≤ Fin.last (Kh n).eventCount)
    (h2 : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (Tn n)) (s : ℝ)
    (x : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) : Prop :=
  riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s)
      ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x ≤
    riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) (y n) +
      ENNReal.ofReal (L n / Real.sqrt (R n))

def lastSlabLongDepthAdmission (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
      v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
    ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (Dw / Real.sqrt (R n)),
    ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
      (tr : Surgery.Topology.BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
        hjσ x₁),
    ∀ (h1 : (Kh n).activeStage (aSeed n) ≤ Fin.last (Kh n).eventCount)
      (h2 : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (Tn n))
      (w : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier),
      riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
          ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) w ≤
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) →
      riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
          (tr.point (Fin.last (Kh n).eventCount) le_rfl hjσ) w <
        ENNReal.ofReal (Dd / Real.sqrt (R n)) →
      R n ≤ metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w →
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w
          (Rad / Real.sqrt (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)),
      ∀ s : ℝ, v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤ s →
        s ≤ v → (Kh n).time (Fin.last (Kh n).eventCount) < s →
        EventData.ObservedHistory.ExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n h1 h2
          s x →
        ∀ z : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier,
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) x z <
              ENNReal.ofReal
                (1 / Real.sqrt
                  (C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)) →
            metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) z ≤
              C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w


def hscalW (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) : Prop :=
  ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    (Kh n).activeStage (σ n) = Fin.last (Kh n).eventCount →
    ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (D / Real.sqrt (R n)),
    ∀ s : ℝ, (σ n : ℝ) - T / R n < s → s < σ n →
      (Kh n).time (Fin.last (Kh n).eventCount) < s →
      riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) s)
          ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
            ((Kh n).activeStage_mono (hsT n))) x ≤
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
            ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
              ((Kh n).activeStage_mono (hsT n))) (y n) +
          ENNReal.ofReal (L n / Real.sqrt (R n)) →
      ∀ z : ((Kh n).stageAt (σ n)).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) s) x z <
            ENNReal.ofReal (1 / Real.sqrt (C * R n)) →
          metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) s) z ≤ C * R n


end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
