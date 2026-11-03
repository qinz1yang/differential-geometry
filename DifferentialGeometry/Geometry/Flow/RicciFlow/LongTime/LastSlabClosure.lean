module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LastStageFirstExitDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def ObservedHistory.ExitGuard (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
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

def ObservedHistory.lastSlabLongDepthAdmission (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ Rad σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
      v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
    ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
        (Dw / Real.sqrt (R n)),
    ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
      (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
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
        Topology.ObservedHistory.ExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n h1 h2
          s x →
        ∀ z : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier,
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) x z <
              ENNReal.ofReal
                (1 / Real.sqrt
                  (C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)) →
            metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) z ≤
              C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w

theorem ObservedHistory.last_slab_scalar_bound_of_long_depth_admission (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (hU : ∀ B : ℝ, Topology.ObservedHistory.lastSlabLongDepthAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
        v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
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
            (Rad / Real.sqrt
              (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)),
        ∀ s : ℝ,
          v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤ s →
          s ≤ v → (Kh n).time (Fin.last (Kh n).eventCount) < s →
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s)
              ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) →
          ∀ z : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier,
            riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) x z <
                ENNReal.ofReal
                  (1 / Real.sqrt
                    (C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)) →
              metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) z ≤
                C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
  fun Rad B σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd => hU B Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd

theorem ObservedHistory.last_slab_edist_le_of_uniform_scalar_bound (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (r : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hlate : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x)
    (hscalUF : ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
        v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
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
            (Rad / Real.sqrt
              (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)),
        ∀ s : ℝ,
          v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤ s →
          s ≤ v → (Kh n).time (Fin.last (Kh n).eventCount) < s →
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s)
              ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) →
          ∀ z : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier,
            riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) x z <
                ENNReal.ofReal
                  (1 / Real.sqrt
                    (C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)) →
              metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) s) z ≤
                C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∀ᶠ n in atTop,
      ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
        v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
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
            (Rad / Real.sqrt
              (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)),
        ∀ τ : ℝ,
          v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤ τ →
          τ ≤ v → (Kh n).time (Fin.last (Kh n).eventCount) < τ →
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) τ)
              ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) := by
  intro Rad B σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨C, hC, hev⟩ := hscalUF Rad B σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  have hθ : 0 < max B 0 - σ₁ + 1 := by
    have := le_max_right B 0
    linarith
  filter_upwards [hev, hwin _ hθ, hlate _ hθ,
    hL.eventually_ge_atTop (2 * max Rad 0 +
      16 * Real.sqrt (max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4)))) * max B 0),
    hRr.eventually_ge_atTop
      (2500 * max 1 (2 * Real.sqrt 3 * (C / 2 + max C (2 * Real.exp 4))))]
    with n hn hwn hln hLn hrn
  intro v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx τ hτ hτv hτ1
  have hRn := hR n
  have hQ : 0 < metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
    hRn.trans_le hRw
  have hB : B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤
      max B 0 / R n :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hQ.le).trans
      (div_le_div_of_nonneg_left (le_max_right _ _) hRn hRw)
  have e1 : (max B 0 - σ₁ + 1) / R n = max B 0 / R n - σ₁ / R n + 1 / R n := by ring
  have hR1 : 0 < 1 / R n := by positivity
  have hθR : (σ n : ℝ) - (max B 0 - σ₁ + 1) / R n ≤ τ := by linarith
  have hpos : 0 < (σ n : ℝ) - (max B 0 - σ₁ + 1) / R n := by
    by_contra hneg
    have hle := not_lt.mp hneg
    nlinarith
  have hτ0 : 0 ≤ τ := by linarith
  have hQτ : 1 ≤ metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w * τ :=
    calc (1 : ℝ) ≤ R n * ((σ n : ℝ) - (max B 0 - σ₁ + 1) / R n) := hln
      _ ≤ R n * τ := mul_le_mul_of_nonneg_left hθR hRn.le
      _ ≤ metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w * τ :=
        mul_le_mul_of_nonneg_right hRw hτ0
  have haτ : (aSeed n : ℝ) ≤ τ := hwn.trans hθR
  have hσT : (σ n : ℝ) ≤ Tn n := hsT n
  have hvT : v ≤ (Tn n : ℝ) := by
    have : σ₂ / R n < 0 := div_neg_of_neg_of_pos hσ₂ hRn
    linarith
  by_cases htop : riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
      ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
        ((Kh n).activeStage_mono (hsT n))) (y n) = ⊤
  · rw [htop, top_add]
    exact le_top
  exact (Kh n).seed_trace_edist_le_add_drift_of_firstExit (haT n) (hsmall n) (hclock n) (seedTrace n) ha₀
    (hpin n) h1 h2 w x (ENNReal.ofReal_toReal htop).symm ENNReal.toReal_nonneg hRn hRw hC
    hrn hLn hwseed hx hτ hτv hτ1 hv2 haτ hvT hQτ
    (hn v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx)

theorem ObservedHistory.last_slab_closure_of_long_depth_admission (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (r : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hlate : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((σ n : ℝ) - T / R n))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x)
    (hU : ∀ B : ℝ, Topology.ObservedHistory.lastSlabLongDepthAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B) :
    ∀ Rad B σ₁ σ₂ : ℝ, σ₁ ≤ σ₂ → σ₂ < 0 → ∀ Dw Dd : ℝ, 0 < Dw → 0 < Dd →
      ∀ᶠ n in atTop,
      ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
        v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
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
            (Rad / Real.sqrt
              (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)),
        ∀ τ : ℝ,
          v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤ τ →
          τ ≤ v → (Kh n).time (Fin.last (Kh n).eventCount) < τ →
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) τ)
              ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) :=
  Topology.ObservedHistory.last_slab_edist_le_of_uniform_scalar_bound Kh Tn aSeed σ haT hsT has pT seedTrace y R L hR r
    hL hsmall hclock hRr hwin hlate ha₀ hpin
    (Topology.ObservedHistory.last_slab_scalar_bound_of_long_depth_admission Kh Tn aSeed σ haT hsT has pT seedTrace y R L hU)

theorem ObservedHistory.lastSlabLongDepthAdmission.mono (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    {B B' : ℝ} (hBB : B ≤ B')
    (h : Topology.ObservedHistory.lastSlabLongDepthAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B') :
    Topology.ObservedHistory.lastSlabLongDepthAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B := by
  intro Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  obtain ⟨C, hC, hev⟩ := h Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨C, hC, hev.mono ?_⟩
  intro n hn v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx s hs1 hsv hs3
    hg z hz
  have hQ : 0 < metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
    (hR n).trans_le hRw
  have hle : v - B' / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w ≤
      v - B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
    sub_le_sub_left (div_le_div_of_nonneg_right hBB hQ.le) v
  exact hn v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx s
    (hle.trans hs1) hsv hs3 hg z hz

theorem ObservedHistory.lastSlabLongDepthAdmission.scalar_le_at_top (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop) {B : ℝ} (hB : 0 ≤ B)
    (h : Topology.ObservedHistory.lastSlabLongDepthAdmission Kh Tn aSeed σ haT hsT has pT seedTrace y R L B)
    (Rad σ₁ σ₂ : ℝ) (h12 : σ₁ ≤ σ₂) (hσ₂ : σ₂ < 0) (Dw Dd : ℝ) (hDw : 0 < Dw) (hDd : 0 < Dd) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ (v : ℝ), (Kh n).time (Fin.last (Kh n).eventCount) < v →
        v < (Kh n).horizon → (σ n : ℝ) + σ₁ / R n ≤ v → v ≤ σ n + σ₂ / R n →
      ∀ x₁ ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (Dw / Real.sqrt (R n)),
      ∀ (hjσ : Fin.last (Kh n).eventCount ≤ (Kh n).activeStage (σ n))
        (tr : BackwardPointTrace (Kh n) (Fin.last (Kh n).eventCount) ((Kh n).activeStage (σ n))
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
            (Rad / Real.sqrt
              (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)),
          metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) x ≤
            C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w := by
  obtain ⟨C, hC, hev⟩ := h Rad σ₁ σ₂ h12 hσ₂ Dw Dd hDw hDd
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hL.eventually_ge_atTop (2 * max Rad 0)] with n hn hLn
  intro v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx
  have hRn := hR n
  have hQ : 0 < metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
    hRn.trans_le hRw
  have hsqR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr hRn
  have hsq : Real.sqrt (R n) ≤
      Real.sqrt (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w) :=
    Real.sqrt_le_sqrt hRw
  have hRad : Rad / Real.sqrt
        (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w) ≤
      L n / 2 / Real.sqrt (R n) :=
    calc Rad / Real.sqrt (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)
        ≤ max Rad 0 /
            Real.sqrt (metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max Rad 0 / Real.sqrt (R n) :=
          div_le_div_of_nonneg_left (le_max_right _ _) hsqR hsq
      _ ≤ L n / 2 / Real.sqrt (R n) :=
          div_le_div_of_nonneg_right (by linarith) hsqR.le
  have hL0 : 0 ≤ L n / 2 / Real.sqrt (R n) := by
    have := le_max_right Rad 0
    have : 0 ≤ L n := by linarith
    positivity
  have hguard : Topology.ObservedHistory.ExitGuard Kh Tn aSeed σ haT hsT has pT seedTrace y R L n
      h1 h2 v x := by
    unfold Topology.ObservedHistory.ExitGuard
    calc riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
          ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) x
        ≤ riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v)
            ((seedTrace n).point (Fin.last (Kh n).eventCount) h1 h2) w +
          riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w x :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ (riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 2 / Real.sqrt (R n))) +
          ENNReal.ofReal (L n / 2 / Real.sqrt (R n)) :=
          add_le_add hwseed (hx.le.trans (ENNReal.ofReal_le_ofReal hRad))
      _ = riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) := by
          rw [add_assoc, ← ENNReal.ofReal_add hL0 hL0]
          congr 2
          ring
  have hBQ : 0 ≤ B / metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
    div_nonneg hB hQ.le
  have hCQ : 0 < C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w :=
    mul_pos (lt_of_lt_of_le one_pos hC) hQ
  have hxx : riemannianEDistOf ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) x x <
      ENNReal.ofReal (1 / Real.sqrt
        (C * metricScalarAt ((Kh n).stageMetric (Fin.last (Kh n).eventCount) v) w)) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr hCQ))
  exact hn v hv1 hv2 hvσ1 hvσ2 x₁ hx₁ hjσ tr h1 h2 w hwseed hwnear hRw x hx v
    (by linarith) le_rfl hv1 hguard x hxx

def ObservedHistory.hscalW (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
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

theorem ObservedHistory.anchor_scalar_bound_of_last_slab (Kh : ℕ → ObservedHistory.{u})
    (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ)
    (hσfin : ∀ n, (Kh n).activeStage (σ n) = Fin.last (Kh n).eventCount)
    (h : Topology.ObservedHistory.hscalW Kh Tn aSeed σ haT hsT has pT seedTrace y R L) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ s : ℝ, (σ n : ℝ) - T / R n < s → s < σ n → (Kh n).time ((Kh n).activeStage (σ n)) < s →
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
            metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) s) z ≤ C * R n := by
  intro D T hD hT
  obtain ⟨C, hC, hev⟩ := h D T hD hT
  refine ⟨C, hC, hev.mono ?_⟩
  intro n hn x hx s hs1 hs2 hs3 hg z hz
  have hs3' : (Kh n).time (Fin.last (Kh n).eventCount) < s := by
    rw [← hσfin n]
    exact hs3
  exact hn (hσfin n) x hx s hs1 hs2 hs3' hg z hz

end DifferentialGeometry.RicciFlow.Surgery.Topology
