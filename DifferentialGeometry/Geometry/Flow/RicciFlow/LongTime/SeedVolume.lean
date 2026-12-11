module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem mem_ball_self (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (y : (H.stageAt t).Carrier) {r : ℝ} (hr : 0 < r) :
    y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y r := by
  change riemannianEDistOf (H.stageMetric (H.activeStage t) t) y y < ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr

theorem eventually_riemannianBall_volume_ge_of_parabolic_rm_control {H : ℕ → ObservedHistory.{u}} {t : ∀ n, Icc (0 : ℝ) (H n).horizon}
    {y : ∀ n, ((H n).stageAt (t n)).Carrier} {R : ℕ → ℝ} {hR : ∀ n, 0 < R n}
    (d : DifferentialGeometry.RicciFlow.LongTime.NoncollapsedCanonicalHypotheses H t y R hR) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hctrl : ∀ᶠ n in atTop,
      (H n).isParabolicallyRmControlledBall (t n) (y n) (r₀ / Real.sqrt (R n))) :
    ∀ᶠ n in atTop,
      ENNReal.ofReal (d.kappa * (r₀ / Real.sqrt (R n)) ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (R n))) := by
  filter_upwards [d.volume_ge 1 r₀ 1 one_pos hr₀ one_pos, hctrl] with n hn hc
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr (hR n)
  have hy := mem_ball_self (H n) (t n) (y n) (div_pos one_pos hsR)
  have h0 : (t n : ℝ) - 1 / R n ≤ t n := sub_le_self _ (div_pos one_pos (hR n)).le
  have hc' : (H n).isParabolicallyRmControlledBall (t n) (y n)
      (r₀ / Real.sqrt (R n)) := hc
  have h := hn (y n) hy (t n) le_rfl h0
    (Surgery.Topology.BackwardPointTrace.singleton (H n) ((H n).activeStage (t n)) (y n)) r₀ hr₀ le_rfl hc'
  have hr : r₀ = Real.sqrt (R n) * (r₀ / Real.sqrt (R n)) := (mul_div_cancel₀ _ hsR.ne').symm
  rw [hr] at h
  have hfin : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  exact (DifferentialGeometry.Geometry.Metric.Scaling.le_ballVolume_scaleMetric_iff hfin (R n) (hR n)).1 h

theorem hseed_of_tracedKappa {Hs : ℕ → ObservedHistory.{u}}
    {ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon} {ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier}
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) {κ : ℝ} (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hctrl : ∀ᶠ n in atTop,
      (Hs n).isParabolicallyRmControlledBall (ts n) (ys n) (r₀ / Real.sqrt (R n))) :
    ∀ᶠ n in atTop,
      ENNReal.ofReal (κ * (r₀ / Real.sqrt (R n)) ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
          ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
          (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (r₀ / Real.sqrt (R n))) := by
  filter_upwards [hkappa 1 1 one_pos one_pos, hctrl, hradii.eventually_ge_atTop r₀]
    with n hn hc hρ
  have hsR : 0 < Real.sqrt (R n) := Real.sqrt_pos.mpr (hR n)
  have hy := mem_ball_self (Hs n) (ts n) (ys n) (div_pos one_pos hsR)
  have h0 : (ts n : ℝ) - 1 / R n ≤ ts n := sub_le_self _ (div_pos one_pos (hR n)).le
  have hρ' : r₀ / Real.sqrt (R n) ≤ ρnc n := (div_le_iff₀ hsR).mpr hρ
  have hc' : (Hs n).isParabolicallyRmControlledBall (ts n) (ys n)
      (r₀ / Real.sqrt (R n)) := hc
  exact hn (ys n) hy (ts n) le_rfl h0
    (Surgery.Topology.BackwardPointTrace.singleton (Hs n) ((Hs n).activeStage (ts n)) (ys n))
    (r₀ / Real.sqrt (R n)) (div_pos hr₀ hsR) hρ' hc'



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
