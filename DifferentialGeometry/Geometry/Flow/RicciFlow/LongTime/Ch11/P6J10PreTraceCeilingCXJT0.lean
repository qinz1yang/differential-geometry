import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J10CeilingODECXJT0
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J10PreTraceCXJT0

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem scalar_le_two_mul_stopped_ceiling_CXJT0 {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T : ℝ}
    (Kh : ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) Kh.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {p : (Kh.stageAt Tn).Carrier}
    (seedTrace : BackwardPointTrace Kh (Kh.activeStage aSeed) (Kh.activeStage Tn)
      (Kh.activeStage_mono haT) p)
    (y : (Kh.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (hR : 0 < R)
    (hgood : ∀ (v : Icc (0 : ℝ) Kh.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (Kh.stageAt v).Carrier,
        riemannianEDistOf (Kh.stageMetric (Kh.activeStage v) v)
            (seedTrace.point (Kh.activeStage v) (Kh.activeStage_mono hav)
              (Kh.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (Kh.stageMetric (Kh.activeStage σ) σ)
              (seedTrace.point (Kh.activeStage σ) (Kh.activeStage_mono has)
                (Kh.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (Kh.stageMetric (Kh.activeStage v) v) z →
        Kh.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hQb : max (max Cball Cg) 1 ≤ Qb) (hstep : 2 * Ctime' * Qb * T ≤ 1)
    {a t : Icc (0 : ℝ) Kh.horizon} (hat : a ≤ t) (htσ : t ≤ σ) (haS : aSeed ≤ a)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) (hdepth : (t : ℝ) - a ≤ T / R)
    {z : (Kh.stageAt t).Carrier}
    (hz : metricScalarAt (Kh.stageMetric (Kh.activeStage t) t) z ≤ Cball * R)
    (A : BackwardPointTrace Kh (Kh.activeStage a) (Kh.activeStage t) (Kh.activeStage_mono hat) z)
    (hstop : ∀ (v : Icc (0 : ℝ) Kh.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      riemannianEDistOf (Kh.stageMetric (Kh.activeStage v) v)
          (seedTrace.point (Kh.activeStage v) (Kh.activeStage_mono (haS.trans hav))
            (Kh.activeStage_mono ((hvt.trans htσ).trans hsT)))
          (A.point (Kh.activeStage v) (Kh.activeStage_mono hav) (Kh.activeStage_mono hvt)) ≤
        riemannianEDistOf (Kh.stageMetric (Kh.activeStage σ) σ)
            (seedTrace.point (Kh.activeStage σ) (Kh.activeStage_mono has)
              (Kh.activeStage_mono hsT)) y +
          ENNReal.ofReal (L / Real.sqrt R)) :
    ∀ (v : Icc (0 : ℝ) Kh.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (Kh.stageMetric (Kh.activeStage v) v)
        (A.point (Kh.activeStage v) (Kh.activeStage_mono hav) (Kh.activeStage_mono hvt)) ≤
        2 * (Qb * R) :=
  BackwardPointTrace.scalar_le_two_mul_ceiling_trace_scaled_CXJT0 hat A hR hQb
    (timeFootprint_of_hgood_stopped_CXJT0 Kh haT hsT has seedTrace y R L hgood hat htσ haS haL A
      hstop) hz hdepth hstep

theorem scalar_le_two_mul_sameSlab_ceiling_CXJT0 {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb : ℝ}
    (Kh : ℕ → ObservedHistory.{u}) (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (p : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (p n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        Cg * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hdistW : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v → (Kh n).activeStage v = (Kh n).activeStage (σ n) →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)))
    (hQb : max (max Cball Cg) 1 ≤ Qb) :
    ∀ D T : ℝ, 0 < D → 0 < T → 2 * Ctime' * Qb * T ≤ 1 → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) x ≤ Cball * R n →
      ∀ (a : Icc (0 : ℝ) (Kh n).horizon) (haσ : a ≤ σ n), (σ n : ℝ) - T / R n ≤ a →
        (Kh n).activeStage a = (Kh n).activeStage (σ n) →
      ∀ A : BackwardPointTrace (Kh n) ((Kh n).activeStage a) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono haσ) x,
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : a ≤ v) (hvt : v ≤ σ n),
        metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (A.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
            ((Kh n).activeStage_mono hvt)) ≤ 2 * (Qb * R n) := by
  intro D T hD hT hstep
  filter_upwards [timeFootprint_sameSlab_of_hdistW_CXJT0 Kh Tn aSeed σ haT hsT has p seedTrace y
    R L hR hL hgood hwin hdistW D T hD hT] with n hn
  intro x hx hxR a haσ hTa hact A
  have hdepth : (σ n : ℝ) - a ≤ T / R n := by linarith
  exact BackwardPointTrace.scalar_le_two_mul_ceiling_trace_scaled_CXJT0 haσ A (hR n) hQb
    (hn x hx a haσ hTa hact A) hxR hdepth hstep

end ObservedHistory

namespace RetainedCoreHistory

theorem scalar_le_two_mul_eventSlabs_maxCeiling_CXJT0 (K : RetainedCoreHistory.{u})
    {Ccap : ℝ≥0} {q Rs Cball Qb : ℝ} {k : Fin (K.eventCount + 1)}
    (hJ9 : K.EventSlabsDerivative Ccap q k) (hRs : 0 < Rs) (hQb : max Cball 1 ≤ Qb)
    {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t) (htk : K.toHistory.activeStage t < k)
    {z : (K.toHistory.stageAt t).Carrier}
    (hz : metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage t) t) z ≤ Cball * Rs)
    (A : BackwardPointTrace K.toHistory (K.toHistory.activeStage a) (K.toHistory.activeStage t)
      (K.toHistory.activeStage_mono hat) z)
    (htime : Ccap * max (Qb * Rs) q * ((t : ℝ) - a) ≤ 1 / 2) :
    ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt)) ≤ 2 * max (Qb * Rs) q := by
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  have hCb : Cball ≤ Qb := (le_max_left _ _).trans hQb
  have hM : 0 < max (Qb * Rs) q := (mul_pos (by linarith) hRs).trans_le (le_max_left _ _)
  refine BackwardPointTrace.scalar_le_two_mul_ceiling_trace_CXJT0 hat A hM (le_max_right _ _)
    (fun v hav hvt => K.timeFootprint_of_eventSlabsDerivative_CXJT0 hJ9 hat A v hav hvt
      ((K.toHistory.activeStage_mono hvt).trans_lt htk))
    (hz.trans ((mul_le_mul_of_nonneg_right hCb hRs.le).trans (le_max_left _ _))) htime

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

end DifferentialGeometry.RicciFlow.LongTime
