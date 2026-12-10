module

public import DifferentialGeometry.Geometry.Comparison.Volume.ScaledVolumeLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarWindowMonotonicity
public import DifferentialGeometry.Geometry.Curvature.WeightedRadialSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedVolumeTransfer
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BlowupTracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceStart

public section

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison.Volume

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature.DimensionThree
  (metricRicciAt_le_of_sectionalBoundedBelowAt)


universe u

theorem ric_of_scal_R (H : EventData.ObservedHistory.{u}) {a t : Icc (0 : ℝ) H.horizon}
    (hat : a ≤ t) {p : (H.stageAt t).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    {r0 Λ C ρ R0 : ℝ} (hΛ : 0 ≤ Λ)
    (hΛC : (Λ / 2 + (r0 ^ 2)⁻¹) * ((t : ℝ) - a) ≤ C) (hR0ρ : R0 ≤ ρ)
    (hsec : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) z (-(r0 ^ 2)⁻¹))
    (hscal : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (a : ℝ) < v →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
          ENNReal.ofReal R0 →
        metricScalarAt (H.stageMetric (H.activeStage v) v) z ≤ Λ) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (a : ℝ) < v →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
          ENNReal.ofReal R0 →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          ricciTensor (H.stageMetric (H.activeStage v) v) z w w ≤
            C / ((v : ℝ) - a) * (H.stageMetric (H.activeStage v) v).inner z w w := by
  intro v hav hvt hav' z hz w
  have hs : 0 < (v : ℝ) - a := by linarith
  have hvt' : (v : ℝ) ≤ t := hvt
  have hzρ : z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
      (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ :=
    lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hR0ρ)
  have hRic := metricRicciAt_le_of_sectionalBoundedBelowAt finrank_euclideanSpace_fin
    (hsec v hav hvt z hzρ) w
  rw [metricRicciAt_apply_eq_ricciTensor] at hRic
  have hgw : 0 ≤ (H.stageMetric (H.activeStage v) v).inner z w w :=
    metric_inner_self_nonneg _ z w
  have hR := hscal v hav hvt hav' z hz
  have hk : 0 ≤ Λ / 2 + (r0 ^ 2)⁻¹ := by positivity
  have hcoef : metricScalarAt (H.stageMetric (H.activeStage v) v) z / 2 + (r0 ^ 2)⁻¹ ≤
      C / ((v : ℝ) - a) := by
    rw [le_div_iff₀ hs]
    have h1 : (Λ / 2 + (r0 ^ 2)⁻¹) * ((v : ℝ) - a) ≤ (Λ / 2 + (r0 ^ 2)⁻¹) * ((t : ℝ) - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hk
    have h2 : (metricScalarAt (H.stageMetric (H.activeStage v) v) z / 2 + (r0 ^ 2)⁻¹) *
        ((v : ℝ) - a) ≤ (Λ / 2 + (r0 ^ 2)⁻¹) * ((v : ℝ) - a) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    linarith
  exact hRic.trans (mul_le_mul_of_nonneg_right hcoef hgw)

theorem trace_buffer_R
    (H : EventData.ObservedHistory.{u}) {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {p x q : (H.stageAt t).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
    {r0 Λ C d δ ρ R0 : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 < C) (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hΛC : (Λ / 2 + (r0 ^ 2)⁻¹) * ((t : ℝ) - a) ≤ C) (hR0ρ : R0 ≤ ρ)
    (hpx : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≤ ENNReal.ofReal d)
    (hxq : riemannianEDistOf (H.stageMetric (H.activeStage t) t) x q < ENNReal.ofReal δ)
    (hmargρ : d + δ + 16 * Real.sqrt (C / 3) *
      Real.sqrt ((t : ℝ) - a) < ρ / 2)
    (hmargR0 : d + δ + 16 * Real.sqrt (C / 3) *
      Real.sqrt ((t : ℝ) - a) +
        Real.sqrt (3 * ((t : ℝ) - a) / C) < R0)
    (hEvt : ∀ (i : Fin H.eventCount) (hai : H.activeStage a ≤ i.castSucc)
        (hit : i.succ ≤ H.activeStage t),
      riemannianBallOf (H.initialMetric i.succ)
          (X.point i.succ (hai.trans i.castSucc_lt_succ.le) hit) ρ ⊆
        H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le)
    (hsec : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) z (-(r0 ^ 2)⁻¹))
    (hscal : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (a : ℝ) < v →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
          ENNReal.ofReal R0 →
        metricScalarAt (H.stageMetric (H.activeStage v) v) z ≤ Λ) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        ENNReal.ofReal (d + δ + 16 * Real.sqrt (C / 3) *
          Real.sqrt ((t : ℝ) - a)) := by
  intro v hav hvt
  have hta : (a : ℝ) ≤ t := hat
  have hδ : 0 < δ := by
    have h0 := lt_of_le_of_lt zero_le hxq
    exact ENNReal.ofReal_pos.mp h0
  have hs0 : 0 ≤ 16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - a) := by positivity
  have hpq : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q ≤
      ENNReal.ofReal (d + δ) := by
    calc riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q
        ≤ riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x +
            riemannianEDistOf (H.stageMetric (H.activeStage t) t) x q :=
          riemannianEDistOf_triangle _ p x q
      _ ≤ ENNReal.ofReal d + ENNReal.ofReal δ := add_le_add hpx hxq.le
      _ = ENNReal.ofReal (d + δ) := (ENNReal.ofReal_add hd hδ.le).symm
  have hpqR : (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal ≤ d + δ :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hpq
  have hpqρ : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q <
      ENNReal.ofReal ρ :=
    lt_of_le_of_lt hpq ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith))
  have hRic : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (a : ℝ) < v →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
          ENNReal.ofReal R0 →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          ricciTensor (H.stageMetric (H.activeStage v) v) z w w ≤
            C / ((v : ℝ) - a) * (H.stageMetric (H.activeStage v) v).inner z w w := by
    intro v hav hvt hav' z hz w
    have hs : 0 < (v : ℝ) - a := by linarith
    have hvt' : (v : ℝ) ≤ t := hvt
    have hzρ : z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ :=
      lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hR0ρ)
    have hRic := metricRicciAt_le_of_sectionalBoundedBelowAt finrank_euclideanSpace_fin
      (hsec v hav hvt z hzρ) w
    rw [metricRicciAt_apply_eq_ricciTensor] at hRic
    have hgw : 0 ≤ (H.stageMetric (H.activeStage v) v).inner z w w :=
      metric_inner_self_nonneg _ z w
    have hR := hscal v hav hvt hav' z hz
    have hk : 0 ≤ Λ / 2 + (r0 ^ 2)⁻¹ := by positivity
    have hcoef : metricScalarAt (H.stageMetric (H.activeStage v) v) z / 2 + (r0 ^ 2)⁻¹ ≤
        C / ((v : ℝ) - a) := by
      rw [le_div_iff₀ hs]
      have h1 : (Λ / 2 + (r0 ^ 2)⁻¹) * ((v : ℝ) - a) ≤ (Λ / 2 + (r0 ^ 2)⁻¹) * ((t : ℝ) - a) :=
        mul_le_mul_of_nonneg_left (by linarith) hk
      have h2 : (metricScalarAt (H.stageMetric (H.activeStage v) v) z / 2 + (r0 ^ 2)⁻¹) *
          ((v : ℝ) - a) ≤ (Λ / 2 + (r0 ^ 2)⁻¹) * ((v : ℝ) - a) :=
        mul_le_mul_of_nonneg_right (by linarith) hs.le
      linarith
    exact hRic.trans (mul_le_mul_of_nonneg_right hcoef hgw)
  have hb := dist_trace_boot_R H hat X A (C := C) (ρ := ρ) (R0 := R0) hC hρ hpqρ
    (by linarith) (by linarith) hEvt hRic v hav hvt
  rw [traceEDist_at_stage H X A v hav hvt (H.activeStage v) rfl
    (H.activeStage_mono hav) (H.activeStage_mono hvt)] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ Real.sqrt ((v : ℝ) - a) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (C / 3) := Real.sqrt_nonneg _
  nlinarith

theorem blowup_traced_R (H : EventData.ObservedHistory.{u}) {top a : Icc (0 : ℝ) H.horizon}
    (hat : a ≤ top) {x0 : (H.stageAt top).Carrier}
    (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top) (H.activeStage_mono hat) x0)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hEvt : ∀ (i : Fin H.eventCount) (hai : H.activeStage a ≤ i.castSucc)
        (hit : i.succ ≤ H.activeStage top),
      riemannianBallOf (H.initialMetric i.succ)
          (X.point i.succ (hai.trans i.castSucc_lt_succ.le) hit) r0 ⊆
        H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le)
    (hsec : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹))
    {as ts : Icc (0 : ℝ) H.horizon} (has : a ≤ as) (hast : as ≤ ts) (hts : ts ≤ top)
    {Q T Aa ds R0 : ℝ} (hQ : 0 < Q) (hκQ : (r0 ^ 2)⁻¹ ≤ Q) (hT : 0 < T) (hAa : 0 < Aa)
    (hds : 0 ≤ ds) (hwin : (ts : ℝ) - as = T / Q)
    {y : (H.stageAt ts).Carrier}
    (hy : riemannianEDistOf (H.stageMetric (H.activeStage ts) ts)
      (X.point (H.activeStage ts) (H.activeStage_mono (has.trans hast))
        (H.activeStage_mono hts)) y ≤ ENNReal.ofReal ds)
    (hmarg : ds + (Aa + 16 * T + 1) / Real.sqrt Q < R0) (hR0 : R0 ≤ r0 / 2)
    (hscal : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : as ≤ v) (hvt : v ≤ ts),
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono (has.trans hav))
            (H.activeStage_mono (hvt.trans hts))) z < ENNReal.ofReal R0 →
        metricScalarAt (H.stageMetric (H.activeStage v) v) z ≤ 4 * Q) :
    H.isTracedRegion ts y (Aa / Real.sqrt Q) (T / Q) (8 * Real.sqrt 3 * Q) ∧
    ∀ (a'' : Icc (0 : ℝ) H.horizon) (ha'' : a'' ≤ ts), (a'' : ℝ) = ts - T / Q →
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage ts) ts) y (Aa / Real.sqrt Q),
      ∀ Y : BackwardPointTrace H (H.activeStage a'') (H.activeStage ts)
          (H.activeStage_mono ha'') q,
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a'' ≤ v) (hvt : v ≤ ts),
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v)
          (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (-(r0 ^ 2)⁻¹) := by
  classical
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hT3 : 0 < 3 * T := by positivity
  have hδ : 0 < Aa / Real.sqrt Q := div_pos hAa hsQ
  have herr := boot_error hQ hT
  rw [← hwin] at herr
  have hsq0 : 0 ≤ Real.sqrt (3 * ((ts : ℝ) - as) / (3 * T)) := Real.sqrt_nonneg _
  have hsplit : (Aa + 16 * T + 1) / Real.sqrt Q = Aa / Real.sqrt Q + (16 * T + 1) / Real.sqrt Q := by
    ring
  have hlt : ds + Aa / Real.sqrt Q + 16 * Real.sqrt (3 * T / 3) * Real.sqrt ((ts : ℝ) - as) < R0 := by
    linarith
  have hR0r : R0 < r0 := by linarith
  have hprod : 0 ≤ 16 * Real.sqrt (3 * T / 3) * Real.sqrt ((ts : ℝ) - as) := by positivity
  have hR0pos : 0 < R0 := by linarith
  let Xb := (traceRestrict X (H.activeStage_mono has)
      (H.activeStage_mono (hast.trans hts))).restrictLast (H.activeStage_mono hast)
      (H.activeStage_mono hts)
  have hΛC : (4 * Q / 2 + (r0 ^ 2)⁻¹) * ((ts : ℝ) - as) ≤ 3 * T := by
    rw [hwin]
    have h1 : (4 * Q / 2 + (r0 ^ 2)⁻¹) * (T / Q) ≤ (4 * Q / 2 + Q) * (T / Q) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hT.le hQ.le)
    have h2 : (4 * Q / 2 + Q) * (T / Q) = 3 * T := by field_simp; ring
    linarith
  have hEvtb : ∀ (i : Fin H.eventCount) (hai : H.activeStage as ≤ i.castSucc)
      (hit : i.succ ≤ H.activeStage ts),
      riemannianBallOf (H.initialMetric i.succ)
          (Xb.point i.succ (hai.trans i.castSucc_lt_succ.le) hit) r0 ⊆
        H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le :=
    fun i hai hit => hEvt i ((H.activeStage_mono has).trans hai) (hit.trans (H.activeStage_mono hts))
  have hsecb : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : as ≤ v) (hvt : v ≤ ts),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (Xb.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
        SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) z (-(r0 ^ 2)⁻¹) :=
    fun v' hav' hvt' z hz => hsec v' (has.trans hav') (hvt'.trans hts) z hz
  have hRicb := ric_of_scal_R H hast Xb (r0 := r0) (Λ := 4 * Q) (C := 3 * T) (ρ := r0)
    (R0 := R0) (by positivity) hΛC hR0r.le hsecb (fun v' hav' hvt' _ z hz => hscal v' hav' hvt' z hz)
  have hbuf : ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage ts) ts) y (Aa / Real.sqrt Q),
      ∀ Y : BackwardPointTrace H (H.activeStage as) (H.activeStage ts)
          (H.activeStage_mono hast) q,
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : as ≤ v) (hvt : v ≤ ts),
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono (has.trans hav))
            (H.activeStage_mono (hvt.trans hts)))
          (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) <
          ENNReal.ofReal R0 := by
    intro q hq Y v hav hvt
    have h := trace_buffer_R.{u} H hast Xb Y
      (r0 := r0) (Λ := 4 * Q) (C := 3 * T) (d := ds) (δ := Aa / Real.sqrt Q) (ρ := r0)
      (R0 := R0) (by positivity) hT3 hr0 hds hΛC hR0r.le hy hq (by linarith) (by linarith)
      hEvtb hsecb
      (fun v' hav' hvt' _ z hz => hscal v' hav' hvt' z hz) v hav hvt
    exact lt_of_le_of_lt h ((ENNReal.ofReal_lt_ofReal_iff hR0pos).mpr hlt)
  refine ⟨⟨hδ, div_pos hT hQ, as, hast, by linarith, fun q hq => ?_⟩, ?_⟩
  · have hqs : riemannianEDistOf (H.stageMetric (H.activeStage ts) ts)
        (X.point (H.activeStage ts) (H.activeStage_mono (has.trans hast))
          (H.activeStage_mono hts)) q < ENNReal.ofReal (ds + Aa / Real.sqrt Q) := by
      have htri := riemannianEDistOf_triangle (H.stageMetric (H.activeStage ts) ts)
        (X.point (H.activeStage ts) (H.activeStage_mono (has.trans hast))
          (H.activeStage_mono hts)) y q
      have hq' : riemannianEDistOf (H.stageMetric (H.activeStage ts) ts) y q <
          ENNReal.ofReal (Aa / Real.sqrt Q) := hq
      have hsum : riemannianEDistOf (H.stageMetric (H.activeStage ts) ts)
          (X.point (H.activeStage ts) (H.activeStage_mono (has.trans hast))
            (H.activeStage_mono hts)) y + riemannianEDistOf (H.stageMetric (H.activeStage ts) ts) y q
          < ENNReal.ofReal ds + ENNReal.ofReal (Aa / Real.sqrt Q) :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy) hy hq'
      rw [← ENNReal.ofReal_add hds hδ.le] at hsum
      exact lt_of_le_of_lt htri hsum
    have hqsR : (riemannianEDistOf (H.stageMetric (H.activeStage ts) ts)
        (X.point (H.activeStage ts) (H.activeStage_mono (has.trans hast))
          (H.activeStage_mono hts)) q).toReal ≤ ds + Aa / Real.sqrt Q :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hqs.le
    have hqr0 : riemannianEDistOf (H.stageMetric (H.activeStage ts) ts)
        (X.point (H.activeStage ts) (H.activeStage_mono (has.trans hast))
          (H.activeStage_mono hts)) q < ENNReal.ofReal r0 :=
      hqs.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have hqsR' : (riemannianEDistOf (H.stageMetric (H.activeStage ts) ts)
        ((traceRestrict X (H.activeStage_mono has)
          (H.activeStage_mono (hast.trans hts))).point (H.activeStage ts)
            (H.activeStage_mono hast) (H.activeStage_mono hts)) q).toReal ≤
        ds + Aa / Real.sqrt Q := hqsR
    obtain ⟨A⟩ := trace_start_R H hast Xb (C := 3 * T) (ρ := r0) (R0 := R0) hT3 hr0 hqr0
      (by linarith) (by linarith) hEvtb hRicb
    refine ⟨A, ?_⟩
    apply BackwardPointTrace.isRmBoundedBy_of_active_time
    intro s has' hst'
    have hd := hbuf q hq A s has' hst'
    have hR := hscal s has' hst' _ hd
    have hs := hsec s (has.trans has') (hst'.trans hts) _
      (lt_of_lt_of_le hd (ENNReal.ofReal_le_ofReal hR0r.le))
    refine (DimensionThree.normSq0S_metricRm04At_le_of_sectional_lower_scalar_upper _ _ (by positivity) (by positivity) hs hR).trans ?_
    have h3 : 0 ≤ 2 * Real.sqrt 3 := by positivity
    have hle : 2 * Real.sqrt 3 * (4 * Q / 2 + 2 * (r0 ^ 2)⁻¹) ≤ 8 * Real.sqrt 3 * Q := by
      have := mul_le_mul_of_nonneg_left
        (show 4 * Q / 2 + 2 * (r0 ^ 2)⁻¹ ≤ 4 * Q by linarith) h3
      linarith
    exact pow_le_pow_left₀ (mul_nonneg h3 (by positivity)) hle 2
  · intro a'' ha'' heq q hq Y v hav hvt
    have hEq : a'' = as := Subtype.ext (by rw [heq]; linarith)
    subst hEq
    have hd := hbuf q hq Y v hav hvt
    exact hsec v (has.trans hav) (hvt.trans hts) _
      (lt_of_lt_of_le hd (ENNReal.ofReal_le_ofReal hR0r.le))

end


universe u

private theorem kl82_datum_margin_R_O78 (N r0 Q ds Aa T : ℝ)
    (hr0 : 0 < r0) (hQ : 0 < Q)
    (hds7 : ds < 7 * r0 / 16) (hNA : 8192 * (Aa + 16 * T + 1) ^ 2 < N)
    (hs2 : N * (r0 ^ 2)⁻¹ * (r0 / 16) ^ 2 / 2 < Q * (7 * r0 / 16 - ds) ^ 2) :
    ds + (Aa + 16 * T + 1) / Real.sqrt Q < ds + (7 * r0 / 16 - ds) / 4 := by
  have hℓ : 0 < 7 * r0 / 16 - ds := sub_pos.mpr hds7
  have he : N * (r0 ^ 2)⁻¹ * (r0 / 16) ^ 2 / 2 = N / 512 := by
    field_simp; ring
  rw [he] at hs2
  have hsq : (4 * (Aa + 16 * T + 1)) ^ 2 < (Real.sqrt Q * (7 * r0 / 16 - ds)) ^ 2 := by
    have he2 : (Real.sqrt Q * (7 * r0 / 16 - ds)) ^ 2 = Q * (7 * r0 / 16 - ds) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
    rw [he2]; nlinarith only [hNA, hs2]
  have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have : (Aa + 16 * T + 1) / Real.sqrt Q < (7 * r0 / 16 - ds) / 4 := by
    rw [div_lt_div_iff₀ hsQ (by norm_num)]; linarith only [hlt]
  simpa only [add_comm] using (add_lt_add_left this ds)

private theorem kl82_datum_scaled_radius_R_O78 (N r0 Q D : ℝ)
    (hr0 : 0 < r0) (hQ : 0 < Q) (hD : 0 < D)
    (hND : 1024 * D ^ 2 ≤ N) (hNQ : N ≤ Q * r0 ^ 2) :
    D / Real.sqrt Q ≤ r0 / 32 := by
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  rw [div_le_iff₀ hsQ]
  have he : (r0 / 32 * Real.sqrt Q * 32) ^ 2 = Q * r0 ^ 2 := by
    rw [show r0 / 32 * Real.sqrt Q * 32 = r0 * Real.sqrt Q by ring, mul_pow,
      Real.sq_sqrt hQ.le]
    ring
  have h1 : (32 * D) ^ 2 ≤ (r0 / 32 * Real.sqrt Q * 32) ^ 2 := by
    rw [he, show (32 * D) ^ 2 = 1024 * D ^ 2 by ring]
    linarith only [hND, hNQ]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by linarith only [hD] : (0 : ℝ) ≤ 32 * D),
    Real.sqrt_sq (mul_nonneg (mul_nonneg (by linarith only [hr0]) (Real.sqrt_nonneg Q))
      (by norm_num) : (0 : ℝ) ≤ r0 / 32 * Real.sqrt Q * 32)] at h2
  linarith only [h2]

theorem blowup_datum_R (N : ℝ) (hN : 1 ≤ N) :
    ∃ τw : ℝ, 0 < τw ∧ τw ≤ 1 ∧
      ∀ (w : ℝ) (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon)
        (x0 : (H.stageAt top).Carrier) (r0 τ K : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
        (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
          (H.activeStage_mono hat) x0),
        0 < w → 0 < r0 → 0 < τ → τ ≤ τw → (a : ℝ) = top - τ * r0 ^ 2 →
        (∀ (i : Fin H.eventCount) (hai : H.activeStage a ≤ i.castSucc)
            (hit : i.succ ≤ H.activeStage top),
          riemannianBallOf (H.initialMetric i.succ)
              (X.point i.succ (hai.trans i.castSucc_lt_succ.le) hit) r0 ⊆
            H.backwardSurvivorDomain i.castSucc i.succ i.castSucc_lt_succ.le) →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
            metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤ K) →
        (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
            SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
        (∃ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top), (a : ℝ) < v ∧
          ∃ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
              (3 * r0 / 8),
            N * (r0 ^ 2)⁻¹ + N * ((v : ℝ) - a)⁻¹ <
              metricScalarAt (H.stageMetric (H.activeStage v) v) q) →
        ∃ (ts : Icc (0 : ℝ) H.horizon) (y : (H.stageAt ts).Carrier) (Q : ℝ), 0 < Q ∧
          metricScalarAt (H.stageMetric (H.activeStage ts) ts) y = Q ∧ N ≤ Q * r0 ^ 2 ∧
          (∀ Aa T : ℝ, 0 < Aa → 0 < T → 8192 * (Aa + 16 * T + 1) ^ 2 < N → 2 * T ≤ N →
            H.isTracedRegion ts y (Aa / Real.sqrt Q) (T / Q) (8 * Real.sqrt 3 * Q) ∧
            ∀ (a'' : Icc (0 : ℝ) H.horizon) (ha'' : a'' ≤ ts), (a'' : ℝ) = ts - T / Q →
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage ts) ts) y (Aa / Real.sqrt Q),
              ∀ Y : BackwardPointTrace H (H.activeStage a'') (H.activeStage ts)
                  (H.activeStage_mono ha'') q,
              ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a'' ≤ v) (hvt : v ≤ ts),
                SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v)
                  (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
                  (-(r0 ^ 2)⁻¹)) ∧
          ∀ (D : ℝ) (hQ : 0 < Q), 0 < D → 1024 * D ^ 2 ≤ N →
            ∀ x ∈ riemannianClosedBallOf
                (scaleMetric Q hQ (H.stageMetric (H.activeStage ts) ts)) y D,
            ∀ s : ℝ, 0 < s → s ≤ D →
              ENNReal.ofReal (w / 10 * (2 / 17) ^ 3 / Real.exp (25 / 16) * s ^ 3) ≤
                Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt ts).Carrier
                  (scaleMetric Q hQ (H.stageMetric (H.activeStage ts) ts))
                  (riemannianBallOf (scaleMetric Q hQ (H.stageMetric (H.activeStage ts) ts)) x s) := by
  classical
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  obtain ⟨τw, hτw, hτw1, hV⟩ :=
    selected_volume_R.{u} N N hN0.le hN0.le
  refine ⟨τw, hτw, hτw1, ?_⟩
  intro w H top x0 r0 τ K a hat X hw hr0 hτ hττ ha hEvt hRfin hsec hvol hbad
  have hκ : 0 < (r0 ^ 2)⁻¹ := by positivity
  set Rmax : ℝ := max K 1 with hRmax
  have hRmax0 : 0 < Rmax := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hRle : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
        metricScalarAt (H.stageMetric (H.activeStage v) v) z ≤ Rmax := by
    intro v hav hvt z hz
    exact (hRfin v hav hvt z hz).trans (le_max_left _ _)
  let good : ℝ → Prop := fun s => ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
    s < (v : ℝ) → ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
        (3 * r0 / 8),
      metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤ N * (r0 ^ 2)⁻¹ + N * ((v : ℝ) - s)⁻¹
  have hη : 0 < N / (2 * Rmax) := by positivity
  obtain ⟨a', ha'a, ha'top, hbad', hgood⟩ := DifferentialGeometry.Analysis.ParameterSelection.exists_bad_start_of_monotone (good := good) hη
    (show (a : ℝ) ≤ top from hat)
    (fun s s' hss hs => window_claim_mono H top a hat X hN0.le hss hs)
    (fun v _ hvt hlt => absurd hvt (not_le.mpr hlt))
    (fun hg => by
      obtain ⟨v, hav, hvt, hav', q, hq, hlt⟩ := hbad
      exact absurd (hg v hav hvt hav' q hq) (not_le.mpr hlt))
  simp only [good, not_forall, not_le, exists_prop] at hbad'
  obtain ⟨v0, hav0, hvt0, hv0, q0, hq0, hlt0⟩ := hbad'
  let P := Σ v : Icc (0 : ℝ) H.horizon, (H.stageAt v).Carrier
  let ed : P → ℝ≥0∞ := fun p => if h : a ≤ p.1 ∧ p.1 ≤ top then
    riemannianEDistOf (H.stageMetric (H.activeStage p.1) p.1)
      (X.point (H.activeStage p.1) (H.activeStage_mono h.1) (H.activeStage_mono h.2)) p.2 else ⊤
  let TT : Set P := {p | a' < (p.1 : ℝ) ∧ a ≤ p.1 ∧ p.1 ≤ top ∧ ed p < ENNReal.ofReal (7 * r0 / 16)}
  let T0 : Set P := {p | a' < (p.1 : ℝ) ∧ a ≤ p.1 ∧ p.1 ≤ top ∧ ed p < ENNReal.ofReal (3 * r0 / 8)}
  let tm : P → ℝ := fun p => p.1
  let RR : P → ℝ := fun p => metricScalarAt (H.stageMetric (H.activeStage p.1) p.1) p.2
  let dd : P → ℝ := fun p => (ed p).toReal
  have hed : ∀ (p : P) (h1 : a ≤ p.1) (h2 : p.1 ≤ top), ed p = riemannianEDistOf
      (H.stageMetric (H.activeStage p.1) p.1)
      (X.point (H.activeStage p.1) (H.activeStage_mono h1) (H.activeStage_mono h2)) p.2 :=
    fun p h1 h2 => by simp only [ed, h1, h2, and_self, dite_true]
  have h716 : ENNReal.ofReal (7 * r0 / 16) ≤ ENNReal.ofReal r0 :=
    ENNReal.ofReal_le_ofReal (by linarith only [hr0])
  have hTT : ∀ p ∈ TT, a' < tm p ∧ 0 ≤ dd p ∧ dd p < 7 * r0 / 16 :=
    fun p hp => ⟨hp.1, ENNReal.toReal_nonneg, ENNReal.toReal_lt_of_lt_ofReal hp.2.2.2⟩
  have hsel := DifferentialGeometry.Geometry.Curvature.exists_time_weighted_radial_selection TT T0 tm RR dd (a := a') (κ := (r0 ^ 2)⁻¹) (C := N) (B := N)
    (r := 7 * r0 / 16) (m := r0 / 16) hκ hN0 hN0 (by positivity)
    (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith only [hr0]))⟩) hTT
    (fun p hp => by
      have := ENNReal.toReal_lt_of_lt_ofReal hp.2.2.2
      change dd p + r0 / 16 ≤ 7 * r0 / 16
      linarith only [this])
    ⟨Rmax, by
      rintro _ ⟨p, hp, rfl⟩
      exact hRle p.1 hp.2.1 hp.2.2.1 p.2 (by
        have := hp.2.2.2; rw [hed p hp.2.1 hp.2.2.1] at this; exact this.trans_le h716)⟩
    ⟨⟨v0, q0⟩, ⟨hv0, hav0, hvt0, by rw [hed _ hav0 hvt0]; exact hq0⟩, by
      change N * (r0 ^ 2)⁻¹ + N / ((v0 : ℝ) - a') < RR ⟨v0, q0⟩
      rw [div_eq_mul_inv]; exact hlt0⟩
  obtain ⟨x, hxT, hs1, hs2, -, hs4⟩ := hsel
  have hxa1 : a ≤ x.1 := hxT.2.1
  have hxt1 : x.1 ≤ top := hxT.2.2.1
  have hxe : ed x < ENNReal.ofReal (7 * r0 / 16) := hxT.2.2.2
  set Q : ℝ := RR x with hQdef
  set ds : ℝ := dd x with hdsdef
  have hxa : a' < (x.1 : ℝ) := hxT.1
  have hds0 : 0 ≤ ds := ENNReal.toReal_nonneg
  have hds7 : ds < 7 * r0 / 16 := (hTT x hxT).2.2
  have htpos : 0 < (x.1 : ℝ) - a' := sub_pos.mpr hxa
  have hNdiv : 0 < N / ((x.1 : ℝ) - a') := div_pos hN0 htpos
  have hQ : 0 < Q := by
    have : 0 < N * (r0 ^ 2)⁻¹ := by positivity
    change N * (r0 ^ 2)⁻¹ + N / ((x.1 : ℝ) - a') < Q at hs1
    exact lt_trans (add_pos this hNdiv) hs1
  have hNQ : N ≤ Q * r0 ^ 2 := by
    have h1 : N * (r0 ^ 2)⁻¹ < Q := by
      change N * (r0 ^ 2)⁻¹ + N / ((x.1 : ℝ) - a') < Q at hs1
      linarith only [hs1, hNdiv]
    have hr2 : 0 < r0 ^ 2 := by positivity
    have := (mul_lt_mul_of_pos_right h1 hr2)
    rw [mul_assoc, inv_mul_cancel₀ hr2.ne', mul_one] at this
    exact this.le
  have hκQ : (r0 ^ 2)⁻¹ ≤ Q := by
    have hr2 : 0 < r0 ^ 2 := by positivity
    rw [inv_le_iff_one_le_mul₀ hr2, mul_comm]
    simpa only [mul_comm] using (hN.trans hNQ)
  have hgap : N / Q < (x.1 : ℝ) - a' := by
    change N * (r0 ^ 2)⁻¹ + N / ((x.1 : ℝ) - a') < Q at hs1
    have h1 : N / ((x.1 : ℝ) - a') < Q := by
      have : 0 < N * (r0 ^ 2)⁻¹ := by positivity
      linarith only [this, hs1]
    rw [div_lt_iff₀ htpos] at h1
    rw [div_lt_iff₀ hQ]; linarith only [h1]
  have hQRmax : Q ≤ Rmax := hRle x.1 hxa1 hxt1 x.2 (by
    have := hxe; rw [hed x hxa1 hxt1] at this; exact this.trans_le h716)
  have hgoodx : good x.1 := by
    apply hgood
    have : N / (2 * Rmax) ≤ N / Q := by
      apply div_le_div_of_nonneg_left hN0.le hQ; linarith only [hQRmax, hRmax0]
    linarith only [this, hgap]
  have hyX : riemannianEDistOf (H.stageMetric (H.activeStage x.1) x.1)
      (X.point (H.activeStage x.1) (H.activeStage_mono hxa1) (H.activeStage_mono hxt1))
      x.2 < ENNReal.ofReal (7 * r0 / 16) := by
    have := hxe; rwa [hed x hxa1 hxt1] at this
  have hyds : riemannianEDistOf (H.stageMetric (H.activeStage x.1) x.1)
      (X.point (H.activeStage x.1) (H.activeStage_mono hxa1) (H.activeStage_mono hxt1))
      x.2 ≤ ENNReal.ofReal ds := by
    have hdsE : ds = (riemannianEDistOf (H.stageMetric (H.activeStage x.1) x.1)
        (X.point (H.activeStage x.1) (H.activeStage_mono hxa1) (H.activeStage_mono hxt1))
        x.2).toReal := by
      rw [hdsdef]; exact congrArg ENNReal.toReal (hed x hxa1 hxt1)
    rw [hdsE, ENNReal.ofReal_toReal (ne_top_of_lt hyX)]
  refine ⟨x.1, x.2, Q, hQ, rfl, hNQ, ?_, ?_⟩
  · intro Aa T hAa hT hNA hNT
    have hTQ : T / Q ≤ N / (2 * Q) := by
      rw [div_le_div_iff₀ hQ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_right hNT hQ.le]
    have hNQ2 : N / (2 * Q) < N / Q := by
      apply div_lt_div_of_pos_left hN0 hQ; linarith only [hQ]
    have has0 : (a' : ℝ) < (x.1 : ℝ) - T / Q := by linarith only [hTQ, hNQ2, hgap]
    have hasa : (a : ℝ) ≤ (x.1 : ℝ) - T / Q := by linarith only [ha'a, has0]
    let as : Icc (0 : ℝ) H.horizon := ⟨(x.1 : ℝ) - T / Q, a.2.1.trans hasa,
      (by linarith only [div_pos hT hQ, x.1.2.2])⟩
    have has : a ≤ as := hasa
    have hast : as ≤ x.1 := by
      change (x.1 : ℝ) - T / Q ≤ x.1; linarith only [div_pos hT hQ]
    have hℓ : 0 < 7 * r0 / 16 - ds := sub_pos.mpr hds7
    have hmarg : ds + (Aa + 16 * T + 1) / Real.sqrt Q < ds + (7 * r0 / 16 - ds) / 4 :=
      kl82_datum_margin_R_O78 N r0 Q ds Aa T hr0 hQ hds7 hNA hs2
    have hR0 : ds + (7 * r0 / 16 - ds) / 4 ≤ r0 / 2 := by linarith only [hds7, hds0, hr0]
    have hwin : ((x.1 : Icc (0 : ℝ) H.horizon) : ℝ) - (as : ℝ) = T / Q := by
      change (x.1 : ℝ) - ((x.1 : ℝ) - T / Q) = T / Q
      exact sub_sub_cancel _ _
    have hRx : RR x = Q := rfl
    have hscal' : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : as ≤ v) (hvt : v ≤ x.1),
        ∀ z : (H.stageAt v).Carrier,
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (X.point (H.activeStage v) (H.activeStage_mono (has.trans hav))
              (H.activeStage_mono (hvt.trans hxt1))) z <
            ENNReal.ofReal (ds + (7 * r0 / 16 - ds) / 4) →
          metricScalarAt (H.stageMetric (H.activeStage v) v) z ≤ 4 * Q := by
      intro v hav hvt z hz
      have hav' : (x.1 : ℝ) - T / Q ≤ v := hav
      have hR0lt : ds + (7 * r0 / 16 - ds) / 4 < 7 * r0 / 16 := by linarith only [hds7]
      have hedv := hed ⟨v, z⟩ (has.trans hav) (hvt.trans hxt1)
      have hvT : (⟨v, z⟩ : P) ∈ TT := by
        refine ⟨lt_of_lt_of_le has0 hav', has.trans hav, hvt.trans hxt1, ?_⟩
        rw [hedv]
        exact hz.trans_le (ENNReal.ofReal_le_ofReal hR0lt.le)
      have htime : tm x - N / (2 * RR x) ≤ tm ⟨v, z⟩ := by
        change (x.1 : ℝ) - N / (2 * Q) ≤ v
        linarith only [hav', hTQ]
      have hdist : dd ⟨v, z⟩ ≤ dd x + (7 * r0 / 16 - dd x) / 4 := by
        change (ed ⟨v, z⟩).toReal ≤ ds + (7 * r0 / 16 - ds) / 4
        rw [hedv]
        exact ENNReal.toReal_le_of_le_ofReal (by linarith only [hds0, hds7]) hz.le
      exact hs4 ⟨v, z⟩ hvT htime hdist
    exact blowup_traced_R H hat X hr0 hEvt hsec has hast hxt1 hQ hκQ hT hAa hds0
      hwin hyds hmarg hR0 hscal'
  · intro D hQ' hD hND x' hx' s hs hsD
    have hvolx := hV H top x0 r0 τ K w a hat X hw hr0 hτ hττ ha hEvt hRfin hsec hvol x.1 hxa1 hxt1
      hgoodx
    have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    have hDQ : D / Real.sqrt Q ≤ r0 / 32 :=
      kl82_datum_scaled_radius_R_O78 N r0 Q D hr0 hQ hD hND hNQ
    refine blowup_volume_of_local (H.stageMetric (H.activeStage x.1) x.1)
      (X.point (H.activeStage x.1) (H.activeStage_mono hxa1) (H.activeStage_mono hxt1))
      x.2 (c := w / 10 * (2 / 17) ^ 3 / Real.exp (25 / 16)) (r1 := 15 * r0 / 32)
      (r2 := 17 * r0 / 32) hQ'
      (hyX.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hDQ])))
      (by linarith only [hDQ, hr0]) (fun z hz ρ hρ hρr => ?_) x' hx' s hs hsD
    have hc : w / 10 * (2 / 17) ^ 3 / Real.exp (25 / 16) * ρ ^ 3 =
        w / 10 * (2 / 17) ^ 3 * ρ ^ 3 / Real.exp (25 / 16) :=
      div_mul_eq_mul_div _ _ _
    rw [hc]
    exact hvolx z hz ρ hρ hρr

end DifferentialGeometry.RicciFlow.LongTime
