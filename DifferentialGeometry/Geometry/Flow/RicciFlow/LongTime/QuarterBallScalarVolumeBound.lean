module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BlowupCoreLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DistanceVolumeTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryDistanceBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QuarterBallBlowupDatum
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QuarterBallScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.QuarterBallTraceAndRicciBounds


public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology





open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature.DimensionThree
  (metricRicciAt_le_of_sectionalBoundedBelowAt)
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

private theorem quarter_ball_scalar_and_volume_of_claim
    (hboot : ∀ (H : EventData.ObservedHistory.{u}) {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
      {p q : (H.stageAt t).Carrier}
      (X : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) p)
      (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) q)
      {C ρ R0 : ℝ}, 0 < C → 0 < ρ →
      riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q < ENNReal.ofReal ρ →
      (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - a) < ρ / 2 →
      (riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal +
        16 * Real.sqrt (C / 3) * Real.sqrt ((t : ℝ) - a) +
          Real.sqrt (3 * ((t : ℝ) - a) / C) < R0 →
      (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
        ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ,
          Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage v)
            (H.activeStage_mono hav) z)) →
      (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t), (a : ℝ) < v →
        ∀ z : (H.stageAt v).Carrier,
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
            ENNReal.ofReal R0 →
          ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
            ricciTensor (H.stageMetric (H.activeStage v) v) z w w ≤
              C / ((v : ℝ) - a) * (H.stageMetric (H.activeStage v) v).inner z w w) →
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
        traceEDist H (hat := hat) X A v hav hvt ≤
          ENNReal.ofReal ((riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal +
            16 * Real.sqrt (C / 3) * (Real.sqrt ((t : ℝ) - a) - Real.sqrt ((v : ℝ) - a))))
    (hclaim : ∀ w : ℝ, 0 < w → ∃ τc C₀ B₀ : ℝ, 0 < τc ∧ 0 ≤ C₀ ∧ 0 ≤ B₀ ∧
          ∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
            (r0 τ K : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
            (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
              (H.activeStage_mono hat) x0) {Phi : ℝ → ℝ},
            DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
            (∀ v : Icc (0 : ℝ) H.horizon, v ≤ top → ∀ x,
              curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
                (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
                (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
            0 < r0 → 0 < τ → τ ≤ τc → (a : ℝ) = top - τ * r0 ^ 2 →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                    (H.activeStage_mono hav) q, A.isRmBoundedBy (hat := hav) K) →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
            ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top), (a : ℝ) < v →
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
              (3 * r0 / 8),
            metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤
              C₀ * (r0 ^ 2)⁻¹ + B₀ * ((v : ℝ) - a)⁻¹) :
    ∀ w : ℝ, 0 < w → ∃ τ₀ K₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < K₀ ∧
          ∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
            (r0 τ K : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
            (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
              (H.activeStage_mono hat) x0) {Phi : ℝ → ℝ},
            DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
            (∀ v : Icc (0 : ℝ) H.horizon, v ≤ top → ∀ x,
              curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
                (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
                (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
            0 < r0 → 0 < τ → τ ≤ τ₀ → (a : ℝ) = top - τ * r0 ^ 2 →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                    (H.activeStage_mono hav) q, A.isRmBoundedBy (hat := hav) K) →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
            ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              (top : ℝ) - 3 / 4 * τ * r0 ^ 2 ≤ v →
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
                  (r0 / 4),
                metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤ K₀ * τ⁻¹ * (r0 ^ 2)⁻¹) ∧
            ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
                (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4) := by
  intro w hw
  obtain ⟨τc, C₀, B₀, hτc, hC₀, hB₀, hcl⟩ := hclaim w hw
  set C' : ℝ := C₀ / 2 + B₀ / 2 + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  obtain ⟨τ₁, hτ₁, -, hVT⟩ := volume_transfer_of_distance.{u} C'
  set τ₂ : ℝ := min (C' / 768) (3 / (65536 * C')) with hτ₂
  have hτ₂pos : 0 < τ₂ := lt_min (by positivity) (by positivity)
  refine ⟨min (min τc τ₁) (min 1 τ₂), C₀ + 4 * B₀ + 1,
    lt_min (lt_min hτc hτ₁) (lt_min one_pos hτ₂pos),
    (min_le_right _ _).trans (min_le_left _ _), by positivity, ?_⟩
  intro H top x0 r0 τ K a hat X Phi hPhi hpinch hr0 hτ hτ0 ha hSF hsec hvol
  have hτc' : τ ≤ τc := hτ0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₁' : τ ≤ τ₁ := hτ0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ1 : τ ≤ 1 := hτ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₂' : τ ≤ τ₂ := hτ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hclv := hcl H top x0 r0 τ K a hat X hPhi hpinch hr0 hτ hτc' ha hSF hsec hvol
  refine ⟨?_, ?_⟩
  · intro v hav hvt hv q hq
    have h1 := quarter_ball_scalar_le_of_scalar_claim H hat X hr0 hτ hτ1 hC₀ hB₀ ha hclv v hav hvt hv q hq
    have h2 : 0 ≤ τ⁻¹ * (r0 ^ 2)⁻¹ := by positivity
    calc metricScalarAt (H.stageMetric (H.activeStage v) v) q
        ≤ (C₀ + 4 * B₀) * τ⁻¹ * (r0 ^ 2)⁻¹ := h1
      _ ≤ (C₀ + 4 * B₀ + 1) * τ⁻¹ * (r0 ^ 2)⁻¹ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)) h2
  · have hsqrt_ta : Real.sqrt ((top : ℝ) - a) = Real.sqrt τ * r0 := by
      rw [ha, show (top : ℝ) - (top - τ * r0 ^ 2) = τ * r0 ^ 2 by ring,
        Real.sqrt_mul hτ.le, Real.sqrt_sq hr0.le]
    have hsqrt_3 : Real.sqrt (3 * ((top : ℝ) - a) / C') = Real.sqrt (3 * τ / C') * r0 := by
      rw [ha, show 3 * ((top : ℝ) - (top - τ * r0 ^ 2)) / C' = (3 * τ / C') * r0 ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
    have hδ : 16 * Real.sqrt (C' / 3) * Real.sqrt τ ≤ 1 / 16 := by
      have hτa : τ ≤ 3 / (65536 * C') := hτ₂'.trans (min_le_right _ _)
      have hm : C' / 3 * τ ≤ (1 / 256) ^ 2 := by
        calc C' / 3 * τ ≤ C' / 3 * (3 / (65536 * C')) :=
              mul_le_mul_of_nonneg_left hτa (by positivity)
          _ = (1 / 256) ^ 2 := by field_simp; norm_num
      have hs : Real.sqrt (C' / 3) * Real.sqrt τ ≤ 1 / 256 := by
        rw [← Real.sqrt_mul (by positivity)]
        calc Real.sqrt (C' / 3 * τ) ≤ Real.sqrt ((1 / 256) ^ 2) := Real.sqrt_le_sqrt hm
          _ = 1 / 256 := Real.sqrt_sq (by norm_num)
      linarith only [hs]
    have hε : Real.sqrt (3 * τ / C') ≤ 1 / 16 := by
      have hτb : τ ≤ C' / 768 := hτ₂'.trans (min_le_left _ _)
      have hm : 3 * τ / C' ≤ (1 / 16) ^ 2 := by
        rw [div_le_iff₀ hC'pos]
        linarith only [hτb]
      calc Real.sqrt (3 * τ / C') ≤ Real.sqrt ((1 / 16) ^ 2) := Real.sqrt_le_sqrt hm
        _ = 1 / 16 := Real.sqrt_sq (by norm_num)
    have hδr : 16 * Real.sqrt (C' / 3) * Real.sqrt ((top : ℝ) - a) ≤ r0 / 16 := by
      rw [hsqrt_ta]
      calc 16 * Real.sqrt (C' / 3) * (Real.sqrt τ * r0)
          = (16 * Real.sqrt (C' / 3) * Real.sqrt τ) * r0 := by ring
        _ ≤ 1 / 16 * r0 := mul_le_mul_of_nonneg_right hδ hr0.le
        _ = r0 / 16 := by ring
    have hεr : Real.sqrt (3 * ((top : ℝ) - a) / C') ≤ r0 / 16 := by
      rw [hsqrt_3]
      calc Real.sqrt (3 * τ / C') * r0 ≤ 1 / 16 * r0 := mul_le_mul_of_nonneg_right hε hr0.le
        _ = r0 / 16 := by ring
    have hXtop : X.point (H.activeStage top) (H.activeStage_mono hat)
        (H.activeStage_mono (le_refl top)) = x0 := X.endpoint_eq
    have hSF' : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
        ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
          Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage v)
            (H.activeStage_mono hav) z) := by
      intro v hav hvt z hz
      obtain ⟨A, -⟩ := hSF v hav hvt z hz
      exact ⟨A⟩
    have hRic : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top), (a : ℝ) < v →
        ∀ z : (H.stageAt v).Carrier,
          riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) z <
            ENNReal.ofReal (3 * r0 / 8) →
          ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
            ricciTensor (H.stageMetric (H.activeStage v) v) z w w ≤
              C' / ((v : ℝ) - a) * (H.stageMetric (H.activeStage v) v).inner z w w := by
      intro v hav hvt hav' z hz w'
      have hs : 0 < (v : ℝ) - a := sub_pos.mpr hav'
      have hvt' : (v : ℝ) ≤ top := hvt
      have hsr : (v : ℝ) - a ≤ r0 ^ 2 := by
        rw [ha]
        have : τ * r0 ^ 2 ≤ r0 ^ 2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ1 (sq_nonneg r0)
        linarith only [hvt', this]
      have hzr0 : z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0 :=
        lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal (by linarith only [hr0]))
      exact ricci_le_inv_time_of_claim _ z hs hsr hC₀ (hsec v hav hvt z hzr0)
        (hclv v hav hvt hav' z hz) w'
    refine hVT H a top hat x0 X w r0 τ K hw hr0 hτ hτ₁' ha ?_ hsec ?_ hvol
    · intro q hq
      have hq' : q ∈ riemannianBallOf (H.stageMetric (H.activeStage top) top)
          (X.point (H.activeStage top) (H.activeStage_mono hat)
            (H.activeStage_mono (le_refl top))) r0 := by
        rw [hXtop]
        exact hq
      exact hSF top hat (le_refl top) q hq'
    · intro q hq A v hav hvt
      have hd : riemannianEDistOf (H.stageMetric (H.activeStage top) top) x0 q <
          ENNReal.ofReal (r0 / 4) := hq
      have hne := ne_top_of_lt hd
      have hdlt : (riemannianEDistOf (H.stageMetric (H.activeStage top) top) x0 q).toReal <
          r0 / 4 := ENNReal.toReal_lt_of_lt_ofReal hd
      have hdr0 : riemannianEDistOf (H.stageMetric (H.activeStage top) top) x0 q <
          ENNReal.ofReal r0 := lt_of_lt_of_le hd (ENNReal.ofReal_le_ofReal (by linarith only [hr0]))
      have hb := hboot H hat X A (C := C') (ρ := r0) (R0 := 3 * r0 / 8) hC'pos hr0 hdr0
        (by linarith only [hdlt, hδr, hr0]) (by linarith only [hdlt, hδr, hεr, hr0])
        hSF' hRic v hav hvt
      rw [traceEDist_at_stage H X A v hav hvt (H.activeStage v) rfl
        (H.activeStage_mono hav) (H.activeStage_mono hvt)] at hb
      have hδv : 16 * Real.sqrt (C' / 3) * (Real.sqrt ((top : ℝ) - a) -
          Real.sqrt ((v : ℝ) - a)) ≤ 16 * Real.sqrt (C' / 3) * Real.sqrt τ * r0 := by
        rw [hsqrt_ta]
        calc 16 * Real.sqrt (C' / 3) * (Real.sqrt τ * r0 - Real.sqrt ((v : ℝ) - a))
            ≤ 16 * Real.sqrt (C' / 3) * (Real.sqrt τ * r0) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
                (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          _ = 16 * Real.sqrt (C' / 3) * Real.sqrt τ * r0 := by ring
      refine hb.trans ?_
      calc ENNReal.ofReal
            ((riemannianEDistOf (H.stageMetric (H.activeStage top) top) x0 q).toReal +
              16 * Real.sqrt (C' / 3) * (Real.sqrt ((top : ℝ) - a) - Real.sqrt ((v : ℝ) - a)))
          ≤ ENNReal.ofReal
            ((riemannianEDistOf (H.stageMetric (H.activeStage top) top) x0 q).toReal +
              16 * Real.sqrt (C' / 3) * Real.sqrt τ * r0) :=
            ENNReal.ofReal_le_ofReal (add_le_add le_rfl hδv)
        _ = riemannianEDistOf (H.stageMetric (H.activeStage top) top) x0 q +
              ENNReal.ofReal (16 * Real.sqrt (C' / 3) * Real.sqrt τ * r0) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal hne]

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem scalar_le_inv_time_on_ball :
    ∀ w : ℝ, 0 < w → ∃ τc C₀ B₀ : ℝ, 0 < τc ∧ 0 ≤ C₀ ∧ 0 ≤ B₀ ∧
          ∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
            (r0 τ K : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
            (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
              (H.activeStage_mono hat) x0) {Phi : ℝ → ℝ},
            DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
            (∀ v : Icc (0 : ℝ) H.horizon, v ≤ top → ∀ x,
              curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
                (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
                (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
            0 < r0 → 0 < τ → τ ≤ τc → (a : ℝ) = top - τ * r0 ^ 2 →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                    (H.activeStage_mono hav) q, A.isRmBoundedBy (hat := hav) K) →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
            ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top), (a : ℝ) < v →
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
              (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
              (3 * r0 / 8),
            metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤
              C₀ * (r0 ^ 2)⁻¹ + B₀ * ((v : ℝ) - a)⁻¹ := by
  intro w hw
  by_contra hcon
  have hD := fun n : ℕ => blowup_datum.{u} ((n : ℝ) + 1)
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  choose τw hτw _hτw1 hdat using hD
  have hneg : ∀ n : ℕ, ∃ (H : EventData.ObservedHistory.{u}) (ts : Icc (0 : ℝ) H.horizon)
      (y : (H.stageAt ts).Carrier) (Q r0 : ℝ),
      0 < Q ∧ metricScalarAt (H.stageMetric (H.activeStage ts) ts) y = Q ∧
      (n : ℝ) + 1 ≤ Q * r0 ^ 2 ∧ 0 < r0 ∧
      (∀ Aa T : ℝ, 0 < Aa → 0 < T → 8192 * (Aa + 16 * T + 1) ^ 2 < (n : ℝ) + 1 →
        2 * T ≤ (n : ℝ) + 1 →
        H.isTracedRegion ts y (Aa / Real.sqrt Q) (T / Q) (8 * Real.sqrt 3 * Q) ∧
        ∀ (a'' : Icc (0 : ℝ) H.horizon) (ha'' : a'' ≤ ts), (a'' : ℝ) = ts - T / Q →
          ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage ts) ts) y (Aa / Real.sqrt Q),
          ∀ Y : BackwardPointTrace H (H.activeStage a'') (H.activeStage ts)
              (H.activeStage_mono ha'') q,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a'' ≤ v) (hvt : v ≤ ts),
            SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v)
              (Y.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
              (-(r0 ^ 2)⁻¹)) ∧
      ∀ (D : ℝ) (hQ : 0 < Q), 0 < D → 1024 * D ^ 2 ≤ (n : ℝ) + 1 →
        ∀ x ∈ riemannianClosedBallOf
            (scaleMetric Q hQ (H.stageMetric (H.activeStage ts) ts)) y D,
        ∀ s : ℝ, 0 < s → s ≤ D →
          ENNReal.ofReal (w / 10 * (2 / 17) ^ 3 / Real.exp (25 / 16) * s ^ 3) ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt ts).Carrier
              (scaleMetric Q hQ (H.stageMetric (H.activeStage ts) ts))
              (riemannianBallOf (scaleMetric Q hQ (H.stageMetric (H.activeStage ts) ts)) x s) := by
    intro n
    by_contra hno
    apply hcon
    refine ⟨τw n, (n : ℝ) + 1, (n : ℝ) + 1, hτw n, by positivity, by positivity, ?_⟩
    intro H top x0 r0 τ K a hat X Phi _hPhi _hpinch hr0 hτ hττ ha hSF hsec hvol v hav hvt hav'
      q hq
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨ts, y, Q, hQ, hRy, hNQ, htr, hvl⟩ :=
      hdat n w H top x0 r0 τ K a hat X hw hr0 hτ hττ ha hSF hsec hvol
        ⟨v, hav, hvt, hav', q, hq, hlt⟩
    exact hno ⟨H, ts, y, Q, r0, hQ, hRy, hNQ, hr0, htr, hvl⟩
  choose H ts y Q r0 hQ hRy hNQ hr0 htr hvl using hneg
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hlarge : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, M < (n : ℝ) + 1 := by
    intro M
    refine eventually_atTop.2 ⟨⌈M⌉₊, fun n hn => ?_⟩
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : ((⌈M⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let ε : ℕ → ℝ := fun n => (Q n * r0 n ^ 2)⁻¹
  have hε : ∀ n, 0 < ε n := fun n => inv_pos.mpr (mul_pos (hQ n) (pow_pos (hr0 n) 2))
  have hεle : ∀ n, ε n ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [one_div]; exact inv_anti₀ (hn1 n) (hNQ n)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hε n).le) hεle
  have hεQ : ∀ n, ε n * Q n = (r0 n ^ 2)⁻¹ := fun n => by
    have h1 := (hQ n).ne'
    have h2 := (hr0 n).ne'
    simp only [ε]
    field_simp
  refine blowup_core_local H ts y Q hQ hRy (K := 8 * Real.sqrt 3) ?_ ε hε hεlim ?_
    (v := w / 10 * (2 / 17) ^ 3 / Real.exp (25 / 16))
    (div_pos (mul_pos (div_pos hw (by norm_num)) (by norm_num)) (Real.exp_pos _)) ?_
  · intro A T hA hT
    filter_upwards [hlarge (8192 * (A + 16 * T + 1) ^ 2), hlarge (2 * T)] with n h1 h2
    exact (htr n A T hA hT h1 h2.le).1
  · intro A T hA hT
    filter_upwards [hlarge (8192 * (A + 16 * T + 1) ^ 2), hlarge (2 * T)] with n h1 h2
    intro a hat ha q hq X v hav hvt
    rw [hεQ n]
    exact (htr n A T hA hT h1 h2.le).2 a hat ha q hq X v hav hvt
  · intro D hD
    filter_upwards [hlarge (1024 * D ^ 2)] with n h1
    exact hvl n D (hQ n) hD h1.le

theorem quarter_ball_scalar_and_volume_bound :
    ∀ w : ℝ, 0 < w → ∃ τ₀ K₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < K₀ ∧
          ∀ (H : EventData.ObservedHistory.{u}) (top : Icc (0 : ℝ) H.horizon) (x0 : (H.stageAt top).Carrier)
            (r0 τ K : ℝ) (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ top)
            (X : BackwardPointTrace H (H.activeStage a) (H.activeStage top)
              (H.activeStage_mono hat) x0) {Phi : ℝ → ℝ},
            DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
            (∀ v : Icc (0 : ℝ) H.horizon, v ≤ top → ∀ x,
              curvatureOperatorLowerBoundAt (H.stageMetric (H.activeStage v) v) x
                (metricAlgebraicCurvatureTensorAt (H.stageMetric (H.activeStage v) v) x)
                (Phi (metricScalarAt (H.stageMetric (H.activeStage v) v) x))) →
            0 < r0 → 0 < τ → τ ≤ τ₀ → (a : ℝ) = top - τ * r0 ^ 2 →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                ∃ A : BackwardPointTrace H (H.activeStage a) (H.activeStage v)
                    (H.activeStage_mono hav) q, A.isRmBoundedBy (hat := hav) K) →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) r0,
                SectionalBoundedBelowAt (H.stageMetric (H.activeStage v) v) q (-(r0 ^ 2)⁻¹)) →
            ENNReal.ofReal (w * r0 ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage top) top) x0 r0 →
            (∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ top),
              (top : ℝ) - 3 / 4 * τ * r0 ^ 2 ≤ v →
              ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
                  (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
                  (r0 / 4),
                metricScalarAt (H.stageMetric (H.activeStage v) v) q ≤ K₀ * τ⁻¹ * (r0 ^ 2)⁻¹) ∧
            ENNReal.ofReal (w * (r0 / 4) ^ 3 / 10) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage a) a)
                (X.point (H.activeStage a) le_rfl (H.activeStage_mono hat)) (r0 / 4) :=
  quarter_ball_scalar_and_volume_of_claim.{u} dist_trace_boot.{u} scalar_le_inv_time_on_ball.{u}

end DifferentialGeometry.RicciFlow.LongTime
