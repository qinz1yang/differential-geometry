import DifferentialGeometry.Compat.Ch567.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.LocalVolumeCube
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileFullC11F
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.GlobalSurgeryPath_CX2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.HistoryPathInit_CX2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL82ClaimAssembly_O25
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL82HistoryDistance_CX11
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84BlowupCore_O9
import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottConvergence
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
import DifferentialGeometry.Topology.Morse.Strip.Foundations.CriticalFinite
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeProved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Integral.Measure
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature.DimensionThree
  (metricRicciAt_le_of_sectionalBoundedBelowAt)
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem kl82_trace_buffer_O30
    (hboot : ∀ (H : ObservedHistory.{u}) {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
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
          ∀ w : TangentSpace ThreeModel z,
            ricciTensor (H.stageMetric (H.activeStage v) v) z w w ≤
              C / ((v : ℝ) - a) * (H.stageMetric (H.activeStage v) v).inner z w w) →
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
        traceEDist_CX11 H (hat := hat) X A v hav hvt ≤
          ENNReal.ofReal ((riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q).toReal +
            16 * Real.sqrt (C / 3) * (Real.sqrt ((t : ℝ) - a) - Real.sqrt ((v : ℝ) - a))))
    (H : ObservedHistory.{u}) {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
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
    (hSF : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (X.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ρ,
        Nonempty (BackwardPointTrace H (H.activeStage a) (H.activeStage v)
          (H.activeStage_mono hav) z))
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
        ∀ w : TangentSpace ThreeModel z,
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
  have hb := hboot H hat X A (C := C) (ρ := ρ) (R0 := R0) hC hρ hpqρ (by linarith)
    (by linarith) hSF hRic v hav hvt
  rw [traceEDist_at_stage_CX11 H X A v hav hvt (H.activeStage v) rfl
    (H.activeStage_mono hav) (H.activeStage_mono hvt)] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ Real.sqrt ((v : ℝ) - a) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (C / 3) := Real.sqrt_nonneg _
  nlinarith

end DifferentialGeometry.RicciFlow.LongTime
