module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckDepthInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitDerivativeCutoff
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SeparatingSegments
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientKappaLimit
public import DifferentialGeometry.Geometry.Metric.Distance.SeparatedSidePoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckExtendHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionDeepNeckSupply
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitNeckAlternatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionLocalLimitDepthSchedule
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBoundedCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornChainBackwardTraces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCoreFrontierDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalNeckGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionCompatibleFlows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ReducedAction
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.LocallyConstant.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Metric.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBackwardStep
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Metric.Distance.SeparatedSideBallClause
public import DifferentialGeometry.Topology.Sequences.RescalingFactor

public section

section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem riemannianEDistOf_extendAt_stageAt_eq (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (y z : (H.stage (Fin.last H.eventCount)).Carrier)
    (yh zh : ((H.extendAt hend G hG hat hts).toHistory.stageAt
      (H.extendAtTime hend G hG hat hts)).Carrier) (hy : HEq yh y) (hz : HEq zh z) :
    riemannianEDistOf ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) yh zh =
      riemannianEDistOf (G.flow.metric t) y z ∧
    metricScalarAt ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) yh =
      G.flow.scalar t y := by
  have hlast : (H.extendAt hend G hG hat hts).toHistory.activeStage
      (H.extendAtTime hend G hG hat hts) = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      (H.extendAtTime hend G hG hat hts) hat.le
  have hmet : (H.extendAt hend G hG hat hts).toHistory.stageMetric (Fin.last H.eventCount)
      (H.extendAtTime hend G hG hat hts) = G.flow.metric t :=
    H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      ⟨hat.le, le_rfl⟩
  revert yh zh
  change ∀ yh zh : ((H.extendAt hend G hG hat hts).toHistory.stage
      ((H.extendAt hend G hG hat hts).toHistory.activeStage
        (H.extendAtTime hend G hG hat hts))).Carrier, HEq yh y → HEq zh z → _
  generalize (H.extendAt hend G hG hat hts).toHistory.activeStage
    (H.extendAtTime hend G hG hat hts) = k at hlast ⊢
  subst hlast
  intro yh zh hy hz
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hz
  rw [hmet]
  exact ⟨rfl, rfl⟩

theorem exists_heq_extendAt_stageAt (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (y : (H.stage (Fin.last H.eventCount)).Carrier) :
    ∃ yh : ((H.extendAt hend G hG hat hts).toHistory.stageAt
      (H.extendAtTime hend G hG hat hts)).Carrier, HEq yh y := by
  have hlast : (H.extendAt hend G hG hat hts).toHistory.activeStage
      (H.extendAtTime hend G hG hat hts) = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      (H.extendAtTime hend G hG hat hts) hat.le
  change ∃ yh : ((H.extendAt hend G hG hat hts).toHistory.stage
      ((H.extendAt hend G hG hat hts).toHistory.activeStage
        (H.extendAtTime hend G hG hat hts))).Carrier, HEq yh y
  generalize (H.extendAt hend G hG hat hts).toHistory.activeStage
    (H.extendAtTime hend G hG hat hts) = k at hlast ⊢
  subst hlast
  exact ⟨y, HEq.rfl⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory
end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness SpatialCanonicalAlternative)

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_isTracedRegion_of_forall_neckAlternative_of_staggered_supply
    (H : ℕ → RetainedCoreHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (H n).toHistory.horizon)
    (y : ∀ n, ((H n).toHistory.stageAt (t n)).Carrier) (R : ℕ → ℝ)
    (hRlim : Tendsto R atTop atTop) (hRt : Tendsto (fun n => R n * t n) atTop atTop)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi)
    (hlast : ∀ n, (H n).toHistory.activeStage (t n) = Fin.last (H n).eventCount →
      ∃ h : (H n).time (Fin.last (H n).eventCount) < (H n).horizon,
        Perelman.PhiAlmostNonnegative ((H n).finalSlab h).flow
          (Icc ((H n).time (Fin.last (H n).eventCount)) (H n).horizon) phi)
    (htop : ∀ n, (H n).time ((H n).toHistory.activeStage (t n)) < t n)
    {ε ε₁ C1 C2 : ℝ} {qcan : ℕ → ℝ} (hε₁ : ε₁ ≤ 1 / 30000)
    (hq : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, qcan n < c * R n)
    (hclass : ∀ n,
      (H n).EventSlabsStronglyCanonical ε ε₁ C1 C2 (qcan n) (Fin.last (H n).eventCount))
    (hterm : ∀ n (v : Icc (0 : ℝ) (H n).toHistory.horizon), v ≤ t n →
      (H n).time ((H n).toHistory.activeStage v) < v →
      (H n).toHistory.activeStage v = Fin.last (H n).eventCount →
        ∃ (s : ℝ) (G : ((H n).stage ((H n).toHistory.activeStage v)).IncomingSlab
            ((H n).time ((H n).toHistory.activeStage v)) s),
          (v : ℝ) < s ∧
          (∀ τ ∈ Icc ((H n).time ((H n).toHistory.activeStage v)) (v : ℝ),
            G.flow.metric τ =
              (H n).toHistory.stageMetric ((H n).toHistory.activeStage v) τ) ∧
          (H n).StronglyCanonicalBefore ((H n).toHistory.activeStage v) G ε ε₁ C1 C2 (qcan n) s)
    {Qup : ℝ}
    (hball : ∀ A : ℝ, 0 < A → ∃ Qlow : ℝ, 0 < Qlow ∧ ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
        Qlow * R n ≤ metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) x ∧
          metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) x ≤
              Qup * R n)
    (htopneck : ∀ A c : ℝ, 0 < A → 0 < c → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
        c * R n ≤ metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) x →
        ∀ W : SpatialCanonicalWitness
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) ε C1 C2 x,
          W.capTubeHasNeckChart ε → ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk)
    (hdeep : ∀ T : ℝ, 0 < T →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ A T' : ℝ, 0 < A → 0 < T' → T' ≤ T → ∀ᶠ n in atTop,
        (H n).toHistory.isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T' / R n) (K * R n)) →
      ∀ T' : ℝ, 0 ≤ T' → T' < T → ∀ A c : ℝ, 0 < A → 0 < c → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
            (A / Real.sqrt (R n)),
        ∀ v : Icc (0 : ℝ) (H n).toHistory.horizon, (t n : ℝ) - T' / R n ≤ v →
        ∀ hvt : v ≤ t n, (H n).time ((H n).toHistory.activeStage v) < v →
        ∀ B : BackwardPointTrace (H n).toHistory ((H n).toHistory.activeStage v)
            ((H n).toHistory.activeStage (t n)) ((H n).toHistory.activeStage_mono hvt) x,
          c * R n ≤ metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage v) v)
            (B.point ((H n).toHistory.activeStage v) le_rfl
              ((H n).toHistory.activeStage_mono hvt)) →
          ∀ W : SpatialCanonicalWitness
              ((H n).toHistory.stageMetric ((H n).toHistory.activeStage v) v) ε C1 C2
              (B.point ((H n).toHistory.activeStage v) le_rfl
                ((H n).toHistory.activeStage_mono hvt)),
            W.capTubeHasNeckChart ε →
              ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk) :
    ∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).toHistory.isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n) := by
  have hRpos : ∀ᶠ n in atTop, 0 < R n := hRlim.eventually_gt_atTop 0
  have hQup : 0 < Qup := by
    obtain ⟨Qlow, hQlow, hb⟩ := hball 1 one_pos
    obtain ⟨n, hn, hRn⟩ := (hb.and hRpos).exists
    have hy : y n ∈ riemannianBallOf
        ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
        (1 / Real.sqrt (R n)) := by
      change riemannianEDistOf _ (y n) (y n) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have h := hn (y n) hy
    by_contra hneg
    nlinarith [h.1, h.2]
  have hphi0 : 0 ≤ 1 + phi 1 + phi 0 := by linarith [hphi.pos 1, hphi.pos 0]
  have hδ : 0 < (10 * Qup)⁻¹ := by positivity
  have step : ∀ T' : ℝ, 0 ≤ T' →
      (∀ A c : ℝ, 0 < A → 0 < c → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
            (A / Real.sqrt (R n)),
        ∀ v : Icc (0 : ℝ) (H n).toHistory.horizon, (t n : ℝ) - T' / R n ≤ v →
        ∀ hvt : v ≤ t n, (H n).time ((H n).toHistory.activeStage v) < v →
        ∀ B : BackwardPointTrace (H n).toHistory ((H n).toHistory.activeStage v)
            ((H n).toHistory.activeStage (t n)) ((H n).toHistory.activeStage_mono hvt) x,
          c * R n ≤ metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage v) v)
            (B.point ((H n).toHistory.activeStage v) le_rfl
              ((H n).toHistory.activeStage_mono hvt)) →
          ∀ W : SpatialCanonicalWitness
              ((H n).toHistory.stageMetric ((H n).toHistory.activeStage v) v) ε C1 C2
              (B.point ((H n).toHistory.activeStage v) le_rfl
                ((H n).toHistory.activeStage_mono hvt)),
            W.capTubeHasNeckChart ε →
              ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk) →
      ∀ A : ℝ, 0 < A → ∀ᶠ n in atTop,
        (H n).toHistory.isTracedRegion (t n) (y n) (A / Real.sqrt (R n))
          ((T' + (10 * Qup)⁻¹) / R n)
          (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * Qup * R n) := by
    intro T' hT' hsup A hA
    obtain ⟨Qlow, hQlow, hbA⟩ := hball A hA
    have hc : 0 < Qlow * (3 / 4) ^ ⌈10 * Qup * T'⌉₊ := by positivity
    filter_upwards [hbA, hsup A _ hA hc, hq _ hc, hRpos, hRlim.eventually_ge_atTop Qup⁻¹,
      hRt.eventually_ge_atTop T'] with n hbn hSn hqn hRn hR1 hRtn
    have hR1' : 1 ≤ Qup * R n := by
      have := mul_le_mul_of_nonneg_left hR1 hQup.le
      rwa [mul_inv_cancel₀ hQup.ne'] at this
    have hceil : 10 * (Qup * R n) * (T' / R n) = 10 * Qup * T' := by
      field_simp
    have h := (H n).isTracedRegion_of_forall_neckAlternative hphi (hpinch n) hε₁ (hclass n)
      (hlast n) (htop n) (ρ := A / Real.sqrt (R n)) (T := T' / R n) (Qlow := Qlow * R n)
      (Qup := Qup * R n) (L := Qlow * (3 / 4) ^ ⌈10 * Qup * T'⌉₊ * R n) (by positivity)
      (by positivity) ((div_le_iff₀ hRn).mpr (by linarith [hRtn])) (by positivity) hqn
      (fun x hx => (hbn x hx).1) (fun x hx => (hbn x hx).2) (le_of_eq (by rw [hceil]; ring))
      (fun v _ hvt hev hl => hterm n v hvt hev hl)
      (fun x hx v hav hvt hev B hB => hSn x hx v hav hvt hev B hB)
    refine h.mono (by positivity) le_rfl (by positivity) (le_of_eq ?_) (by positivity)
      (le_of_eq ?_)
    · field_simp
    · rw [max_eq_left hR1']
      ring
  have htop0 : ∀ A c : ℝ, 0 < A → 0 < c → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
      ∀ v : Icc (0 : ℝ) (H n).toHistory.horizon, (t n : ℝ) - 0 / R n ≤ v →
      ∀ hvt : v ≤ t n, (H n).time ((H n).toHistory.activeStage v) < v →
      ∀ B : BackwardPointTrace (H n).toHistory ((H n).toHistory.activeStage v)
          ((H n).toHistory.activeStage (t n)) ((H n).toHistory.activeStage_mono hvt) x,
        c * R n ≤ metricScalarAt
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage v) v)
          (B.point ((H n).toHistory.activeStage v) le_rfl
            ((H n).toHistory.activeStage_mono hvt)) →
        ∀ W : SpatialCanonicalWitness
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage v) v) ε C1 C2
            (B.point ((H n).toHistory.activeStage v) le_rfl
              ((H n).toHistory.activeStage_mono hvt)),
          W.capTubeHasNeckChart ε →
            ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk := by
    intro A c hA hc
    filter_upwards [htopneck A c hA hc] with n hn
    intro x hx v hv1 hvt _ B hB W hW
    have hvt' : v = t n := Subtype.ext (le_antisymm hvt (by simpa using hv1))
    subst hvt'
    have hpt : B.point ((H n).toHistory.activeStage (t n)) le_rfl
        ((H n).toHistory.activeStage_mono hvt) = x := B.endpoint_eq
    rw [hpt] at hB
    revert W
    rw [hpt]
    exact fun W hW => hn x hx hB W hW
  have claim : ∀ m : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ n in atTop,
      (H n).toHistory.isTracedRegion (t n) (y n) (A / Real.sqrt (R n))
        (((10 * Qup)⁻¹ + (m : ℝ) * ((10 * Qup)⁻¹ / 2)) / R n)
        (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * Qup * R n) := by
    intro m
    induction m with
    | zero =>
      intro A hA
      have h := step 0 le_rfl htop0 A hA
      simpa using h
    | succ m ih =>
      intro A hA
      have hTm : 0 < (10 * Qup)⁻¹ + (m : ℝ) * ((10 * Qup)⁻¹ / 2) := by positivity
      have hprem : ∃ K : ℝ, 0 ≤ K ∧ ∀ A' T' : ℝ, 0 < A' → 0 < T' →
          T' ≤ (10 * Qup)⁻¹ + (m : ℝ) * ((10 * Qup)⁻¹ / 2) → ∀ᶠ n in atTop,
            (H n).toHistory.isTracedRegion (t n) (y n) (A' / Real.sqrt (R n)) (T' / R n)
              (K * R n) := by
        refine ⟨8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * Qup, by positivity, ?_⟩
        intro A' T' hA' hT' hle
        filter_upwards [ih A' hA', hRpos] with n hn hRn
        exact hn.mono_depth (by positivity) (div_le_div_of_nonneg_right hle hRn.le)
      have hsup := hdeep _ hTm hprem ((10 * Qup)⁻¹ / 2 + (m : ℝ) * ((10 * Qup)⁻¹ / 2))
        (by positivity) (by linarith)
      have h := step _ (by positivity) hsup A hA
      have e : (10 * Qup)⁻¹ / 2 + (m : ℝ) * ((10 * Qup)⁻¹ / 2) + (10 * Qup)⁻¹ =
          (10 * Qup)⁻¹ + ((m + 1 : ℕ) : ℝ) * ((10 * Qup)⁻¹ / 2) := by
        push_cast
        ring
      rwa [e] at h
  intro A T hA hT
  refine ⟨8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * Qup, by positivity, ?_⟩
  have hm : T ≤ (10 * Qup)⁻¹ + ((⌈T / ((10 * Qup)⁻¹ / 2)⌉₊ : ℝ)) * ((10 * Qup)⁻¹ / 2) := by
    have h1 := Nat.le_ceil (T / ((10 * Qup)⁻¹ / 2))
    have h2 : T / ((10 * Qup)⁻¹ / 2) * ((10 * Qup)⁻¹ / 2) = T := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (10 * Qup)⁻¹ / 2)]
  filter_upwards [claim ⌈T / ((10 * Qup)⁻¹ / 2)⌉₊ A hA, hRpos] with n hn hRn
  exact hn.mono_depth (by positivity) (div_le_div_of_nonneg_right hm hRn.le)

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_eventually_isTracedRegion_of_forall_neckAlternative_at_top
    (H : ℕ → RetainedCoreHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (H n).toHistory.horizon)
    (y : ∀ n, ((H n).toHistory.stageAt (t n)).Carrier) (R : ℕ → ℝ)
    (hRlim : Tendsto R atTop atTop)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi)
    (hlast : ∀ n, (H n).toHistory.activeStage (t n) = Fin.last (H n).eventCount →
      ∃ h : (H n).time (Fin.last (H n).eventCount) < (H n).horizon,
        Perelman.PhiAlmostNonnegative ((H n).finalSlab h).flow
          (Icc ((H n).time (Fin.last (H n).eventCount)) (H n).horizon) phi)
    (htop : ∀ n, (H n).time ((H n).toHistory.activeStage (t n)) < t n)
    {ε ε₁ C1 C2 : ℝ} {qcan : ℕ → ℝ} (hε₁ : ε₁ ≤ 1 / 30000)
    (hq : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, qcan n < c * R n)
    (hclass : ∀ n,
      (H n).EventSlabsStronglyCanonical ε ε₁ C1 C2 (qcan n) (Fin.last (H n).eventCount))
    (hterm : ∀ n, (H n).toHistory.activeStage (t n) = Fin.last (H n).eventCount →
      ∃ (s : ℝ) (G : ((H n).stage ((H n).toHistory.activeStage (t n))).IncomingSlab
          ((H n).time ((H n).toHistory.activeStage (t n))) s),
        (t n : ℝ) < s ∧
        (∀ τ ∈ Icc ((H n).time ((H n).toHistory.activeStage (t n))) (t n : ℝ),
          G.flow.metric τ =
            (H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) τ) ∧
        (H n).StronglyCanonicalBefore ((H n).toHistory.activeStage (t n)) G ε ε₁ C1 C2 (qcan n) s)
    (hball : ∀ A : ℝ, 0 < A → ∃ Qlow Qup : ℝ, 0 < Qlow ∧ ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
        Qlow * R n ≤ metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) x ∧
          metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) x ≤
              Qup * R n)
    (hneck : ∀ A c : ℝ, 0 < A → 0 < c → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) (y n)
          (A / Real.sqrt (R n)),
        c * R n ≤ metricScalarAt
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) x →
        ∀ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
            ((H n).toHistory.stageMetric ((H n).toHistory.activeStage (t n)) (t n)) ε C1 C2 x,
          W.capTubeHasNeckChart ε → ∃ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk) :
    ∀ A : ℝ, 0 < A → ∃ θ K : ℝ, 0 < θ ∧ 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).toHistory.isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (θ / R n) (K * R n) := by
  intro A hA
  obtain ⟨Qlow, Qup, hQlow, hev⟩ := hball A hA
  have hR1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ R n := hRlim.eventually (eventually_ge_atTop 1)
  have hQup : 0 < Qup := by
    obtain ⟨n, hn1, hn⟩ := (hR1.and hev).exists
    have hy := hn (y n) (by
      change riemannianEDistOf _ (y n) (y n) < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity))
    by_contra hneg
    have h1 : Qup * R n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by linarith)
    have h2 : 0 < Qlow * R n := by positivity
    linarith [hy.1, hy.2]
  have hphi1 : 0 < phi 1 := hphi.pos 1
  have hphi0 : 0 < phi 0 := hphi.pos 0
  refine ⟨(10 * Qup)⁻¹, 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * max Qup 1, by positivity,
    by positivity, ?_⟩
  filter_upwards [hev, hq Qlow hQlow, hneck A Qlow hA hQlow, hR1] with n hn hqn hneckn hRn
  have hRpos : 0 < R n := by linarith
  have key := (H n).isTracedRegion_of_forall_neckAlternative hphi (hpinch n) hε₁ (hclass n)
    (hlast n) (htop n) (ρ := A / Real.sqrt (R n)) (T := 0) (Qlow := Qlow * R n)
    (Qup := Qup * R n) (L := Qlow * R n) (by positivity) le_rfl (t n).2.1 (by positivity) hqn
    (fun x hx => (hn x hx).1) (fun x hx => (hn x hx).2) (by simp)
    (fun v hv1 hv2 _ hlastv => by
      have hvt : v = t n := Subtype.ext (le_antisymm hv2 (by simpa using hv1))
      subst hvt
      exact hterm n hlastv)
    (fun x hx v hv1 hvt _ B hL W hW => by
      have hvt' : v = t n := Subtype.ext (le_antisymm hvt (by simpa using hv1))
      subst hvt'
      have hpt : B.point ((H n).toHistory.activeStage (t n)) le_rfl
          ((H n).toHistory.activeStage_mono hvt) = x := B.endpoint_eq
      rw [hpt] at hL
      revert W
      rw [hpt]
      exact fun W hW => hneckn x hx hL W hW)
  have hdepth : (10 * Qup)⁻¹ / R n = 0 + (10 * (Qup * R n))⁻¹ := by
    rw [zero_add, div_eq_mul_inv, ← mul_inv, mul_assoc]
  rw [hdepth]
  refine key.mono_bound (by positivity) ?_
  have hmax : max (Qup * R n) 1 ≤ max Qup 1 * R n := by
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le
    · calc (1 : ℝ) ≤ R n := hRn
        _ = 1 * R n := (one_mul _).symm
        _ ≤ max Qup 1 * R n := mul_le_mul_of_nonneg_right (le_max_right _ _) hRpos.le
  calc 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * max (Qup * R n) 1
      ≤ 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * (max Qup 1 * R n) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * max Qup 1 * R n := by ring

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
end

section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem extendAt_traced_limit_inputs (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {τ : ℝ}
    (hat : H.time (Fin.last H.eventCount) < τ) (hτs : τ < s)
    {κ ε ε₁ C1 C2 qcan : ℝ} {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hpinch : H.EventSlabsPinched phi)
    (hpinchG : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi)
    (hderiv : H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount))
    (hderivG : G.DerivativeBoundBefore Ctime qcan s)
    (hclass : H.EventSlabsStronglyCanonical ε ε₁ C1 C2 qcan (Fin.last H.eventCount))
    (hcanG : H.StronglyCanonicalBefore (Fin.last H.eventCount) G ε ε₁ C1 C2 qcan s)
    (hnc : H.NoncollapsedBefore κ ε (H.time (Fin.last H.eventCount)))
    (hncG : H.TerminalNoncollapsedBefore hend G hG κ ε τ) :
    (∀ (v : Icc (0 : ℝ) (H.extendAt hend G hG hat hτs).toHistory.horizon)
        (p : ((H.extendAt hend G hG hat hτs).toHistory.stageAt v).Carrier) (r : ℝ),
      (v : ℝ) < H.extendAtTime hend G hG hat hτs → r ≤ ε →
      (H.extendAt hend G hG hat hτs).toHistory.isParabolicallyRmControlledBall v p r →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          ((H.extendAt hend G hG hat hτs).toHistory.stageAt v).Carrier
          ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v)
          (riemannianBallOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) p r)) ∧
    (∀ v : Icc (0 : ℝ) (H.extendAt hend G hG hat hτs).toHistory.horizon,
      (v : ℝ) ≤ H.extendAtTime hend G hG hat hτs →
      ∀ x : ((H.extendAt hend G hG hat hτs).toHistory.stageAt v).Carrier,
        curvatureOperatorLowerBoundAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) x)
          (phi (metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) x))) ∧
    (∀ v : Icc (0 : ℝ) (H.extendAt hend G hG hat hτs).toHistory.horizon,
      (v : ℝ) ≤ H.extendAtTime hend G hG hat hτs →
      (H.extendAt hend G hG hat hτs).toHistory.time
        ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) < v →
      ∀ p : ((H.extendAt hend G hG hat hτs).toHistory.stageAt v).Carrier,
        qcan < metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) p →
        ∃ Wt : SpatialCanonicalWitness ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) ε C1 C2 p,
          Wt.capTubeHasNeckChart ε) ∧
    (∀ v : Icc (0 : ℝ) (H.extendAt hend G hG hat hτs).toHistory.horizon,
      (v : ℝ) < H.extendAtTime hend G hG hat hτs →
      (H.extendAt hend G hG hat hτs).toHistory.time
        ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) < v →
      ∀ p : ((H.extendAt hend G hG hat hτs).toHistory.stageAt v).Carrier,
        qcan < metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) p →
        |derivWithin (fun v' => metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v') p) (Iic (v : ℝ)) v| ≤
          Ctime * metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage v) v) p ^ 2) := by
  have hlastt : (H.extendAt hend G hG hat hτs).toHistory.activeStage
      (H.extendAtTime hend G hG hat hτs) = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix τ hat hτs) hG
      (H.extendAtTime hend G hG hat hτs) hat.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v p r hv hr hball
    exact H.volume_ge_extendAt_of_terminalNoncollapsedBefore hend G hG hat hτs hnc hncG v p r hv
      hr hball
  · intro v _ x
    exact H.curvatureOperatorLowerBoundAt_extendAt_of_pinched hend G hG hat hτs hpinch hpinchG v x
  · intro v hv hev p hq
    exact H.exists_spatialCanonicalWitness_extendAt_of_before hend G hG hat hτs
      (fun j hj => (hclass j hj).spatiallyCanonicalBefore) hcanG.spatiallyCanonicalBefore v
      (hv.trans_lt hτs) hev p hq
  · intro v hv hev p hq
    refine (H.extendAt hend G hG hat
      hτs).abs_derivWithin_stageMetric_scalar_le_of_derivative_bounds_of_lt
      (t := H.extendAtTime hend G hG hat hτs) (t₀ := τ) le_rfl ?_ ?_ ?_ v hv hev p hq
    · rw [hlastt]
      exact hderiv
    · intro j hj
      exact absurd (hj.trans hlastt) (Fin.castSucc_lt_last j).ne
    · intro h _
      exact extendHorizon_finalSlab_derivativeBoundBefore hderivG hτs.le h

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Metric.Distance
open DifferentialGeometry.Geometry.Neck (ancientTimeInterval)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Geometry.Neck (SpatialNeck)

namespace ObservedHistory

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_canonical_convergence_of_eq {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel}
    {P Q : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel} (hQ : Q = P) {f : ℕ → ℕ}
    (F : Convergence.PointedRiemannianConvergenceMaps X P f) (C : Convergence.MetricConvergenceData F)
    (hC : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n) :
    ∃ (F' : Convergence.PointedRiemannianConvergenceMaps X Q f) (C' : Convergence.MetricConvergenceData F'),
      ∀ n, C'.domain n = CanonicalMetricCompactness.canonicalSourceData F' n := by
  subst hQ
  exact ⟨F, C, hC⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_eventually_spatialNeck_of_isTracedRegion_of_separating_set :
    ∃ epsW : ℝ, 0 < epsW ∧
    ∀ (H : ℕ → EventData.ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ), (∀ n, 0 < R n) →
    (∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) = R n) →
    Tendsto R atTop atTop →
    (∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n)) →
    ∀ {κ ρ : ℝ}, 0 < κ → 0 < ρ → ∀ {t₀ : ℕ → ℝ},
    Tendsto (fun n => R n * (t n - t₀ n)) atTop (𝓝 0) →
    (∀ n (v : Icc (0 : ℝ) (H n).horizon) (p : ((H n).stageAt v).Carrier) (r : ℝ),
      (v : ℝ) < t₀ n → r ≤ ρ → (H n).isParabolicallyRmControlledBall v p r →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt v).Carrier
          ((H n).stageMetric ((H n).activeStage v) v)
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage v) v) p r)) →
    ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
    (∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) ≤ t n →
      ∀ x : ((H n).stageAt v).Carrier,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v) x)
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) x))) →
    ∀ {eps C1 C2 Cs Cq : ℝ} {Ctime : ℝ≥0} {qs qcan : ℕ → ℝ}, 0 < eps → eps ≤ epsW →
    (∀ n, qs n ≤ Cs * R n) → (∀ n, qcan n ≤ Cq * R n) →
    (∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) < t₀ n →
      (H n).time ((H n).activeStage v) < v → ∀ p : ((H n).stageAt v).Carrier,
        qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) p →
        ∃ Wt : SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) eps C1 C2 p,
          Wt.capTubeHasNeckChart eps) →
    (∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) < t₀ n →
      (H n).time ((H n).activeStage v) < v → ∀ p : ((H n).stageAt v).Carrier,
        qcan n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) p →
        |derivWithin (fun v' => metricScalarAt ((H n).stageMetric ((H n).activeStage v) v') p)
          (Iic (v : ℝ)) v| ≤
          Ctime * metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) p ^ 2) →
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
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ∀ᶠ i in atTop,
      Nonempty (SpatialNeck
        ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i))) (t (ψ i))) ε (y (ψ i))) := by
  obtain ⟨epsW, hepsW, hA⟩ := EventData.ObservedHistory.exists_ancientKappa_pointed_limit_of_isTracedRegion.{u}
  refine ⟨epsW, hepsW, ?_⟩
  intro H t y R hR hscal hRlim htraced κ ρ hκ hρ t₀ hsliver hnc Phi hPhi hpinch eps C1 C2 Cs Cq
    Ctime qs qcan heps hepsW' hqs hqcan hwit hderiv S V W hV hW hVW B hB hS hpoints
  obtain ⟨f, hf, P, F, ⟨C, hcan⟩, hPc, hconn, -, G, hG, hG0, hanc, -⟩ :=
    hA H t y R hR hscal hRlim htraced hκ hρ hsliver hnc hPhi hpinch heps hepsW' hqs hqcan hwit
      hderiv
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
  obtain ⟨line, hline⟩ :=
    Convergence.exists_pointed_metric_line_of_eventual_minimizing_segments_intersecting_bounded_sets C href
      hPc hconn (fun k => S (f k)) hB
      (fun k z hz => by
        change riemannianEDistOf (scaleMetric (R (f k)) (hR (f k)) (g (f k))) (y (f k)) z ≤ _
        rw [hscaled (f k), ← hmulA (f k) B]
        gcongr
        exact hS (f k) z hz)
      (fun A hBA => by
        filter_upwards [hf.tendsto_atTop.eventually (hpoints A hBA)] with k hk
        obtain ⟨hcov, p₀, hp₀, q₀, hq₀, hpa, hpc, hqa, hqc⟩ := hk
        have hA0 : 0 ≤ A := hB.trans hBA.le
        have hBA' : B / Real.sqrt (R (f k)) < A / Real.sqrt (R (f k)) :=
          div_lt_div_of_pos_right hBA (hsq (f k))
        have hbB : 0 ≤ B / Real.sqrt (R (f k)) := div_nonneg hB (hsq (f k)).le
        have hcov' : riemannianBallOf (g (f k)) (y (f k)) (3 * A / Real.sqrt (R (f k))) \
            S (f k) ⊆ V (f k) ∪ W (f k) := fun z hz =>
          hcov ⟨show riemannianEDistOf (g (f k)) (y (f k)) z ≤ _ from le_of_lt hz.1, hz.2⟩
        obtain ⟨p, hp, hpd⟩ :=
          Geometry.Metric.exists_mem_riemannianEDistOf_eq_of_ball_diff_subset (g (f k))
          (hV (f k)) (hW (f k)) (hVW (f k)) hbB hBA' (hS (f k)) hcov' hp₀ hpa hpc
        obtain ⟨q, hq, hqd⟩ :=
          Geometry.Metric.exists_mem_riemannianEDistOf_eq_of_ball_diff_subset (g (f k))
          (hW (f k)) (hV (f k)) (hVW (f k)).symm hbB hBA' (hS (f k))
          (by rw [union_comm]; exact hcov') hq₀ hqa hqc
        have hpX : riemannianEDistOf (scaleMetric (R (f k)) (hR (f k)) (g (f k))) (y (f k)) p =
            ENNReal.ofReal A := by
          rw [hscaled (f k), hpd, hmulA]
        have hqX : riemannianEDistOf (scaleMetric (R (f k)) (hR (f k)) (g (f k))) (y (f k)) q =
            ENNReal.ofReal A := by
          rw [hscaled (f k), hqd, hmulA]
        have hballX : riemannianClosedBallOf (scaleMetric (R (f k)) (hR (f k)) (g (f k)))
            (y (f k)) (3 * A) = riemannianClosedBallOf (g (f k)) (y (f k))
              (3 * A / Real.sqrt (R (f k))) := by
          rw [← riemannianClosedBallOf_scaleMetric (R (f k)) (hR (f k)) (g (f k)) (y (f k))
            (3 * A / Real.sqrt (R (f k))), mul_div_cancel₀ _ (hsq (f k)).ne']
        obtain ⟨γ, hγ0, hγ1, hγs, hγmem, hγmin⟩ :=
          exists_distance_parametrized_minimizer_in_closedBall
            (scaleMetric (R (f k)) (hR (f k)) (g (f k))) (y (f k)) p q hA0 hpX.le hqX.le
            (isClosed_le (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ _) continuous_const).isCompact
        refine ⟨γ, _, ENNReal.toReal_nonneg, hγmin, ?_, ?_, ?_⟩
        · by_contra hmiss
          simp only [not_exists, not_and] at hmiss
          have hZ : γ '' Icc 0 (riemannianEDistOf (scaleMetric (R (f k)) (hR (f k)) (g (f k)))
              p q).toReal ⊆ V (f k) ∪ W (f k) := by
            rintro _ ⟨s, hs, rfl⟩
            refine hcov ⟨?_, hmiss s hs⟩
            rw [← hballX]
            exact hγmem s hs
          rcases (isPreconnected_Icc.image γ hγs.continuousOn).subset_or_subset (hV (f k))
              (hW (f k)) (hVW (f k)) hZ with hZV | hZW
          · exact disjoint_left.mp (hVW (f k))
              (hγ1 ▸ hZV ⟨_, ⟨ENNReal.toReal_nonneg, le_rfl⟩, rfl⟩) hq
          · exact disjoint_left.mp (hVW (f k)) hp
              (hγ0 ▸ hZW ⟨0, ⟨le_rfl, ENNReal.toReal_nonneg⟩, rfl⟩)
        · change (riemannianEDistOf (scaleMetric (R (f k)) (hR (f k)) (g (f k))) (y (f k))
            (γ 0)).toReal = A
          rw [hγ0, hpX, ENNReal.toReal_ofReal hA0]
        · change (riemannianEDistOf (scaleMetric (R (f k)) (hR (f k)) (g (f k))) (y (f k))
            (γ _)).toReal = A
          rw [hγ1, hqX, ENNReal.toReal_ofReal hA0])
  obtain ⟨Phi', C', hcan'⟩ := EventData.ObservedHistory.exists_canonical_convergence_of_eq
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.flowOfMetric_atTime ancientTimeInterval P G hG 0 hG0) F C hcan
  refine ⟨f, hf, fun ε hε hsmall => ?_⟩
  obtain ⟨_, _, -, -, k0, hk0⟩ :=
    Perelman.KappaSolutions.pointedAncientKappaLimit_eventually_spatialNeckWitness_of_intrinsic_line
      Phi' C' hcan'
      (fun n => by exact (RiemannianMetricComplete.of_compact (scaleMetric (R n) (hR n) (g n))).1)
      (fun n => ((H n).stageAt (t n)).orientation)
      (fun n => by
        change metricScalarAt (scaleMetric (R n) (hR n) (g n)) (y n) = 1
        rw [metricScalarAt_scaleMetric, hscal n, inv_mul_cancel₀ (hR n).ne'])
      hanc le_rfl line (fun a b => by
        change riemannianEDistOf (G 0) (line a) (line b) = _
        rw [hG0]
        exact hline a b) hε
  refine eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
  obtain ⟨W, -⟩ := hk0 k hk
  obtain ⟨nk, -⟩ := W.exists_spatialNeck hε hsmall le_rfl
  have hback : scaleMetric (R (f k))⁻¹ (inv_pos.mpr (hR (f k)))
      (scaleMetric (R (f k)) (hR (f k)) (g (f k))) = g (f k) :=
    SmoothRiemannianMetric.ext_inner fun x v w => by
      simp only [scaleMetric_inner]
      rw [← mul_assoc, inv_mul_cancel₀ (hR (f k)).ne', one_mul]
  have nk' := nk.scaleMetric (R (f k))⁻¹ (inv_pos.mpr (hR (f k)))
  rw [hback] at nk'
  exact ⟨nk'⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness SpatialCanonicalAlternative)
open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem exists_subseq_scalar_le_on_normalized_balls_of_forall_radius_positive_depth
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop)
    (htraced : ∀ A : ℝ, 0 < A → ∃ θ K : ℝ, 0 < θ ∧ 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (θ / R n) (K * R n))
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {t₀ : ℕ → ℝ} (hsliver : Tendsto (fun n => R n * (t n - t₀ n)) atTop (𝓝 0))
    (hnc : ∀ n (v : Icc (0 : ℝ) (H n).horizon) (p : ((H n).stageAt v).Carrier) (r : ℝ),
      (v : ℝ) < t₀ n → r ≤ ρ → (H n).isParabolicallyRmControlledBall v p r →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt v).Carrier
          ((H n).stageMetric ((H n).activeStage v) v)
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage v) v) p r))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) ≤ t n →
      ∀ x : ((H n).stageAt v).Carrier,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v) x)
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) x)))
    {eps C1 C2 Cq : ℝ} (heps0 : 0 < eps) (heps : eps ≤ Surgery.Topology.crossingNeckAccuracy.{u}) {qs : ℕ → ℝ}
    (hqs : ∀ n, qs n ≤ R n * Cq)
    (hwit : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) < t₀ n →
      (H n).time ((H n).activeStage v) < v → ∀ p : ((H n).stageAt v).Carrier,
        qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) p →
        ∃ Wt : SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) eps C1 C2 p,
          Wt.capTubeHasNeckChart eps) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i)))
          (t (ψ i))) (y (ψ i)) (A / Real.sqrt (R (ψ i))),
        metricScalarAt ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i))) (t (ψ i))) x ≤
          C₀ * R (ψ i) := by
  choose θ K hθ hK hev using fun k : ℕ => htraced ((k + 3 : ℕ) : ℝ) (by positivity)
  refine exists_subseq_scalar_le_on_normalized_balls_of_depth_schedule H t y R hR hRlim
    (fun k => min 1 (θ k)) (fun k => lt_min one_pos (hθ k)) (fun k => min_le_left _ _)
    (fun k => ⟨K k, hK k, (hev k).mono fun n hn => hn.mono_depth
      (div_pos (lt_min one_pos (hθ k)) (hR n))
      (div_le_div_of_nonneg_right (min_le_right _ _) (hR n).le)⟩)
    hκ hρ hsliver hnc hPhi hpinch heps0 heps hqs hwit

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

theorem exists_tolerance_false_of_deep_horn_sequence :
    ∃ epsW : ℝ, 0 < epsW ∧
    ∀ (H : ℕ → RetainedCoreHistory.{u})
      (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) {s τ : ℕ → ℝ}
      (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
        ((H n).time (Fin.last (H n).eventCount)) (s n))
      (hG : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
        (H n).initialMetric (Fin.last (H n).eventCount))
      (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < τ n) (hτs : ∀ n, τ n < s n)
      (y : ∀ n, (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageAt
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))).Carrier) (R : ℕ → ℝ),
      (∀ n, 0 < R n) →
      (∀ n, metricScalarAt
        (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
        (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
          ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) = R n) →
      Tendsto R atTop atTop → Tendsto (fun n => R n * τ n) atTop atTop →
    ∀ {κ ε ε₁ C1 C2 qcan Cq : ℝ} {Ctime : ℝ≥0} {phi : ℝ → ℝ}, 0 < κ → 0 < ε → ε ≤ epsW →
      ε ≤ crossingNeckAccuracy.{u} → ε₁ ≤ 1 / 30000 → (∀ n, qcan ≤ Cq * R n) →
      DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
      (∀ n, (H n).EventSlabsPinched phi) →
      (∀ n, Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi) →
      (∀ n, (H n).EventSlabsDerivative Ctime qcan (Fin.last (H n).eventCount)) →
      (∀ n, (G n).DerivativeBoundBefore Ctime qcan (s n)) →
      (∀ n, (H n).EventSlabsStronglyCanonical ε ε₁ C1 C2 qcan (Fin.last (H n).eventCount)) →
      (∀ n, (H n).StronglyCanonicalBefore (Fin.last (H n).eventCount) (G n) ε ε₁ C1 C2 qcan
        (s n)) →
      (∀ n, (H n).NoncollapsedBefore κ ε ((H n).time (Fin.last (H n).eventCount))) →
      (∀ n, (H n).TerminalNoncollapsedBefore (hend n) (G n) (hG n) κ ε (τ n)) →
    (∀ A : ℝ, 0 < A → ∃ Qlow : ℝ, 0 < Qlow ∧ ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt (R n)),
        Qlow * R n ≤ metricScalarAt
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) x) →
    (∀ A : ℝ, 0 < A → ∃ Qup : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt (R n)),
        metricScalarAt
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) x ≤ Qup * R n) →
    (∀ A c : ℝ, 0 < A → 0 < c → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt (R n)),
        c * R n ≤ metricScalarAt
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) x →
        ∀ W : SpatialCanonicalWitness
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) ε C1 C2 x,
          W.capTubeHasNeckChart ε → ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk) →
    ∀ (S V W : ∀ n, Set (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageAt
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))).Carrier),
      (∀ n, IsOpen (V n)) → (∀ n, IsOpen (W n)) → (∀ n, Disjoint (V n) (W n)) →
      (∀ n, ∀ z ∈ S n,
        riemannianEDistOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) z ≤
          ENNReal.ofReal (7 / Real.sqrt (R n))) →
      (∀ A : ℝ, 7 < A → ∀ᶠ n in atTop,
        riemannianClosedBallOf
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
            (3 * A / Real.sqrt (R n)) \ S n ⊆ V n ∪ W n ∧
        ∃ p ∈ V n, ∃ q ∈ W n,
          ENNReal.ofReal (A / Real.sqrt (R n)) ≤ riemannianEDistOf
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) p ∧
          riemannianEDistOf
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) p <
            ENNReal.ofReal (3 * A / Real.sqrt (R n)) ∧
          ENNReal.ofReal (A / Real.sqrt (R n)) ≤ riemannianEDistOf
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) q ∧
          riemannianEDistOf
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) q <
            ENNReal.ofReal (3 * A / Real.sqrt (R n))) →
    ∀ {eps : ℝ}, 0 < eps → eps < 1 / 11 →
      (∀ n, ¬ Nonempty (SpatialNeck
        (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
          ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) eps (y n))) → False := by
  obtain ⟨epsW₀, hepsW₀, hline⟩ :=
    EventData.ObservedHistory.exists_eventually_spatialNeck_of_isTracedRegion_of_separating_set.{u}
  obtain ⟨etaD, hetaD, hdeepL⟩ :=
    EventData.ObservedHistory.exists_tolerance_eventually_neckAlternative_of_isTracedRegion_uniform.{u}
  refine ⟨min epsW₀ etaD, lt_min hepsW₀ hetaD, ?_⟩
  intro H hend s τ G hG hat hτs y R hR hscal hRlim hRt κ ε ε₁ C1 C2 qcan Cq Ctime phi hκ hε
    hεW hεcross hε₁ hqC hphi hpinch hpinchG hderiv hderivG hclass hcanG hnc hncG hballLow hballUp
    htopneck S V W hV hW hVW hS hpoints eps heps heps11 hnoneck
  have hεW₀ : ε ≤ epsW₀ := hεW.trans (min_le_left _ _)
  have hεD : ε ≤ etaD := hεW.trans (min_le_right _ _)
  have hlastt : ∀ n,
      ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)) = Fin.last (H n).eventCount :=
    fun n => (H n).activeStage_extendHorizon_eq_last _ _ _ _ (hat n).le
  have hin := fun n => (H n).extendAt_traced_limit_inputs (hend n) (G n) (hG n) (hat n) (hτs n)
    (hpinch n) (hpinchG n) (hderiv n) (hderivG n) (hclass n) (hcanG n) (hnc n) (hncG n)
  have hlast : ∀ n, ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
      ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)) = Fin.last (H n).eventCount →
      ∃ h : ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).time
          (Fin.last (H n).eventCount) <
          ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).horizon,
        Perelman.PhiAlmostNonnegative
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).finalSlab h).flow
          (Icc (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).time
            (Fin.last (H n).eventCount))
            ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).horizon) phi := fun n _ =>
    extendHorizon_finalSlab_phiAlmostNonnegative (hT := hat n) (hTs := hτs n) (hpinchG n)
  have htop : ∀ n, ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).time
      (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) <
      (H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n) := by
    intro n
    rw [hlastt n]
    exact hat n
  have hq : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, qcan < c * R n := fun c hc =>
    (hRlim.eventually_gt_atTop (qcan / c)).mono fun n hn => by rwa [div_lt_iff₀ hc, mul_comm] at hn
  have hclass' : ∀ n, ((H n).extendAt (hend n) (G n) (hG n) (hat n)
      (hτs n)).EventSlabsStronglyCanonical ε ε₁ C1 C2 qcan (Fin.last (H n).eventCount) := fun n =>
    ((H n).eventSlabsStronglyCanonical_extendHorizon_iff (τ n) (hend n ▸ (hat n).le)
      ((G n).closedPrefix (τ n) (hat n) (hτs n)) (hG n) ε ε₁ C1 C2 qcan
      (Fin.last (H n).eventCount)).2 (hclass n)
  have hterm : ∀ n (v : Icc (0 : ℝ) ((H n).extendAt (hend n) (G n) (hG n) (hat n)
      (hτs n)).toHistory.horizon),
      v ≤ (H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n) →
      ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).time
        (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage v) < v →
      ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage v =
        Fin.last (H n).eventCount →
      ∃ (s' : ℝ) (G' : (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).stage
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
            v)).IncomingSlab (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).time
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage v)) s'),
        (v : ℝ) < s' ∧
        (∀ τ' ∈ Icc (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).time
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage v))
            (v : ℝ),
          G'.flow.metric τ' =
            ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage v)
              τ') ∧
        ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).StronglyCanonicalBefore
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage v) G'
          ε ε₁ C1 C2 qcan s' := fun n v _ _ hv =>
    (H n).exists_slab_stronglyCanonicalBefore_extendHorizon_closedPrefix (hend n) (G n) (hG n)
      (hat n) (hτs n) (hcanG n) v hv
  have hball0 : ∀ A : ℝ, 0 < A → ∃ Qlow Qup : ℝ, 0 < Qlow ∧ ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt (R n)),
        Qlow * R n ≤ metricScalarAt
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) x ∧
          metricScalarAt
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) x ≤ Qup * R n := by
    intro A hA
    obtain ⟨Qlow, hQlow, h1⟩ := hballLow A hA
    obtain ⟨Qup, h2⟩ := hballUp A hA
    exact ⟨Qlow, Qup, hQlow, (h1.and h2).mono fun n hn x hx => ⟨hn.1 x hx, hn.2 x hx⟩⟩
  have htraced0 := exists_eventually_isTracedRegion_of_forall_neckAlternative_at_top
    (fun n => (H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n))
    (fun n => (H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)) y R hRlim hphi
    (fun n => hpinch n) hlast htop hε₁ (qcan := fun _ => qcan) hq hclass'
    (fun n hl => hterm n _ le_rfl (htop n) hl) hball0 htopneck
  obtain ⟨ψ, hψ, Qup, -, hQup⟩ :=
    EventData.ObservedHistory.exists_subseq_scalar_le_on_normalized_balls_of_forall_radius_positive_depth
      (fun n => ((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory)
      (fun n => (H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)) y R hR hRlim htraced0 hκ
      hε (t₀ := fun n => (H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)) (by simp)
      (fun n v p r hv hr hball' => (hin n).1 v p r hv hr hball') hphi
      (fun n v hv x => (hin n).2.1 v hv x) hε hεcross (C1 := C1) (C2 := C2) (Cq := Cq)
      (qs := fun _ => qcan) (fun n => by rw [mul_comm]; exact hqC n)
      (fun n v hv hev p hq' => (hin n).2.2.1 v hv.le hev p hq')
  have hRlimψ : Tendsto (fun i => R (ψ i)) atTop atTop := hRlim.comp hψ.tendsto_atTop
  have hRtψ : Tendsto (fun i => R (ψ i) * τ (ψ i)) atTop atTop := hRt.comp hψ.tendsto_atTop
  have hballψ : ∀ A : ℝ, 0 < A → ∃ Qlow : ℝ, 0 < Qlow ∧ ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf
          (((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
            (hτs (ψ i))).toHistory.stageMetric
            (((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
              (hτs (ψ i))).toHistory.activeStage
              ((H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i)) (hτs (ψ i))))
            ((H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i)) (hτs (ψ i))))
          (y (ψ i)) (A / Real.sqrt (R (ψ i))),
        Qlow * R (ψ i) ≤ metricScalarAt
            (((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
              (hτs (ψ i))).toHistory.stageMetric
              (((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
                (hτs (ψ i))).toHistory.activeStage
                ((H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
                  (hτs (ψ i))))
              ((H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
                (hτs (ψ i)))) x ∧
          metricScalarAt
            (((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
              (hτs (ψ i))).toHistory.stageMetric
              (((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
                (hτs (ψ i))).toHistory.activeStage
                ((H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
                  (hτs (ψ i))))
              ((H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
                (hτs (ψ i)))) x ≤ Qup * R (ψ i) := by
    intro A hA
    obtain ⟨Qlow, hQlow, h1⟩ := hballLow A hA
    exact ⟨Qlow, hQlow, ((hψ.tendsto_atTop.eventually h1).and (hQup A hA)).mono
      fun i hi x hx => ⟨hi.1 x hx, hi.2 x hx⟩⟩
  have hdeepψ := hdeepL hκ hε hεD hphi
    (fun i => ((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
      (hτs (ψ i))).toHistory)
    (fun i => (H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i)) (hτs (ψ i)))
    (fun i => y (ψ i)) (fun i => R (ψ i)) (fun i => hR (ψ i)) (fun i => hscal (ψ i)) hRlimψ
    (fun i => htop (ψ i)) (fun i v p r hv hr hball' => (hin (ψ i)).1 v p r hv hr hball')
    (fun i v hv x => (hin (ψ i)).2.1 v hv x) (fun i => hqC (ψ i))
    (fun i v hv hev p hq' => (hin (ψ i)).2.2.1 v hv hev p hq')
    (fun i v hv hev p hq' => (hin (ψ i)).2.2.2 v hv hev p hq')
    (fun A c hA hc => hψ.tendsto_atTop.eventually (htopneck A c hA hc))
    (fun i => S (ψ i)) (fun i => V (ψ i)) (fun i => W (ψ i)) (fun i => hV (ψ i))
    (fun i => hW (ψ i)) (fun i => hVW (ψ i)) (fun i => hS (ψ i))
    (fun A hA => hψ.tendsto_atTop.eventually (hpoints A hA))
  have htraced := exists_isTracedRegion_of_forall_neckAlternative_of_staggered_supply
    (fun i => (H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i)) (hτs (ψ i)))
    (fun i => (H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i)) (hτs (ψ i)))
    (fun i => y (ψ i)) (fun i => R (ψ i)) hRlimψ hRtψ hphi (fun i => hpinch (ψ i))
    (fun i => hlast (ψ i)) (fun i => htop (ψ i)) hε₁ (qcan := fun _ => qcan)
    (fun c hc => hψ.tendsto_atTop.eventually (hq c hc)) (fun i => hclass' (ψ i))
    (fun i => hterm (ψ i)) hballψ
    (fun A c hA hc => hψ.tendsto_atTop.eventually (htopneck A c hA hc)) hdeepψ
  obtain ⟨ψ', -, hψneck⟩ := hline
    (fun i => ((H (ψ i)).extendAt (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
      (hτs (ψ i))).toHistory)
    (fun i => (H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i)) (hτs (ψ i)))
    (fun i => y (ψ i)) (fun i => R (ψ i)) (fun i => hR (ψ i)) (fun i => hscal (ψ i)) hRlimψ
    htraced hκ hε
    (t₀ := fun i => (H (ψ i)).extendAtTime (hend (ψ i)) (G (ψ i)) (hG (ψ i)) (hat (ψ i))
      (hτs (ψ i))) (by simp)
    (fun i v p r hv hr hball' => (hin (ψ i)).1 v p r hv hr hball') hphi
    (fun i v hv x => (hin (ψ i)).2.1 v hv x) hε hεW₀ (C1 := C1) (C2 := C2) (Cs := Cq)
    (Cq := Cq) (Ctime := Ctime) (qs := fun _ => qcan) (qcan := fun _ => qcan)
    (fun i => hqC (ψ i)) (fun i => hqC (ψ i))
    (fun i v hv hev p hq' => (hin (ψ i)).2.2.1 v hv.le hev p hq')
    (fun i v hv hev p hq' => (hin (ψ i)).2.2.2 v hv hev p hq')
    (fun i => S (ψ i)) (fun i => V (ψ i)) (fun i => W (ψ i)) (fun i => hV (ψ i))
    (fun i => hW (ψ i)) (fun i => hVW (ψ i)) (B := 7) (by norm_num) (fun i => hS (ψ i))
    (fun A hA => hψ.tendsto_atTop.eventually (hpoints A hA))
  obtain ⟨i, hi⟩ := (hψneck eps heps heps11).exists
  exact hnoneck (ψ (ψ' i)) hi

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
end

section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness SpatialCanonicalAlternative SpatialLocalNeck)
open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open scoped NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

variable (H : RetainedCoreHistory.{u})
  (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
  (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
  (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount)) {τ : ℝ}
  (hat : H.time (Fin.last H.eventCount) < τ) (hτs : τ < s) (x : G.terminalRegularOpen)
  (y : ((H.extendAt hend G hG hat hτs).toHistory.stageAt
    (H.extendAtTime hend G hG hat hτs)).Carrier) (hy : HEq y x.val)

include hy

theorem extendAt_scalar_lower_on_ball_of_gradientBoundBefore {Cgrad : ℝ≥0} {qcan A : ℝ}
    (hgrad : G.GradientBoundBefore Cgrad qcan s) (hq : 0 < qcan) (hA : 0 ≤ A)
    (hqR : qcan < G.flow.scalar τ x.val / (4 * (1 + Cgrad * A) ^ 2)) :
    ∀ z ∈ riemannianBallOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
        ((H.extendAt hend G hG hat hτs).toHistory.activeStage
          (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y
        (A / Real.sqrt (G.flow.scalar τ x.val)),
      (4 * (1 + Cgrad * A) ^ 2)⁻¹ * G.flow.scalar τ x.val ≤
        metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage
            (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) z := by
  refine (H.extendAt_stageAt_iff hend G hG hat hτs (fun _ g yh => ∀ z ∈ riemannianBallOf g yh
      (A / Real.sqrt (G.flow.scalar τ x.val)),
      (4 * (1 + Cgrad * A) ^ 2)⁻¹ * G.flow.scalar τ x.val ≤ metricScalarAt g z)
    x.val y hy).mpr ?_
  intro z hz
  rw [inv_mul_eq_div]
  exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.quarter_scalar_le_on_closedBall_of_gradientBoundBefore
    hgrad ⟨hat, hτs⟩ hq hA x.val hqR z
    (show riemannianEDistOf (G.flow.metric τ) x.val z < _ from hz).le

theorem extendAt_scalar_upper_on_ball (L : G.TerminalLimitMetric) {r Q A : ℝ} (hr : 0 < r)
    (hQ : 1 ≤ Q)
    (hL : ∀ w : G.terminalRegularOpen,
      riemannianEDistOf L.metric x w < ENNReal.ofReal (2 * r) →
      metricScalarAt L.metric w ≤ Q * metricScalarAt L.metric x)
    (hsub : riemannianBallOf (G.flow.metric τ) x.val (16 * r / 17) ⊆
      Subtype.val '' riemannianClosedBallOf L.metric x r)
    (hclose : ∀ w ∈ riemannianClosedBallOf L.metric x r,
      |metricScalarAt (G.flow.metric τ) w.val - metricScalarAt L.metric w| <
        metricScalarAt L.metric x)
    (hrad : A / Real.sqrt (G.flow.scalar τ x.val) ≤ 16 * r / 17)
    (hlow : metricScalarAt L.metric x / 2 ≤ G.flow.scalar τ x.val) :
    ∀ z ∈ riemannianBallOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
        ((H.extendAt hend G hG hat hτs).toHistory.activeStage
          (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y
        (A / Real.sqrt (G.flow.scalar τ x.val)),
      metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage
            (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) z ≤
        2 * (Q + 1) * G.flow.scalar τ x.val := by
  refine (H.extendAt_stageAt_iff hend G hG hat hτs (fun _ g yh => ∀ z ∈ riemannianBallOf g yh
      (A / Real.sqrt (G.flow.scalar τ x.val)),
      metricScalarAt g z ≤ 2 * (Q + 1) * G.flow.scalar τ x.val) x.val y hy).mpr ?_
  intro z hz
  have hb := L.scalar_le_on_slice_ball_of_image_closedBall x hr hL hsub hclose z
    (riemannianBallOf_mono _ _ hrad hz)
  change G.flow.scalar τ z ≤ _
  calc G.flow.scalar τ z ≤ Q * metricScalarAt L.metric x + metricScalarAt L.metric x := hb
    _ = (Q + 1) * metricScalarAt L.metric x := by ring
    _ ≤ (Q + 1) * (2 * G.flow.scalar τ x.val) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = 2 * (Q + 1) * G.flow.scalar τ x.val := by ring

theorem extendAt_neck_alternative_on_ball (L : G.TerminalLimitMetric) {r A c ε C1 C2 : ℝ}
    (hsub : riemannianBallOf (G.flow.metric τ) x.val (16 * r / 17) ⊆
      Subtype.val '' riemannianClosedBallOf L.metric x r)
    (hwit : ∀ w ∈ riemannianClosedBallOf L.metric x r,
      ∀ W : SpatialCanonicalWitness (G.flow.metric τ) ε C1 C2 w.val,
        W.capTubeHasNeckChart ε →
          ∃ neck : SpatialLocalNeck (G.flow.metric τ) ε w.val W.domain.carrier,
            W.alternative = SpatialCanonicalAlternative.neck neck)
    (hrad : A / Real.sqrt (G.flow.scalar τ x.val) ≤ 16 * r / 17) :
    ∀ z ∈ riemannianBallOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
        ((H.extendAt hend G hG hat hτs).toHistory.activeStage
          (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y
        (A / Real.sqrt (G.flow.scalar τ x.val)),
      c * G.flow.scalar τ x.val ≤
        metricScalarAt ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage
            (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) z →
      ∀ W : SpatialCanonicalWitness ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage
            (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) ε C1 C2 z,
        W.capTubeHasNeckChart ε → ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk := by
  refine (H.extendAt_stageAt_iff hend G hG hat hτs (fun _ g yh => ∀ z ∈ riemannianBallOf g yh
      (A / Real.sqrt (G.flow.scalar τ x.val)),
      c * G.flow.scalar τ x.val ≤ metricScalarAt g z →
      ∀ W : SpatialCanonicalWitness g ε C1 C2 z, W.capTubeHasNeckChart ε →
        ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk) x.val y hy).mpr ?_
  intro z hz _ W hW
  obtain ⟨w, hw, rfl⟩ := hsub (riemannianBallOf_mono _ _ hrad hz)
  obtain ⟨neck, hneck⟩ := hwit w hw W hW
  exact ⟨neck, hneck⟩

theorem extendAt_exists_separating_sets {R : ℝ}
    (S V W : Set (H.stage (Fin.last H.eventCount)).Carrier) (hV : IsOpen V) (hW : IsOpen W)
    (hVW : Disjoint V W)
    (hS : ∀ z ∈ S, riemannianEDistOf (G.flow.metric τ) x.val z ≤
      ENNReal.ofReal (7 / Real.sqrt R)) :
    ∃ S' V' W' : Set ((H.extendAt hend G hG hat hτs).toHistory.stageAt
        (H.extendAtTime hend G hG hat hτs)).Carrier,
      IsOpen V' ∧ IsOpen W' ∧ Disjoint V' W' ∧
      (∀ z ∈ S', riemannianEDistOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
          ((H.extendAt hend G hG hat hτs).toHistory.activeStage
            (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y z ≤
        ENNReal.ofReal (7 / Real.sqrt R)) ∧
      ∀ A : ℝ,
        (riemannianClosedBallOf (G.flow.metric τ) x.val (3 * A / Real.sqrt R) \ S ⊆
            V ∪ W ∧
          ∃ p ∈ V, ∃ q ∈ W,
            ENNReal.ofReal (A / Real.sqrt R) ≤ riemannianEDistOf (G.flow.metric τ) x.val p ∧
            riemannianEDistOf (G.flow.metric τ) x.val p <
              ENNReal.ofReal (3 * A / Real.sqrt R) ∧
            ENNReal.ofReal (A / Real.sqrt R) ≤ riemannianEDistOf (G.flow.metric τ) x.val q ∧
            riemannianEDistOf (G.flow.metric τ) x.val q <
              ENNReal.ofReal (3 * A / Real.sqrt R)) →
        riemannianClosedBallOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
            ((H.extendAt hend G hG hat hτs).toHistory.activeStage
              (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y
            (3 * A / Real.sqrt R) \ S' ⊆ V' ∪ W' ∧
        ∃ p ∈ V', ∃ q ∈ W',
          ENNReal.ofReal (A / Real.sqrt R) ≤
            riemannianEDistOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
              ((H.extendAt hend G hG hat hτs).toHistory.activeStage
                (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y p ∧
          riemannianEDistOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
              ((H.extendAt hend G hG hat hτs).toHistory.activeStage
                (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y p <
            ENNReal.ofReal (3 * A / Real.sqrt R) ∧
          ENNReal.ofReal (A / Real.sqrt R) ≤
            riemannianEDistOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
              ((H.extendAt hend G hG hat hτs).toHistory.activeStage
                (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y q ∧
          riemannianEDistOf ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
              ((H.extendAt hend G hG hat hτs).toHistory.activeStage
                (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) y q <
            ENNReal.ofReal (3 * A / Real.sqrt R) :=
  (H.extendAt_stageAt_iff hend G hG hat hτs (fun K g yh => ∃ S' V' W' : Set K.Carrier,
      IsOpen V' ∧ IsOpen W' ∧ Disjoint V' W' ∧
      (∀ z ∈ S', riemannianEDistOf g yh z ≤ ENNReal.ofReal (7 / Real.sqrt R)) ∧
      ∀ A : ℝ,
        (riemannianClosedBallOf (G.flow.metric τ) x.val (3 * A / Real.sqrt R) \ S ⊆
            V ∪ W ∧
          ∃ p ∈ V, ∃ q ∈ W,
            ENNReal.ofReal (A / Real.sqrt R) ≤ riemannianEDistOf (G.flow.metric τ) x.val p ∧
            riemannianEDistOf (G.flow.metric τ) x.val p <
              ENNReal.ofReal (3 * A / Real.sqrt R) ∧
            ENNReal.ofReal (A / Real.sqrt R) ≤ riemannianEDistOf (G.flow.metric τ) x.val q ∧
            riemannianEDistOf (G.flow.metric τ) x.val q <
              ENNReal.ofReal (3 * A / Real.sqrt R)) →
        riemannianClosedBallOf g yh (3 * A / Real.sqrt R) \ S' ⊆ V' ∪ W' ∧
        ∃ p ∈ V', ∃ q ∈ W',
          ENNReal.ofReal (A / Real.sqrt R) ≤ riemannianEDistOf g yh p ∧
          riemannianEDistOf g yh p < ENNReal.ofReal (3 * A / Real.sqrt R) ∧
          ENNReal.ofReal (A / Real.sqrt R) ≤ riemannianEDistOf g yh q ∧
          riemannianEDistOf g yh q < ENNReal.ofReal (3 * A / Real.sqrt R))
    x.val y hy).mpr ⟨S, V, W, hV, hW, hVW, hS, fun _ h => h⟩

theorem extendAt_not_nonempty_spatialNeck {eps : ℝ}
    (h : ¬ Nonempty (SpatialNeck (G.flow.metric τ) eps x.val)) :
    ¬ Nonempty (SpatialNeck ((H.extendAt hend G hG hat hτs).toHistory.stageMetric
        ((H.extendAt hend G hG hat hτs).toHistory.activeStage
          (H.extendAtTime hend G hG hat hτs)) (H.extendAtTime hend G hG hat hτs)) eps y) :=
  (H.extendAt_stageAt_iff hend G hG hat hτs
    (fun _ g yh => ¬ Nonempty (SpatialNeck g eps yh)) x.val y hy).mpr h

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
end

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness SpatialCanonicalAlternative SpatialLocalNeck)
open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

universe u

private theorem terminalHornSlice_radius_le {A B R Rl : ℝ}
    (hAB : A ≤ B) (hB : 0 ≤ B) (hRl : 0 < Rl) (hR : 0 < R) (hRlow : Rl / 2 ≤ R) :
    A / Real.sqrt R ≤ 16 * (3 * B / Real.sqrt Rl) / 17 := by
  have hsRl : 0 < Real.sqrt Rl := Real.sqrt_pos.mpr hRl
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have h4 : Rl / 4 ≤ R := by linarith only [hRlow, hRl]
  have hsq : Real.sqrt Rl / 2 ≤ Real.sqrt R := by
    calc Real.sqrt Rl / 2 = Real.sqrt (Rl / 4) := by
            rw [Real.sqrt_div hRl.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt h4
  have hABmul := mul_le_mul_of_nonneg_right hAB hsRl.le
  have hBmul := mul_le_mul_of_nonneg_left hsq hB
  have hBR := mul_nonneg hB hsR.le
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ hsR (mul_pos hsRl (by norm_num))]
  nlinarith only [hABmul, hBmul, hBR]

theorem exists_tolerance_false_of_deep_horn_slices :
    ∃ epsW : ℝ, 0 < epsW ∧
    ∀ {κ ε ε₁ C1 C2 qcan a : ℝ} {Ctime Cgrad : ℝ≥0} {phi : ℝ → ℝ},
      0 < κ → 0 < qcan → 0 < ε → ε ≤ epsW → ε ≤ crossingNeckAccuracy.{u} → ε₁ ≤ 1 / 30000 →
      0 < a → DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∀ (H : ℕ → RetainedCoreHistory.{u})
      (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon),
      (∀ n, (H n).EventSlabsDerivative Ctime qcan (Fin.last (H n).eventCount)) →
      (∀ n, (H n).EventSlabsPinched phi) →
      (∀ n, (H n).EventSlabsStronglyCanonical ε ε₁ C1 C2 qcan (Fin.last (H n).eventCount)) →
      (∀ n, (H n).NoncollapsedBefore κ ε ((H n).time (Fin.last (H n).eventCount))) →
    ∀ {s : ℕ → ℝ} (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
        ((H n).time (Fin.last (H n).eventCount)) (s n))
      (L : ∀ n, (G n).TerminalLimitMetric)
      (hG : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
        (H n).initialMetric (Fin.last (H n).eventCount)),
      (∀ n, a ≤ s n) →
      (∀ n, (G n).DerivativeBoundBefore Ctime qcan (s n)) →
      (∀ n, (G n).GradientBoundBefore Cgrad qcan (s n)) →
      (∀ n, (H n).StronglyCanonicalBefore (Fin.last (H n).eventCount) (G n) ε ε₁ C1 C2 qcan
        (s n)) →
      (∀ n, Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi) →
      (∀ n, ∀ t₀ ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n),
        (H n).TerminalNoncollapsedBefore (hend n) (G n) (hG n) κ ε t₀) →
    ∀ (x : ∀ n, (G n).terminalRegularOpen) {eps : ℝ}, 0 < eps → eps < 1 / 11 →
      (∀ n : ℕ, (n : ℝ) + 1 ≤ metricScalarAt (L n).metric (x n)) →
    ∀ (τ Q : ℕ → ℝ) (S V W : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier),
      (∀ n, τ n ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n)) →
      (∀ m, 1 ≤ Q m) →
      (∀ n, ¬ Nonempty (SpatialNeck ((G n).flow.metric (τ n)) eps (x n).val)) →
      (∀ n, |(G n).flow.scalar (τ n) (x n).val - metricScalarAt (L n).metric (x n)| ≤
        metricScalarAt (L n).metric (x n) / 2) →
      (∀ n, (s n - τ n) * metricScalarAt (L n).metric (x n) ≤ 1 / ((n : ℝ) + 1)) →
      (∀ n, IsOpen (V n)) → (∀ n, IsOpen (W n)) → (∀ n, Disjoint (V n) (W n)) →
      (∀ n, ∀ z ∈ S n, riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val z ≤
        ENNReal.ofReal (7 / Real.sqrt ((G n).flow.scalar (τ n) (x n).val))) →
      (∀ m : ℕ, ∀ᶠ n in atTop,
        riemannianClosedBallOf ((G n).flow.metric (τ n)) (x n).val
            (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) \ S n ⊆
          V n ∪ W n ∧
        ∃ p ∈ V n, ∃ q ∈ W n,
          ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ≤
            riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val p ∧
          riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val p <
            ENNReal.ofReal (3 * ((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ∧
          ENNReal.ofReal (((m : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ≤
            riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val q ∧
          riemannianEDistOf ((G n).flow.metric (τ n)) (x n).val q <
            ENNReal.ofReal (3 * ((m : ℝ) + 1) /
              Real.sqrt ((G n).flow.scalar (τ n) (x n).val))) →
      (∀ m : ℕ, ∀ᶠ n in atTop,
        (∀ w : (G n).terminalRegularOpen, riemannianEDistOf (L n).metric (x n) w <
          ENNReal.ofReal (8 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) →
          metricScalarAt (L n).metric w ≤ Q m * metricScalarAt (L n).metric (x n)) ∧
        riemannianBallOf ((G n).flow.metric (τ n)) (x n).val
            (16 * (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) / 17) ⊆
          Subtype.val '' riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) ∧
        ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
            (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))),
          |metricScalarAt ((G n).flow.metric (τ n)) w.val - metricScalarAt (L n).metric w| <
            metricScalarAt (L n).metric (x n)) →
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ w ∈ riemannianClosedBallOf (L n).metric (x n)
          (3 * ((m : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))),
        ∀ W : SpatialCanonicalWitness ((G n).flow.metric (τ n)) ε C1 C2 w.val,
          W.capTubeHasNeckChart ε →
            ∃ neck : SpatialLocalNeck ((G n).flow.metric (τ n)) ε w.val W.domain.carrier,
              W.alternative = SpatialCanonicalAlternative.neck neck) → False := by
  obtain ⟨epsW, hepsW, hLemA⟩ := exists_tolerance_false_of_deep_horn_sequence.{u}
  refine ⟨epsW, hepsW, ?_⟩
  intro κ ε ε₁ C1 C2 qcan a Ctime Cgrad phi hκ hq hε hεW hεcross hε₁ ha hphi H hend hderiv
    hpinch hclass hnc s G L hG hs hderG hgradG hcanG hpinchG hncG x eps heps heps11 hRl1 τ Q S V W
    hτmem hQ1 hno hcl hgap hV hW hVW hS hpts hup hwit
  have hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < τ n := fun n => (hτmem n).1
  have hτs : ∀ n, τ n < s n := fun n => (hτmem n).2
  have hRlpos : ∀ n, 0 < metricScalarAt (L n).metric (x n) := fun n =>
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one).trans_le (hRl1 n)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hRllim : Tendsto (fun n => metricScalarAt (L n).metric (x n)) atTop atTop :=
    tendsto_atTop_mono hRl1 hnat
  obtain ⟨hRpos, hRlim, hRC, -⟩ := exists_rescaling_factor_normalization
    (R := fun n => (G n).flow.scalar (τ n) (x n).val)
    (Rl := fun n => metricScalarAt (L n).metric (x n)) hRlpos hRllim hcl hτs hgap
  have hRlow : ∀ n, metricScalarAt (L n).metric (x n) / 2 ≤ (G n).flow.scalar (τ n) (x n).val :=
    fun n => by linarith only [(abs_le.mp (hcl n)).1]
  obtain ⟨Cq, hqC⟩ := hRC qcan
  have hτlow : ∀ᶠ n in atTop, a / 2 ≤ τ n := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos ha)]
      with n hn
    have h1 := hgap n
    have h2 : s n - τ n ≤ (s n - τ n) * metricScalarAt (L n).metric (x n) :=
      le_mul_of_one_le_right (sub_nonneg.mpr (hτs n).le)
        (by linarith only [hRl1 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    linarith only [h1, h2, hs n, hn]
  have hRt : Tendsto (fun n => (G n).flow.scalar (τ n) (x n).val * τ n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((hnat.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_mul_const (half_pos ha))
    filter_upwards [hτlow] with n hn
    have h1 : ((n : ℝ) + 1) / 2 ≤ (G n).flow.scalar (τ n) (x n).val := by
      linarith only [hRl1 n, hRlow n]
    exact mul_le_mul h1 hn (half_pos ha).le (hRpos n).le
  choose y hy using fun n =>
    (H n).exists_heq_extendAt_stageAt (hend n) (G n) (hG n) (hat n) (hτs n) (x n).val
  have hscal : ∀ n, metricScalarAt
      (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
        (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
          ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) =
      (G n).flow.scalar (τ n) (x n).val := fun n =>
    ((H n).riemannianEDistOf_extendAt_stageAt_eq (hend n) (G n) (hG n) (hat n) (hτs n) (x n).val
      (x n).val (y n) (y n) (hy n) (hy n)).2
  have hradA : ∀ A : ℝ, 0 < A → ∀ n, A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val) ≤
      16 * (3 * ((⌊A⌋₊ : ℝ) + 1) / Real.sqrt (metricScalarAt (L n).metric (x n))) / 17 := by
    intro A _ n
    exact terminalHornSlice_radius_le (Nat.lt_floor_add_one A).le
      (add_nonneg (Nat.cast_nonneg _) zero_le_one) (hRlpos n) (hRpos n) (hRlow n)
  have hballLow : ∀ A : ℝ, 0 < A → ∃ Qlow : ℝ, 0 < Qlow ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)),
        Qlow * (G n).flow.scalar (τ n) (x n).val ≤ metricScalarAt
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) z := by
    intro A hA
    refine ⟨(4 * (1 + Cgrad * A) ^ 2)⁻¹, by positivity, ?_⟩
    filter_upwards [hRlim.eventually_gt_atTop (qcan * (4 * (1 + Cgrad * A) ^ 2))] with n hn
    exact (H n).extendAt_scalar_lower_on_ball_of_gradientBoundBefore (hend n) (G n) (hG n) (hat n)
      (hτs n) (x n) (y n) (hy n) (hgradG n) hq hA.le (by rw [lt_div_iff₀ (by positivity)]; exact hn)
  have hballUp : ∀ A : ℝ, 0 < A → ∃ Qup : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)),
        metricScalarAt
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) z ≤
          Qup * (G n).flow.scalar (τ n) (x n).val := by
    intro A hA
    refine ⟨2 * (Q ⌊A⌋₊ + 1), ?_⟩
    filter_upwards [hup ⌊A⌋₊] with n hn
    refine (H n).extendAt_scalar_upper_on_ball (hend n) (G n) (hG n) (hat n) (hτs n) (x n) (y n)
      (hy n) (L n) (div_pos (by positivity) (Real.sqrt_pos.mpr (hRlpos n))) (hQ1 ⌊A⌋₊)
      (fun w hw => hn.1 w (hw.trans_le (ENNReal.ofReal_le_ofReal ?_))) hn.2.1 hn.2.2
      (hradA A hA n) (hRlow n)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [(Nat.cast_nonneg ⌊A⌋₊ : (0 : ℝ) ≤ (⌊A⌋₊ : ℝ))])
      (Real.sqrt_nonneg _)
  have htopneck : ∀ A c' : ℝ, 0 < A → 0 < c' → ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)),
        c' * (G n).flow.scalar (τ n) (x n).val ≤ metricScalarAt
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) z →
        ∀ W : SpatialCanonicalWitness
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
              (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
                ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) ε C1 C2 z,
          W.capTubeHasNeckChart ε → ∃ nk, W.alternative = SpatialCanonicalAlternative.neck nk := by
    intro A c' hA _
    filter_upwards [hup ⌊A⌋₊, hwit ⌊A⌋₊] with n hn hw
    exact (H n).extendAt_neck_alternative_on_ball (hend n) (G n) (hG n) (hat n) (hτs n) (x n) (y n)
      (hy n) (L n) hn.2.1 hw (hradA A hA n)
  choose S' V' W' hV' hW' hVW' hS' hcl' using fun n =>
    (H n).extendAt_exists_separating_sets (hend n) (G n) (hG n) (hat n) (hτs n) (x n) (y n) (hy n)
      (S n) (V n) (W n) (hV n) (hW n) (hVW n) (hS n)
  have hpoints : ∀ A : ℝ, 7 < A → ∀ᶠ n in atTop,
      riemannianClosedBallOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n)
          (3 * A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) \ S' n ⊆ V' n ∪ W' n ∧
      ∃ p ∈ V' n, ∃ q ∈ W' n,
        ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ≤ riemannianEDistOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) p ∧
        riemannianEDistOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) p <
          ENNReal.ofReal (3 * A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ∧
        ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) ≤ riemannianEDistOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) q ∧
        riemannianEDistOf
          (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
            (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
              ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
            ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) (y n) q <
          ENNReal.ofReal (3 * A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) := by
    intro A hA7
    have hArad : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
    filter_upwards [hpts ⌊A⌋₊] with n hn
    obtain ⟨hcov, p, hp, q, hq', hpa, hpc, hqa, hqc⟩ := hcl' n ((⌊A⌋₊ : ℝ) + 1) hn
    have hsR : 0 < Real.sqrt ((G n).flow.scalar (τ n) (x n).val) := Real.sqrt_pos.mpr (hRpos n)
    have h := Geometry.Metric.separated_side_clause_of_le_radius _ (hV' n) (hW' n) (hVW' n)
      (b := 7 / Real.sqrt ((G n).flow.scalar (τ n) (x n).val))
      (A := A / Real.sqrt ((G n).flow.scalar (τ n) (x n).val))
      (r := ((⌊A⌋₊ : ℝ) + 1) / Real.sqrt ((G n).flow.scalar (τ n) (x n).val)) (by positivity)
      (div_lt_div_of_pos_right hA7 hsR) (div_le_div_of_nonneg_right hArad.le hsR.le) (hS' n)
      (by rw [← mul_div_assoc]; exact hcov) hp hq' hpa (by rw [← mul_div_assoc]; exact hpc) hqa
      (by rw [← mul_div_assoc]; exact hqc)
    rw [← mul_div_assoc] at h
    exact h
  have hnoneck : ∀ n, ¬ Nonempty (SpatialNeck
      (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.stageMetric
        (((H n).extendAt (hend n) (G n) (hG n) (hat n) (hτs n)).toHistory.activeStage
          ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n)))
        ((H n).extendAtTime (hend n) (G n) (hG n) (hat n) (hτs n))) eps (y n)) := fun n =>
    (H n).extendAt_not_nonempty_spatialNeck (hend n) (G n) (hG n) (hat n) (hτs n) (x n) (y n)
      (hy n) (hno n)
  exact hLemA H hend G hG hat hτs y (fun n => (G n).flow.scalar (τ n) (x n).val) hRpos hscal
    hRlim hRt hκ hε hεW hεcross hε₁ hqC hphi hpinch hpinchG hderiv hderG hclass hcanG hnc
    (fun n => hncG n (τ n) (hτmem n)) hballLow hballUp htopneck S' V' W' hV' hW' hVW' hS' hpoints
    heps heps11 hnoneck

end DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory

end
