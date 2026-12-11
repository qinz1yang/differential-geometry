module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBall
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingFootprintVolume

public section

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (rmNormSq_incomingFootprint_slab rmNormSq_incomingFootprint_last rmNormSq_incomingFootprint_slab_before)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
theorem RetainedCoreHistory.incomingFootprint_volume_ball_ge_of_tested_history_and_curvature_bound
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (hs : H.horizon < s)
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    (p : H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) {R r κ σ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hrσ : r ≤ σ)
    (hcompact : IsCompact (riemannianClosedBallOf (gflow s) p R))
    (hroom : H.time first ≤ s - r ^ 2)
    (hbound : ∀ v ∈ Ico (s - r ^ 2) s, ∀ z ∈ riemannianBallOf (gflow s) p r,
      r ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1)
    (htested : ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) (gflow s)
        (riemannianBallOf (gflow s) p r) := by
  have hterminal : gflow s = localPullMetric L.metric
      (H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
        (Fin.le_last first) G K)
      (H.toHistory.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (Fin.last H.eventCount)
        (Fin.le_last first) G K) := by
    rw [hlast s ⟨H.time_le_horizon.trans hs.le, le_rfl⟩]
    exact H.toHistory.backwardSurvivorIncomingMetric_restrict_footprint_terminal first
      (Fin.last H.eventCount) (Fin.le_last first) G L K
  let f := H.toHistory.backwardSurvivorIncomingFootprintMap first (Fin.last H.eventCount)
      (Fin.le_last first) G K
  let hf := H.toHistory.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first (Fin.last H.eventCount)
      (Fin.le_last first) G K
  have hinj : Function.Injective f := H.toHistory.backwardSurvivorIncomingFootprintMap_injective first (Fin.last H.eventCount)
      (Fin.le_last first) G K
  have hc : IsCompact (riemannianClosedBallOf (localPullMetric L.metric f hf) p R) := by
    simpa only [hterminal] using hcompact
  have himage := Geometry.Metric.image_riemannianBallOf_localPullMetric
    L.metric f hf hinj p hr hrR hc
  have himageClosed := Geometry.Metric.image_riemannianClosedBallOf_localPullMetric
    L.metric f hf hinj p hr.le hrR hc
  have hsmall : IsCompact (riemannianClosedBallOf (localPullMetric L.metric f hf) p r) :=
    hc.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (riemannianClosedBallOf_mono _ _ hrR.le)
  have htarget : IsCompact (riemannianClosedBallOf L.metric (f p) r) := by
    rw [← himageClosed]
    exact hsmall.image hf.contMDiff.continuous
  have himage' : f '' riemannianBallOf (gflow s) p r =
      riemannianBallOf L.metric (f p) r := by
    simpa only [hterminal] using himage
  have hvol := H.terminal_volume_ball_ge_of_tested_incomingFootprint G L hinit hs
    first K gflow hslabs hlast (f p) hr hrσ (s - r ^ 2) htarget hroom le_rfl
    (riemannianBallOf (gflow s) p r) himage'.ge hbound htested
  rw [hterminal, Geometry.Measure.riemannianVolumeMeasure_ball_eq_of_localPullMetric
    L.metric f hf hinj p hr hrR hc]
  exact hvol

theorem RetainedCoreHistory.normalized_incomingFootprint_volume_ball_ge_of_tested_history_and_curvature_bound
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    (hs : H.horizon < s)
    (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    (hlast : ∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    (p : H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) {Q θ R a C κ σ : ℝ} (hQ : 0 < Q)
    (ha : 0 < a) (haR : a < R) (haσ : a / Real.sqrt Q ≤ σ)
    (hatime : a ^ 2 ≤ θ) (haC : a ^ 4 * C ≤ 1)
    (hcompact : IsCompact (riemannianClosedBallOf (scaleMetric Q hQ (gflow s)) p R))
    (hroom : H.time first ≤ s - θ / Q)
    (hbound : ∀ v ∈ Ico (s - θ / Q) s,
      ∀ z ∈ riemannianBallOf (scaleMetric Q hQ (gflow s)) p a,
        normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ C * Q ^ 2)
    (htested : ∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) :
    ENNReal.ofReal (κ * a ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) (scaleMetric Q hQ (gflow s))
        (riemannianBallOf (scaleMetric Q hQ (gflow s)) p a) := by
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hscale : Real.sqrt Q * (a / Real.sqrt Q) = a := by field_simp
  have hscaleR : Real.sqrt Q * (R / Real.sqrt Q) = R := by field_simp
  have hphysical : IsCompact (riemannianClosedBallOf (gflow s) p (R / Real.sqrt Q)) := by
    rwa [← hscaleR, riemannianClosedBallOf_scaleMetric] at hcompact
  have hball : riemannianBallOf (gflow s) p (a / Real.sqrt Q) =
      riemannianBallOf (scaleMetric Q hQ (gflow s)) p a := by
    simpa only [hscale] using (riemannianBallOf_scaleMetric Q hQ (gflow s) p (a / Real.sqrt Q)).symm
  have hrtime : (a / Real.sqrt Q) ^ 2 = a ^ 2 / Q := by rw [div_pow, hsq]
  have hroom' : H.time first ≤ s - (a / Real.sqrt Q) ^ 2 := by
    rw [hrtime]
    have hh := div_le_div_of_nonneg_right hatime hQ.le
    linarith
  have hbound' : ∀ v ∈ Ico (s - (a / Real.sqrt Q) ^ 2) s,
      ∀ z ∈ riemannianBallOf (gflow s) p (a / Real.sqrt Q),
        (a / Real.sqrt Q) ^ 4 * normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ 1 := by
    intro v hv z hz
    have hv' : v ∈ Ico (s - θ / Q) s := by
      rw [hrtime] at hv
      have hh := div_le_div_of_nonneg_right hatime hQ.le
      exact ⟨by linarith [hv.1], hv.2⟩
    have hh := mul_le_mul_of_nonneg_left (hbound v hv' z (hball ▸ hz))
      (pow_nonneg (div_nonneg ha.le hroot.le) 4)
    have heq : (a / Real.sqrt Q) ^ 4 * (C * Q ^ 2) = a ^ 4 * C := by
      have hfour : Real.sqrt Q ^ 4 = Q ^ 2 := by nlinarith only [hsq]
      rw [div_pow, hfour]
      field_simp
    rw [heq] at hh
    exact hh.trans haC
  have hv := H.incomingFootprint_volume_ball_ge_of_tested_history_and_curvature_bound
    G L hinit hs first K gflow hslabs hlast p (div_pos ha hroot)
    ((div_lt_div_iff_of_pos_right hroot).mpr haR) haσ hphysical hroom' hbound' htested
  have hscaled := (Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
    (gflow s) Q hQ p (a / Real.sqrt Q) (ENNReal.ofReal κ)).mpr
      (by simpa only [show Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]] using hv)
  rw [hscale, show Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]] at hscaled
  simpa only [ENNReal.ofReal_mul' (pow_nonneg ha.le 3), ENNReal.ofReal_pow ha.le] using hscaled

theorem RetainedCoreHistory.exists_uniform_normalized_incomingFootprint_volume_radius
    {R θ C σ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    , H.horizon < s → ∀ (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    , (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    → (∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    → ∀ (p : H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) {Q κ : ℝ} (hQ : 1 ≤ Q),
    IsCompact (riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s)) p R) →
    H.time first ≤ s - θ / Q →
    (∀ v ∈ Ico (s - θ / Q) s, ∀ z : H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K,
      normSq0S (gflow v) z 4 (metricRm04At (gflow v) z) ≤ C * Q ^ 2) →
     (∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) →
    ∀ x ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s)) p (R / 4),
      ENNReal.ofReal (κ * a ^ 3) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s))
          (riemannianBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s)) x a) := by
  let a₀ := min (R / 8) (min (Real.sqrt θ / 2) (min (1 / (C + 1)) σ))
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; positivity
  refine ⟨a₀, ha₀, ?_⟩
  intro a ha haa₀ H s G L hinit hs first K gflow hslabs hlast p Q κ hQ hcpt hroom hbound htested x hx
  have haR : a ≤ R / 8 := haa₀.trans (min_le_left _ _)
  have hatheta : a ≤ Real.sqrt θ / 2 :=
    haa₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haC : a ≤ 1 / (C + 1) :=
    haa₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haσ : a ≤ σ :=
    haa₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hatime : a ^ 2 ≤ θ := by nlinarith [Real.sq_sqrt hθ.le, Real.sqrt_nonneg θ]
  have haone : a ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity)).mp haC
    nlinarith [mul_nonneg ha.le hC]
  have haCbound : a * C ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity)).mp haC
    nlinarith
  have hac : a ^ 4 * C ≤ 1 := by
    have hh := mul_le_mul (pow_le_one₀ (n := 3) ha.le haone) haCbound (mul_nonneg ha.le hC) zero_le_one
    nlinarith only [hh]
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hroot : 1 ≤ Real.sqrt Q := (Real.one_le_sqrt).mpr hQ
  have haroot : a / Real.sqrt Q ≤ σ :=
    (div_le_self ha.le hroot).trans haσ
  have hcptx : IsCompact (riemannianClosedBallOf (scaleMetric Q hQpos (gflow s)) x (R / 2)) :=
    hcpt.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (riemannianClosedBallOf_subset_of_add_radius_le _ (by positivity : 0 ≤ R / 4)
        (by positivity : 0 ≤ R / 2) (by linarith : R / 4 + R / 2 ≤ R) hx)
  exact H.normalized_incomingFootprint_volume_ball_ge_of_tested_history_and_curvature_bound
    G L hinit hs first K gflow hslabs hlast x hQpos ha (by linarith : a < R / 2) haroot
    hatime hac hcptx hroom (fun v hv z _ => hbound v hv z) htested

end DifferentialGeometry.RicciFlow.Surgery.Topology
