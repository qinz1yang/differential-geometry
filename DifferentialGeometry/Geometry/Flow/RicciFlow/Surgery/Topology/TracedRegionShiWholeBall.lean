module

public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.WholeBallRecentring
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Topology.ThreeManifold.TracedRegionShiWholeBall
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

section Bridges

end Bridges

theorem DifferentialGeometry.RicciFlow.EventData.ObservedHistory.shi_curvDerivNorm_le_on_ball_of_isTracedRegion (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) {τ s C₀ : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hC₀ : 0 < C₀)
    (htr : H.isTracedRegion t p (2 * s) (τ * s ^ 2) (C₀ / s ^ 2)) (m : ℕ) :
    ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p s,
      curvDerivNorm m (H.stageMetric (H.activeStage t) t) q ≤
        shiLocalUniformBound 3 m (C₀ * τ / 2)
            (Real.sqrt C₀ / (8 * Real.exp ((3 : ℝ) ^ 2 * (C₀ * τ / 2)))) *
          C₀ / Real.sqrt (τ / 2) ^ m / s ^ (m + 2) := by
  intro q hq
  obtain ⟨a, hat, ha, U, hU, -, -, -, -, -, S, hS, -, hRm, hcurrent, -⟩ :=
    H.exists_common_flow_with_compact_neighborhood_of_isTracedRegion t p htr
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hterminal : S.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U :=
    hcurrent t ⟨hat, le_rfl⟩ (H.activeStage_mem t)
  have hmemU : ∀ y, riemannianEDistOf (H.stageMetric (H.activeStage t) t) p y <
      ENNReal.ofReal (2 * s) → y ∈ U := by
    intro y hy
    rw [← SetLike.mem_coe, hU]
    exact hy
  have hqU : q ∈ U := hmemU q (hq.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  let qU : U := ⟨q, hqU⟩
  have hR : 0 < s / 2 := by positivity
  have hsub : riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) q (s / 2) ⊆ U := by
    intro y hy
    apply hmemU y
    calc riemannianEDistOf (H.stageMetric (H.activeStage t) t) p y
        ≤ riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q +
            riemannianEDistOf (H.stageMetric (H.activeStage t) t) q y :=
          riemannianEDistOf_triangle _ p q y
      _ ≤ ENNReal.ofReal s + ENNReal.ofReal (s / 2) := add_le_add hq.le hy
      _ = ENNReal.ofReal (s + s / 2) := (ENNReal.ofReal_add hs.le hR.le).symm
      _ < ENNReal.ofReal (2 * s) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hcpt : IsCompact (riemannianClosedBallOf (S.metric t) qU (s / 2)) := by
    rw [hterminal]
    exact DifferentialGeometry.Geometry.Metric.isCompact_riemannianClosedBallOf_restrictOpen
      _ U qU (s / 2)
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact hsub
  have hs2 : 0 < τ * s ^ 2 := by positivity
  have hlt : t.val - τ * s ^ 2 / 2 < t.val := by linarith
  have hK : 0 < C₀ / s ^ 2 := by positivity
  have hcarrier : Icc (t.val - τ * s ^ 2 / 2) t.val ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat).carrier := by
    intro u hu
    exact ⟨by rw [ha]; linarith [hu.1], hu.2⟩
  have hregular : Ico (t.val - τ * s ^ 2 / 2) t.val ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed a.val t.val hat).regular := by
    intro u hu
    exact ⟨by rw [ha]; linarith [hu.1], hu.2⟩
  have hcurv : ∀ u ∈ Icc (t.val - τ * s ^ 2 / 2) t.val,
      ∀ y ∈ riemannianClosedBallOf (S.metric t) qU (s / 2),
        curvDerivNormSq 0 (S.metric u) y ≤ (C₀ / s ^ 2) ^ 2 := by
    intro u hu y _
    rw [FILL910.curvDerivNormSq_zero_eq_normSq0S_metricRm04At]
    exact hRm u (hcarrier hu) y
  have h := shi_curvDerivNorm_terminal_of_terminal_ball S hS hlt hK hR hcarrier hregular qU hcpt
    hcurv m
  have hba : t.val - (t.val - τ * s ^ 2 / 2) = τ * s ^ 2 / 2 := by ring
  rw [hba, FILL910.shiLocalUniformBound_recentred_eq _ m hτ hs, hterminal, curvDerivNorm_restrictOpen,
    finrank_euclideanSpace_fin] at h
  simpa only [Nat.cast_ofNat] using h

theorem DifferentialGeometry.RicciFlow.EventData.ObservedHistory.curvatureDerivativeNorm_le_whole_ball_of_isTracedRegion (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) {τ s C₀ : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) (hC₀ : 0 < C₀)
    (htr : H.isTracedRegion t p (2 * s) (τ * s ^ 2) (C₀ / s ^ 2)) (m : ℕ) :
    ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p s,
      curvatureDerivativeNorm (H.stageMetric (H.activeStage t) t) m q ≤
        shiLocalUniformBound 3 m (C₀ * τ / 2)
            (Real.sqrt C₀ / (8 * Real.exp ((3 : ℝ) ^ 2 * (C₀ * τ / 2)))) *
          C₀ / Real.sqrt (τ / 2) ^ m / s ^ (m + 2) := by
  intro q hq
  rw [curvatureDerivativeNorm_eq_curvDerivNorm]
  exact EventData.ObservedHistory.shi_curvDerivNorm_le_on_ball_of_isTracedRegion H t p hτ hs hC₀ htr m q hq
