import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaVolumeRescaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BallVolume
import DifferentialGeometry.Geometry.Collapse.ScaleInvariance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

theorem ctrl_rescale (t : Icc (0 : ℝ) K.toHistory.horizon)
    (p : (K.toHistory.stageAt t).Carrier) {b : ℝ}
    (h : K.toHistory.isParabolicallyRmControlledBall t p b) :
    (K.rescale c hc).toHistory.isParabolicallyRmControlledBall (K.rescaleTime hc t)
      (K.castRescale hc t p) (b / Real.sqrt c) := by
  obtain ⟨hb, a, hat, ha, htr⟩ := h
  refine ⟨div_pos hb (Real.sqrt_pos.mpr hc), K.rescaleTime hc a, K.rescaleTime_mono hc hat,
    ?_, ?_⟩
  · change (a : ℝ) / c = (t : ℝ) / c - (b / Real.sqrt c) ^ 2
    rw [ha, div_pow, Real.sq_sqrt hc.le, sub_div]
  · intro xS hxS
    obtain ⟨x, rfl⟩ := K.castRescale_surj hc t xS
    have hx : x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t) p b :=
      K.ball_of_castRescale hc t p x hxS
    obtain ⟨tr, htr'⟩ := htr x hx
    exact ⟨K.seedTrace_rescale hc hat tr, K.isRmControlled_rescale hc hat tr htr'⟩

theorem seedTrace_rescale_point {v t : Icc (0 : ℝ) K.toHistory.horizon} (hvt : v ≤ t)
    {x : (K.toHistory.stageAt t).Carrier}
    (tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v) (K.toHistory.activeStage t)
      (K.toHistory.activeStage_mono hvt) x)
    (h2 : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v) ≤
      (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t)) :
    (K.seedTrace_rescale hc hvt tr).point
        ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v)) le_rfl h2 =
      K.castRescale hc v
        (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) := by
  have ha := K.activeStage_rescaleTime hc v
  have ht := K.activeStage_rescaleTime hc t
  have h1' : K.toHistory.activeStage v ≤
      (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v) := ha.ge
  have h2' : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v) ≤
      K.toHistory.activeStage t := h2.trans ht.le
  have hpt : (K.seedTrace_rescale hc hvt tr).point
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v)) le_rfl h2 =
      tr.point _ h1' h2' :=
    trace_transfer_point (Hh := (K.rescale c hc).toHistory) ha.symm ht.symm
      (K.heq_castRescale hc t x).symm (K.traceToRescale c hc tr) _ le_rfl h2
  rw [hpt]
  refine eq_of_heq ((DifferentialGeometry.RicciFlow.Surgery.Topology.backwardPointTrace_point_heq_of_index_eq tr ha _ _ le_rfl (K.toHistory.activeStage_mono hvt)).trans
    (K.heq_castRescale hc v _).symm)

theorem volume_orig_of_rescale (t : Icc (0 : ℝ) K.toHistory.horizon)
    (p : (K.toHistory.stageAt t).Carrier) {Ro : ℝ} (hRo : 0 < Ro) {κ D L B ρ : ℝ}
    (s : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (y : ((K.rescale c hc).toHistory.stageAt s).Carrier) {R : ℝ} (hR : 0 < R)
    (hs : K.rescaleTime hc t = s) (hy : HEq (K.castRescale hc t p) y)
    (hRR : c * Ro = R) (hLρ : L / Real.sqrt R ≤ ρ)
    (hK : ∀ x ∈ riemannianBallOf ((K.rescale c hc).toHistory.stageMetric
        ((K.rescale c hc).toHistory.activeStage s) s) y (D / Real.sqrt R),
      ∀ (v : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon) (hvt : v ≤ s),
        (s : ℝ) - B / R ≤ v →
      ∀ tr : BackwardPointTrace (K.rescale c hc).toHistory
        ((K.rescale c hc).toHistory.activeStage v)
        ((K.rescale c hc).toHistory.activeStage s)
        ((K.rescale c hc).toHistory.activeStage_mono hvt) x,
      ∀ b : ℝ, 0 < b → b ≤ ρ →
        (K.rescale c hc).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((K.rescale c hc).toHistory.activeStage v) le_rfl
            ((K.rescale c hc).toHistory.activeStage_mono hvt)) b →
        ENNReal.ofReal (κ * b ^ 3) ≤
          ballVolume ((K.rescale c hc).toHistory.stageMetric
            ((K.rescale c hc).toHistory.activeStage v) v)
            (tr.point ((K.rescale c hc).toHistory.activeStage v) le_rfl
              ((K.rescale c hc).toHistory.activeStage_mono hvt)) b) :
    ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t) p
        (D / Real.sqrt Ro),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hvt : v ≤ t), (t : ℝ) - B / Ro ≤ v →
      ∀ tr : BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
        (K.toHistory.activeStage t) (K.toHistory.activeStage_mono hvt) x,
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
        K.toHistory.isParabolicallyRmControlledBall v
          (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt))
          (ϱ / Real.sqrt Ro) →
        ENNReal.ofReal (κ * ϱ ^ 3) ≤
          ballVolume (scaleMetric Ro hRo (K.toHistory.stageMetric (K.toHistory.activeStage v) v))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) ϱ := by
  subst hs hRR
  obtain rfl := eq_of_heq hy
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsRo : 0 < Real.sqrt Ro := Real.sqrt_pos.mpr hRo
  have hsR : Real.sqrt (c * Ro) = Real.sqrt c * Real.sqrt Ro := Real.sqrt_mul hc.le Ro
  intro x hx v hvt hv tr ϱ hϱ hϱL hctrl
  have hx' := K.ball_castRescale hc t p x hx
  have e1 : D / Real.sqrt Ro / Real.sqrt c = D / Real.sqrt (c * Ro) := by
    rw [hsR, div_div, mul_comm]
  rw [e1] at hx'
  have hvt' : K.rescaleTime hc v ≤ K.rescaleTime hc t := K.rescaleTime_mono hc hvt
  have hv' : ((K.rescaleTime hc t : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon) : ℝ) -
      B / (c * Ro) ≤ (K.rescaleTime hc v : ℝ) := by
    change (t : ℝ) / c - B / (c * Ro) ≤ (v : ℝ) / c
    have e : B / (c * Ro) = B / Ro / c := by rw [div_div, mul_comm]
    rw [e, ← sub_div]
    exact div_le_div_of_nonneg_right hv hc.le
  set tr' := K.seedTrace_rescale hc hvt tr
  have hpt := K.seedTrace_rescale_point hc hvt tr
    ((K.rescale c hc).toHistory.activeStage_mono hvt')
  have e2 : ϱ / Real.sqrt Ro / Real.sqrt c = ϱ / Real.sqrt (c * Ro) := by
    rw [hsR, div_div, mul_comm]
  have hctrl' := K.ctrl_rescale hc v _ hctrl
  rw [e2, ← hpt] at hctrl'
  have hbρ : ϱ / Real.sqrt (c * Ro) ≤ ρ :=
    (div_le_div_of_nonneg_right hϱL (Real.sqrt_nonneg _)).trans hLρ
  have hb := hK (K.castRescale hc t x) hx' (K.rescaleTime hc v) hvt' hv' tr'
    (ϱ / Real.sqrt (c * Ro)) (div_pos hϱ (Real.sqrt_pos.mpr (mul_pos hc hRo))) hbρ hctrl'
  rw [hpt, ← e2] at hb
  have hO := (RetainedCoreHistory.le_ballVolume_castRescale_iff hc).mp hb
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have e3 : Real.sqrt Ro * (ϱ / Real.sqrt Ro) = ϱ := mul_div_cancel₀ ϱ hsRo.ne'
  have h := (le_ballVolume_scaleMetric_iff hdim Ro hRo
    (g := K.toHistory.stageMetric (K.toHistory.activeStage v) v) (w := κ)
    (t := ϱ / Real.sqrt Ro)).mpr hO
  rwa [e3] at h

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
