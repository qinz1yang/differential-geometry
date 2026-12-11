module

public import DifferentialGeometry.Geometry.Neck.StandardCapWindowRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFirstLoss
public import DifferentialGeometry.Geometry.Metric.Distance.FirstExit
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section


set_option autoImplicit false

noncomputable section

open Set TopologicalSpace Manifold Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

private theorem exists_window_point_of_edist_le {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hacc : p.modelAccuracy ≤ 1 / 2) (j : Fin H.eventCount)
    (b : (H.toHistory.event j).RetainedBoundaryIndex) {M dd Dcap Dstar : ℝ}
    (hsM : ((records j).static b).neck.scale ≤ 4 * M)
    (hDstar : Dcap ≤ Dstar) (hDmodel : Dstar ≤ p.modelRadius)
    (xz : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius) (hxzn : ‖xz.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd)
    (q : (H.toHistory.stage j.succ).Carrier)
    (hnear : riemannianEDistOf (H.toHistory.initialMetric j.succ)
      (((records j).static b).window xz) q ≤ ENNReal.ofReal dd)
    (hdd0 : 0 ≤ dd) (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) * dd < Dcap) :
    ∃ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius,
      ‖x.val‖ < Dcap ∧ ((records j).static b).window x = q := by
  obtain ⟨x₀, δ, kk, d, w, -, hinner, -⟩ := hcan j b
  have hspos : 0 < ((records j).static b).neck.scale := ((records j).static b).neck.scale_pos
  have hlocW : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ((records j).static b).window :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      ((records j).static b).window_smooth.contMDiff
      (fun q => (((records j).static b).window_smooth.isImmersion.isImmersionAt
        q).mfderiv_injective (by simp)) rfl
  have hinjW := ((records j).static b).window_smooth.isEmbedding.injective
  have hsmall := w.properties.window_close
  change Geometry.Metric.metricDerivENormSupOn
    {y : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius |
      (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 y.val).toReal < p.modelRadius} p.modelOrder
    w.windowMetric (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius)) <
        ENNReal.ofReal p.modelAccuracy at hsmall
  simp only [Geometry.Neck.StandardCap.distance_zero] at hsmall
  rw [H.toHistory.event_output j] at hinner
  have hTE := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  set sc := ((records j).static b).neck.scale with hsc
  have hL : 0 < Real.sqrt (2 * sc) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) hspos)
  have hU : 0 < Real.sqrt (2 / sc) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) hspos)
  have hLU : Real.sqrt (2 * sc) * Real.sqrt (2 / sc) = 2 := by
    rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hspos.le),
      show 2 * sc * (2 / sc) = 2 * 2 by field_simp,
      Real.sqrt_mul_self (by norm_num)]
  have hL8 : Real.sqrt (2 * sc) ≤ Real.sqrt (8 * M) :=
    Real.sqrt_le_sqrt (by linarith only [hsM])
  have hsqrt8 : 0 ≤ Real.sqrt (8 * M) := Real.sqrt_nonneg _
  have hkey : Real.sqrt (2 * sc) * (Real.sqrt (2 / sc) * ‖xz.val‖ + dd) < Dcap := by
    have h1 : Real.sqrt (2 * sc) * dd ≤ Real.sqrt (8 * M) * dd :=
      mul_le_mul_of_nonneg_right hL8 hdd0
    have h2 : Real.sqrt (2 * sc) * (Real.sqrt (2 / sc) * ‖xz.val‖) ≤
        2 * DifferentialGeometry.Geometry.Neck.transitionEnd := by
      rw [← mul_assoc, hLU]
      exact mul_le_mul_of_nonneg_left hxzn (by norm_num)
    calc
      Real.sqrt (2 * sc) * (Real.sqrt (2 / sc) * ‖xz.val‖ + dd) =
          Real.sqrt (2 * sc) * (Real.sqrt (2 / sc) * ‖xz.val‖) +
            Real.sqrt (2 * sc) * dd := mul_add _ _ _
      _ ≤ 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) * dd := add_le_add h2 h1
      _ < Dcap := hwin
  have hxzD : ‖xz.val‖ < Dcap := by
    have h0 : 0 ≤ Real.sqrt (8 * M) * dd := mul_nonneg (Real.sqrt_nonneg _) hdd0
    linarith only [h0, hwin, hTE, hxzn]
  have hgap : Real.sqrt (2 / sc) * ‖xz.val‖ + dd < Dcap / Real.sqrt (2 * sc) := by
    rw [lt_div_iff₀ hL]
    simpa only [mul_comm] using hkey
  set r' := (Dcap / Real.sqrt (2 * sc) - (Real.sqrt (2 / sc) * ‖xz.val‖ + dd)) / 2 with hr'
  have hmargin : Real.sqrt (2 / sc) * ‖xz.val‖ + dd + r' < Dcap / Real.sqrt (2 * sc) := by
    rw [hr']
    linarith only [hgap]
  have hr'pos : 0 < r' := by
    rw [hr']
    linarith only [hgap]
  have hbd : ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius, ‖x.val‖ < p.modelRadius →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        (1 - p.modelAccuracy) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤
            w.windowMetric.inner x v v ∧
          w.windowMetric.inner x v v ≤
            (1 + p.modelAccuracy) * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v := by
    intro x hx v
    have hn := Geometry.Metric.metricDerivNorm_lt_of_sup_lt _ _ _ _ _ hsmall (Nat.zero_le _)
      (x := x) hx
    simpa only [SmoothRiemannianMetric.restrictOpen_inner] using
      Geometry.Metric.inner_bounds_of_metricDerivNorm_le
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius)) w.windowMetric x
        hn.le v
  have hacc0 := p.modelAccuracy_pos
  have hball := DifferentialGeometry.Geometry.Neck.window_ball_subset_image_ball_of_metric_bounds
    (H.toHistory.initialMetric j.succ) (D := p.modelRadius) (R := Dcap) (r := r')
    (by linarith only [hDstar, hDmodel])
    hL hU hdd0 ((records j).static b).window hlocW hinjW
    (fun x hx v => by
      obtain ⟨hlo, -⟩ := hbd x (hx.trans_le (hDstar.trans hDmodel)) v
      have hi := hinner x v v
      have hn := metric_inner_self_nonneg DifferentialGeometry.Geometry.Neck.metric x.val v
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) hspos.le)]
      nlinarith only [hlo, hi, hn, hacc, hspos])
    (fun x hx v => by
      obtain ⟨-, hup⟩ := hbd x (hx.trans_le (hDstar.trans hDmodel)) v
      have hi := hinner x v v
      have hn := metric_inner_self_nonneg DifferentialGeometry.Geometry.Neck.metric x.val v
      rw [Real.sq_sqrt (div_nonneg (by norm_num) hspos.le), div_mul_eq_mul_div,
        le_div_iff₀ hspos]
      nlinarith only [hup, hi, hn, hacc, hspos])
    xz hxzD (q) hnear hmargin
  have hcenter : q ∈
      riemannianBallOf (H.toHistory.initialMetric j.succ)
        (q) r' := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal r'
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr'pos
  obtain ⟨x, hxn, hxeq⟩ := hball hcenter
  exact ⟨x, hxn, hxeq⟩

theorem not_regularCrossing_of_not_mem_backwardSurvivorDomain (j : Fin H.eventCount)
    {q : (H.stage j.succ).Carrier}
    (hq : q ∉ H.toHistory.backwardSurvivorDomain j.castSucc j.succ j.castSucc_lt_succ.le) :
    ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.toHistory.event j).RegularCrossing p' q :=
  fun p' hp' => hq ⟨(BackwardPointTrace.singleton H.toHistory j.castSucc p').append q hp'⟩

theorem capWindowPoint_at_event_of_not_regularCrossing {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow) (j : Fin H.eventCount)
    {y : (H.stage j.succ).Carrier}
    (hy : ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.toHistory.event j).RegularCrossing p' y)
    {Dcap θ : ℝ} (hD : DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap + 1) (hθ : 0 ≤ θ) :
    H.CapWindowPoint records j.succ y (H.time j.succ) Dcap θ := by
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hy
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨x, hxn, hx⟩ := hcap zc
  refine ⟨j, le_rfl, BackwardPointTrace.singleton H.toHistory j.succ y, b, x,
    (BackwardPointTrace.singleton H.toHistory j.succ y).endpoint_eq.trans (hzc.trans hx.symm),
    hxn.trans_lt hD, ?_⟩
  rw [sub_self]
  exact mul_nonneg hθ (inv_nonneg.mpr ((records j).static b).neck.scale_pos.le)

theorem capWindowPoint_at_event_of_edist_le {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hcan : ∀ i b, ((records i).static b).hasCanonicalWindow)
    (hscale : ∀ i b z, ((records i).static b).neck.scale / 2 ≤
      metricScalarAt ((records i).static b).witness.metric (((records i).static b).witness.cap z))
    (hacc : p.modelAccuracy ≤ 1 / 2) (j : Fin H.eventCount)
    {y q : (H.stage j.succ).Carrier}
    (hq : ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.toHistory.event j).RegularCrossing p' q)
    {M dd Dcap θ : ℝ} (hM : metricScalarAt (H.initialMetric j.succ) q ≤ M)
    (hnear : riemannianEDistOf (H.initialMetric j.succ) q y ≤ ENNReal.ofReal dd)
    (hdd : 0 ≤ dd) (hwin : 2 * DifferentialGeometry.Geometry.Neck.transitionEnd + Real.sqrt (8 * M) * dd < Dcap)
    (hDmodel : Dcap ≤ p.modelRadius) (hθ : 0 ≤ θ) :
    H.CapWindowPoint records j.succ y (H.time j.succ) Dcap θ := by
  obtain ⟨b, zc, hzc⟩ := (records j).exists_cap_of_not_regularCrossing_target hq
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan j b
  obtain ⟨xz, hxzn, hxz⟩ := hcap zc
  have hspos : 0 < ((records j).static b).neck.scale := ((records j).static b).neck.scale_pos
  have hsM : ((records j).static b).neck.scale ≤ 4 * M := by
    have h2 : metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap zc) ≤ M := by
      rw [((records j).static b).scalar_eq, ← hzc, H.toHistory.event_output j]
      exact hM
    linarith [hscale j b zc]
  obtain ⟨x, hxn, hxeq⟩ := H.exists_window_point_of_edist_le records hcan hacc j b hsM le_rfl
    hDmodel xz hxzn y (by rw [hxz, ← hzc]; exact hnear) hdd hwin
  refine ⟨j, le_rfl, BackwardPointTrace.singleton H.toHistory j.succ y, b, x,
    (BackwardPointTrace.singleton H.toHistory j.succ y).endpoint_eq.trans hxeq.symm,
    by linarith, ?_⟩
  rw [sub_self]
  exact mul_nonneg hθ (inv_nonneg.mpr hspos.le)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
