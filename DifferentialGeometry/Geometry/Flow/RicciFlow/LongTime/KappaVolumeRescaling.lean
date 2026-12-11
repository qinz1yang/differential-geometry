module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallCurvatureNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleComposition
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable (K : Surgery.Topology.RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.uncastRescale (v : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (z : ((K.rescale c hc).toHistory.stageAt v).Carrier) :
    (K.toHistory.stageAt (K.unscaleTime hc v)).Carrier :=
  cast (congrArg (fun j => (K.stage j).Carrier) (K.activeStage_unscale hc v)) z

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.heq_uncastRescale (v : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (z : ((K.rescale c hc).toHistory.stageAt v).Carrier) :
    HEq (K.uncastRescale hc v z) z :=
  cast_heq _ _

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.castRescale_surj (v : Icc (0 : ℝ) K.toHistory.horizon)
    (xS : ((K.rescale c hc).toHistory.stageAt (K.rescaleTime hc v)).Carrier) :
    ∃ x, K.castRescale hc v x = xS :=
  ⟨cast (congrArg (fun j => (K.stage j).Carrier) (K.activeStage_rescaleTime hc v)) xS, by
    unfold Surgery.Topology.RetainedCoreHistory.castRescale
    exact (cast_cast _ _ _).trans (cast_eq _ _)⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.ball_of_castRescale (v : Icc (0 : ℝ) K.toHistory.horizon)
    (p x : (K.toHistory.stageAt v).Carrier) {ρ : ℝ}
    (hx : K.castRescale hc v x ∈ riemannianBallOf ((K.rescale c hc).toHistory.stageMetric
        ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
        (K.rescaleTime hc v)) (K.castRescale hc v p) (ρ / Real.sqrt c)) :
    x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage v) v) p ρ := by
  have h1 : riemannianEDistOf ((K.rescale c hc).toHistory.stageMetric
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
      (K.rescaleTime hc v)) (K.castRescale hc v p) (K.castRescale hc v x) <
      ENNReal.ofReal (ρ / Real.sqrt c) := hx
  rw [K.edist_castRescale hc v p x] at h1
  change riemannianEDistOf _ p x < ENNReal.ofReal ρ
  have hs : 0 < Real.sqrt c⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  have heq : ENNReal.ofReal (ρ / Real.sqrt c) =
      ENNReal.ofReal (Real.sqrt c⁻¹) * ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_mul hs.le, Real.sqrt_inv, div_eq_mul_inv, mul_comm]
  rw [heq] at h1
  by_contra hn
  exact absurd h1 (not_lt.mpr (mul_le_mul' le_rfl (not_lt.mp hn)))

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.traceOfRescaleAt {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t)
    {x : (K.toHistory.stageAt t).Carrier}
    (B : Surgery.Topology.BackwardPointTrace (K.rescale c hc).toHistory
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a))
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t))
      ((K.rescale c hc).toHistory.activeStage_mono (K.rescaleTime_mono hc hat))
      (K.castRescale hc t x)) :
    Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage a) (K.toHistory.activeStage t)
      (K.toHistory.activeStage_mono hat) x :=
  backwardPointTraceCast (Hh := K.toHistory) (K.activeStage_rescaleTime hc a)
    (K.activeStage_rescaleTime hc t) (K.heq_castRescale hc t x)
    (K.traceOfRescale c hc B)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.traceOfRescaleAt_point {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t)
    {x : (K.toHistory.stageAt t).Carrier}
    (B : Surgery.Topology.BackwardPointTrace (K.rescale c hc).toHistory
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a))
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t))
      ((K.rescale c hc).toHistory.activeStage_mono (K.rescaleTime_mono hc hat))
      (K.castRescale hc t x))
    (j : Fin (K.eventCount + 1)) (h1 : K.toHistory.activeStage a ≤ j)
    (h2 : j ≤ K.toHistory.activeStage t)
    (h1' : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a) ≤ j)
    (h2' : j ≤ (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t)) :
    (K.traceOfRescaleAt hc hat B).point j h1 h2 = B.point j h1' h2' :=
  trace_transfer_point (Hh := K.toHistory) (K.activeStage_rescaleTime hc a)
    (K.activeStage_rescaleTime hc t) (K.heq_castRescale hc t x)
    (K.traceOfRescale c hc B) j h1 h2

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.isRmControlled_of_rescale {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t)
    {x : (K.toHistory.stageAt t).Carrier}
    (B : Surgery.Topology.BackwardPointTrace (K.rescale c hc).toHistory
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a))
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t))
      ((K.rescale c hc).toHistory.activeStage_mono (K.rescaleTime_mono hc hat))
      (K.castRescale hc t x)) {b : ℝ}
    (hB : B.isRmControlled (hat := K.rescaleTime_mono hc hat) b) :
    (K.traceOfRescaleAt hc hat B).isRmControlled (hat := hat) (b * Real.sqrt c) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hb : b * Real.sqrt c / Real.sqrt c = b := mul_div_cancel_right₀ b hs.ne'
  have ha := K.activeStage_rescaleTime hc a
  have ht := K.activeStage_rescaleTime hc t
  refine ⟨fun s hs1 hs2 => ?_, fun i hf hl => ?_⟩
  · have hs1' : K.rescaleTime hc a ≤ K.rescaleTime hc s := K.rescaleTime_mono hc hs1
    have hs2' : K.rescaleTime hc s ≤ K.rescaleTime hc t := K.rescaleTime_mono hc hs2
    have h1' : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a) ≤
        K.toHistory.activeStage s := ha.le.trans (K.toHistory.activeStage_mono hs1)
    have h2' : K.toHistory.activeStage s ≤
        (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t) :=
      (K.toHistory.activeStage_mono hs2).trans ht.ge
    have key : ∀ (j : Fin (K.eventCount + 1))
        (_ : j = (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc s))
        (h1 : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a) ≤ j)
        (h2 : j ≤ (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t)),
        b ^ 4 * normSq0S ((K.rescale c hc).toHistory.stageMetric j (K.rescaleTime hc s))
            (B.point j h1 h2) 4
            (metricRm04At ((K.rescale c hc).toHistory.stageMetric j
              (K.rescaleTime hc s)) (B.point j h1 h2)) ≤ 1 := by
      intro j hj h1 h2
      subst hj
      exact hB.1 _ hs1' hs2'
    have e := K.weighted_stage_rescale hc (K.toHistory.activeStage s)
      (K.rescaleTime hc s) (b * Real.sqrt c) (B.point (K.toHistory.activeStage s) h1' h2')
    rw [K.mul_rescaleTime hc s] at e
    rw [K.traceOfRescaleAt_point hc hat B _ _ _ h1' h2', ← e, hb]
    exact key _ (K.activeStage_rescaleTime hc s).symm h1' h2'
  · have hf' : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc a) ≤
        i.castSucc := ha.le.trans hf
    have hl' : i.succ ≤ (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t) :=
      hl.trans ht.ge
    intro xO
    have hx : HEq (⟨B.point i.castSucc hf' (i.castSucc_lt_succ.le.trans hl'),
        (B.crossing i hf' hl').mem_terminalRegularRegion
          ((K.rescale c hc).toHistory.event i)⟩ :
          ((K.toHistory.event i).incoming.rescale c hc).terminalRegularOpen) xO :=
      DifferentialGeometry.heq_of_opens_val ((K.toHistory.event i).incoming.rescale_terminalRegularOpen c hc)
        _ _ (K.traceOfRescaleAt_point hc hat B _ _ _ hf'
          (i.castSucc_lt_succ.le.trans hl')).symm
    rw [← DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.weighted_rm_sq_rescale (K.toHistory.event i).terminal c hc
      (b * Real.sqrt c) _ xO hx, hb]
    exact hB.2 i hf' hl'

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.ctrl_of_rescale (v : Icc (0 : ℝ) K.toHistory.horizon)
    (z : (K.toHistory.stageAt v).Carrier) {b : ℝ}
    (h : (K.rescale c hc).toHistory.isParabolicallyRmControlledBall (K.rescaleTime hc v)
      (K.castRescale hc v z) b) :
    K.toHistory.isParabolicallyRmControlledBall v z (b * Real.sqrt c) := by
  obtain ⟨hb, a', hat', ha', htr⟩ := h
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  obtain ⟨a, rfl⟩ : ∃ a, K.rescaleTime hc a = a' :=
    ⟨K.unscaleTime hc a', K.rescale_unscaleTime hc a'⟩
  have hat : a ≤ v := (div_le_div_iff_of_pos_right hc).mp
    (show (a : ℝ) / c ≤ (v : ℝ) / c from hat')
  refine ⟨mul_pos hb hs, a, hat, ?_, fun x hx => ?_⟩
  · have ha'' : (a : ℝ) / c = (v : ℝ) / c - b ^ 2 := ha'
    rw [div_eq_iff hc.ne'] at ha''
    rw [ha'', sub_mul, div_mul_cancel₀ _ hc.ne', mul_pow, Real.sq_sqrt hc.le]
  · have hx' : K.castRescale hc v x ∈ riemannianBallOf
        ((K.rescale c hc).toHistory.stageMetric
          ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
          (K.rescaleTime hc v)) (K.castRescale hc v z) b := by
      have h := K.ball_castRescale hc v z x hx
      rwa [mul_div_cancel_right₀ _ hs.ne'] at h
    obtain ⟨B, hB⟩ := htr _ hx'
    exact ⟨K.traceOfRescaleAt hc hat B, K.isRmControlled_of_rescale hc hat B hB⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.le_ballVolume_scale_castRescale {K : Surgery.Topology.RetainedCoreHistory.{u}} {c : ℝ} (hc : 0 < c)
    {v : Icc (0 : ℝ) K.toHistory.horizon}
    {z : (K.toHistory.stageAt v).Carrier} {Ro : ℝ} (hRo : 0 < Ro) (hR : 0 < c * Ro)
    {κ ϱ : ℝ} :
    ENNReal.ofReal (κ * ϱ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (c * Ro) hR
        ((K.rescale c hc).toHistory.stageMetric
          ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
          (K.rescaleTime hc v))) (K.castRescale hc v z) ϱ ↔
      ENNReal.ofReal (κ * ϱ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric Ro hRo
        (K.toHistory.stageMetric (K.toHistory.activeStage v) v)) z ϱ := by
  have hmetric := (K.rescale_stage_metric c hc
    ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
    (K.rescaleTime hc v)).trans
    (congrArg (fun t => scaleMetric c⁻¹ (inv_pos.mpr hc)
      (K.toHistory.stageMetric
        ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v)) t))
      (K.mul_rescaleTime hc v))
  have hmetric' : scaleMetric (c * Ro) hR ((K.rescale c hc).toHistory.stageMetric
      ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v))
      (K.rescaleTime hc v)) = scaleMetric Ro hRo (K.toHistory.stageMetric
        ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v)) v) := by
    rw [hmetric]
    exact DifferentialGeometry.Geometry.scaleMetric_mul_inv _ hc hRo hR
  rw [hmetric']
  exact carrier_transfer (S := K.stage)
    (Pr := fun j w => ENNReal.ofReal (κ * ϱ ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric Ro hRo (K.toHistory.stageMetric j v)) w ϱ)
    (K.activeStage_rescaleTime hc v) (K.heq_castRescale hc v z)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.volume_rescale (t : Icc (0 : ℝ) K.toHistory.horizon)
    (p : (K.toHistory.stageAt t).Carrier) {Ro : ℝ} (hRo : 0 < Ro) {κ D L B : ℝ}
    (hO : ∀ x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t) p
        (D / Real.sqrt Ro),
      ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hvt : v ≤ t), (t : ℝ) - B / Ro ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace K.toHistory (K.toHistory.activeStage v)
        (K.toHistory.activeStage t) (K.toHistory.activeStage_mono hvt) x,
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
        K.toHistory.isParabolicallyRmControlledBall v
          (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt))
          (ϱ / Real.sqrt Ro) →
        ENNReal.ofReal (κ * ϱ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric Ro hRo (K.toHistory.stageMetric (K.toHistory.activeStage v) v))
            (tr.point (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) ϱ)
    (s : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon)
    (y : ((K.rescale c hc).toHistory.stageAt s).Carrier) {R : ℝ} (hR : 0 < R)
    (hs : K.rescaleTime hc t = s) (hy : HEq (K.castRescale hc t p) y)
    (hRR : c * Ro = R) :
    ∀ x ∈ riemannianBallOf ((K.rescale c hc).toHistory.stageMetric
        ((K.rescale c hc).toHistory.activeStage s) s) y (D / Real.sqrt R),
    ∀ (v : Icc (0 : ℝ) (K.rescale c hc).toHistory.horizon) (hvt : v ≤ s), (s : ℝ) - B / R ≤ v →
    ∀ tr : Surgery.Topology.BackwardPointTrace (K.rescale c hc).toHistory
      ((K.rescale c hc).toHistory.activeStage v) ((K.rescale c hc).toHistory.activeStage s)
      ((K.rescale c hc).toHistory.activeStage_mono hvt) x,
    ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
      (K.rescale c hc).toHistory.isParabolicallyRmControlledBall v
        (tr.point ((K.rescale c hc).toHistory.activeStage v) le_rfl
          ((K.rescale c hc).toHistory.activeStage_mono hvt)) (ϱ / Real.sqrt R) →
      ENNReal.ofReal (κ * ϱ ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric R hR ((K.rescale c hc).toHistory.stageMetric
          ((K.rescale c hc).toHistory.activeStage v) v))
          (tr.point ((K.rescale c hc).toHistory.activeStage v) le_rfl
            ((K.rescale c hc).toHistory.activeStage_mono hvt)) ϱ := by
  subst hs hRR
  obtain rfl := eq_of_heq hy
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsR : Real.sqrt (c * Ro) = Real.sqrt c * Real.sqrt Ro := Real.sqrt_mul hc.le Ro
  intro x' hx' v' hvt' hv' tr ϱ hϱ hϱL hball
  obtain ⟨x, rfl⟩ := K.castRescale_surj hc t x'
  obtain ⟨v, rfl⟩ : ∃ v, K.rescaleTime hc v = v' :=
    ⟨K.unscaleTime hc v', K.rescale_unscaleTime hc v'⟩
  have hvt : v ≤ t := (div_le_div_iff_of_pos_right hc).mp
    (show (v : ℝ) / c ≤ (t : ℝ) / c from hvt')
  have hv : (t : ℝ) - B / Ro ≤ v := by
    have h : (t : ℝ) / c - B / (c * Ro) ≤ (v : ℝ) / c := hv'
    have e : B / (c * Ro) = B / Ro / c := by rw [div_div, mul_comm]
    rw [e, ← sub_div] at h
    exact (div_le_div_iff_of_pos_right hc).mp h
  have hx : x ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage t) t) p
      (D / Real.sqrt Ro) := by
    refine K.ball_of_castRescale hc t p x ?_
    have e : D / Real.sqrt Ro / Real.sqrt c = D / Real.sqrt (c * Ro) := by
      rw [hsR, div_div, mul_comm]
    rw [e]
    exact hx'
  have h1' : (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v) ≤
      K.toHistory.activeStage v := (K.activeStage_rescaleTime hc v).le
  have h2' : K.toHistory.activeStage v ≤
      (K.rescale c hc).toHistory.activeStage (K.rescaleTime hc t) :=
    (K.toHistory.activeStage_mono hvt).trans (K.activeStage_rescaleTime hc t).ge
  have hpt : tr.point ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v)) le_rfl
      ((K.rescale c hc).toHistory.activeStage_mono hvt') =
      K.castRescale hc v ((K.traceOfRescaleAt hc hvt tr).point
        (K.toHistory.activeStage v) le_rfl (K.toHistory.activeStage_mono hvt)) := by
    have h1 : HEq ((K.traceOfRescaleAt hc hvt tr).point (K.toHistory.activeStage v) le_rfl
        (K.toHistory.activeStage_mono hvt))
        (tr.point ((K.rescale c hc).toHistory.activeStage (K.rescaleTime hc v)) le_rfl
          ((K.rescale c hc).toHistory.activeStage_mono hvt')) := by
      rw [K.traceOfRescaleAt_point hc hvt tr _ _ _ h1' h2']
      exact DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq tr (K.activeStage_rescaleTime hc v).symm _ _ _ _
    exact eq_of_heq (h1.symm.trans (K.heq_castRescale hc v _).symm)
  rw [hpt] at hball ⊢
  have hctrl := K.ctrl_of_rescale hc v _ hball
  have e : ϱ / Real.sqrt (c * Ro) * Real.sqrt c = ϱ / Real.sqrt Ro := by
    rw [hsR]
    field_simp
  rw [e] at hctrl
  exact (Surgery.Topology.RetainedCoreHistory.le_ballVolume_scale_castRescale hc hRo hR).mpr
    (hO x hx v hvt hv (K.traceOfRescaleAt hc hvt tr) ϱ hϱ hϱL hctrl)

end RetainedCoreHistory

theorem hvolK_of_orig {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (σ : ∀ n, Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((Ho n).rescale (c n) (hc n)).toHistory.stageAt (σ n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n) {κ : ℝ}
    (hO : ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Ho n).toHistory.stageMetric
          ((Ho n).toHistory.activeStage ((Ho n).unscaleTime (hc n) (σ n)))
          ((Ho n).unscaleTime (hc n) (σ n)))
          ((Ho n).uncastRescale (hc n) (σ n) (y n)) (D / Real.sqrt (R n / c n)),
      ∀ (v : Icc (0 : ℝ) (Ho n).toHistory.horizon) (hvt : v ≤ (Ho n).unscaleTime (hc n) (σ n)),
        (((Ho n).unscaleTime (hc n) (σ n) : Icc (0 : ℝ) (Ho n).toHistory.horizon) : ℝ) -
          B / (R n / c n) ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Ho n).toHistory ((Ho n).toHistory.activeStage v)
        ((Ho n).toHistory.activeStage ((Ho n).unscaleTime (hc n) (σ n)))
        ((Ho n).toHistory.activeStage_mono hvt) x,
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
        (Ho n).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((Ho n).toHistory.activeStage v) le_rfl ((Ho n).toHistory.activeStage_mono hvt))
          (ϱ / Real.sqrt (R n / c n)) →
        ENNReal.ofReal (κ * ϱ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (R n / c n) (div_pos (hRpos n) (hc n))
            ((Ho n).toHistory.stageMetric ((Ho n).toHistory.activeStage v) v))
            (tr.point ((Ho n).toHistory.activeStage v) le_rfl
              ((Ho n).toHistory.activeStage_mono hvt)) ϱ) :
    ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
          (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon) (hvt : v ≤ σ n),
        (σ n : ℝ) - B / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace ((Ho n).rescale (c n) (hc n)).toHistory
        (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v)
        (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n))
        (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hvt) x,
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
        ((Ho n).rescale (c n) (hc n)).toHistory.isParabolicallyRmControlledBall v
          (tr.point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl
            (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hvt))
          (ϱ / Real.sqrt (R n)) →
        ENNReal.ofReal (κ * ϱ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (R n) (hRpos n)
            (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
              (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) v))
            (tr.point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl
              (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hvt)) ϱ := by
  intro D L B hD hL hB
  exact (hO D L B hD hL hB).mono fun n hn =>
    (Ho n).volume_rescale (hc n) _ _ (div_pos (hRpos n) (hc n)) hn (σ n) (y n) (hRpos n)
      ((Ho n).rescale_unscaleTime (hc n) (σ n))
      (((Ho n).heq_castRescale (hc n) _ _).trans
        ((Ho n).heq_uncastRescale (hc n) (σ n) (y n)))
      (mul_div_cancel₀ (R n) (hc n).ne')

theorem volume_lower_bound_of_rescaled_history {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n)
    (σ : ∀ n, Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((Ho n).rescale (c n) (hc n)).toHistory.stageAt (σ n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (d : DifferentialGeometry.RicciFlow.LongTime.NoncollapsedCanonicalHypotheses (fun n => (Ho n).toHistory)
      (fun n => (Ho n).unscaleTime (hc n) (σ n))
      (fun n => (Ho n).uncastRescale (hc n) (σ n) (y n)) (fun n => R n / c n)
      (fun n => div_pos (hRpos n) (hc n))) :
    0 < d.kappa ∧ ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
          (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon) (hvt : v ≤ σ n),
        (σ n : ℝ) - B / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace ((Ho n).rescale (c n) (hc n)).toHistory
        (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v)
        (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n))
        (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hvt) x,
      ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
        ((Ho n).rescale (c n) (hc n)).toHistory.isParabolicallyRmControlledBall v
          (tr.point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl
            (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hvt))
          (ϱ / Real.sqrt (R n)) →
        ENNReal.ofReal (d.kappa * ϱ ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric (R n) (hRpos n)
            (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
              (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) v))
            (tr.point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl
              (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hvt)) ϱ :=
  ⟨d.kappa_pos, hvolK_of_orig hc σ y R hRpos d.volume_ge⟩

end DifferentialGeometry.RicciFlow.LongTime
