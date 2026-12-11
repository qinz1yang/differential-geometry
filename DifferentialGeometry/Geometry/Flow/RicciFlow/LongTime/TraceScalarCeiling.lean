module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarControl.TimeLocal
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Asymptotics.Thresholds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlabThreshold

public section

section CeilingDifferentialInequality

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace

theorem scalar_le_two_mul_ceiling_trace
    {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {y : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) y)
    {Ctime : ℝ≥0} {qsel M : ℝ} (hM : 0 < M) (hqM : qsel ≤ M)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
      qsel < metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (H.stageMetric (H.activeStage v) s)
        (A.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ^ 2)
    (hscalar : metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ M)
    (htime : Ctime * M * ((t : ℝ) - a) ≤ 1 / 2) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        2 * M :=
  BackwardPointTrace.scalar_le_two_mul_of_time_local_derivative_control hat A hM
    (fun v hav hvt h1 h2 hR => hbound v hav hvt h1 h2 (hqM.trans_lt hR)) hscalar htime

theorem scalar_le_two_mul_ceiling_trace_scaled
    {H : EventData.ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t)
    {y : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) y)
    {Ctime : ℝ≥0} {Rs Cg Cball Qb T : ℝ} (hRs : 0 < Rs) (hQb : max (max Cball Cg) 1 ≤ Qb)
    (hbound : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
      Cg * Rs < metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (H.stageMetric (H.activeStage v) s)
        (A.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ^ 2)
    (hscalar : metricScalarAt (H.stageMetric (H.activeStage t) t) y ≤ Cball * Rs)
    (hdepth : (t : ℝ) - a ≤ T / Rs) (hstep : 2 * Ctime * Qb * T ≤ 1) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      metricScalarAt (H.stageMetric (H.activeStage v) v)
        (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
        2 * (Qb * Rs) := by
  have hQ1 : 1 ≤ Qb := (le_max_right _ _).trans hQb
  have hCg : Cg ≤ Qb := ((le_max_right _ _).trans (le_max_left _ _)).trans hQb
  have hCb : Cball ≤ Qb := ((le_max_left _ _).trans (le_max_left _ _)).trans hQb
  refine scalar_le_two_mul_ceiling_trace hat A (mul_pos (by linarith) hRs)
    (mul_le_mul_of_nonneg_right hCg hRs.le) hbound
    (hscalar.trans (mul_le_mul_of_nonneg_right hCb hRs.le)) ?_
  have hCQ : 0 ≤ (Ctime : ℝ) * (Qb * Rs) := mul_nonneg Ctime.coe_nonneg (by nlinarith)
  have h1 : (Ctime : ℝ) * (Qb * Rs) * ((t : ℝ) - a) ≤ Ctime * (Qb * Rs) * (T / Rs) :=
    mul_le_mul_of_nonneg_left hdepth hCQ
  have h2 : (Ctime : ℝ) * (Qb * Rs) * (T / Rs) = (2 * Ctime * Qb * T) / 2 := by
    field_simp
  linarith

end BackwardPointTrace

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end CeilingDifferentialInequality

section TraceDerivativeBound

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.timeFootprint_of_hgood_stopped {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (Kh : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) Kh.horizon} (haT : aSeed ≤ Tn)
    (hsT : σ ≤ Tn) (has : aSeed ≤ σ) {p : (Kh.stageAt Tn).Carrier}
    (seedTrace : BackwardPointTrace Kh (Kh.activeStage aSeed) (Kh.activeStage Tn)
      (Kh.activeStage_mono haT) p)
    (y : (Kh.stageAt σ).Carrier) (R L : ℝ)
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
    {a t : Icc (0 : ℝ) Kh.horizon} (hat : a ≤ t) (htσ : t ≤ σ) (haS : aSeed ≤ a)
    (haL : (σ : ℝ) - L ^ 2 / R ≤ a) {z : (Kh.stageAt t).Carrier}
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
      Kh.time (Kh.activeStage v) < (v : ℝ) → (v : ℝ) < Kh.horizon →
      Cg * R < metricScalarAt (Kh.stageMetric (Kh.activeStage v) v)
        (A.point (Kh.activeStage v) (Kh.activeStage_mono hav) (Kh.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (Kh.stageMetric (Kh.activeStage v) s)
        (A.point (Kh.activeStage v) (Kh.activeStage_mono hav)
          (Kh.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        Ctime' * metricScalarAt (Kh.stageMetric (Kh.activeStage v) v)
          (A.point (Kh.activeStage v) (Kh.activeStage_mono hav) (Kh.activeStage_mono hvt)) ^ 2 :=
  fun v hav hvt h1 h2 hR =>
    (hgood v (haS.trans hav) (hvt.trans htσ) (haL.trans hav) _ (hstop v hav hvt) hR.le).2 h1 h2

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.timeFootprint_sameSlab_of_hdistW {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg : ℝ}
    (Kh : ℕ → EventData.ObservedHistory.{u}) (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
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
            ENNReal.ofReal (L n / Real.sqrt (R n))) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (a : Icc (0 : ℝ) (Kh n).horizon) (haσ : a ≤ σ n), (σ n : ℝ) - T / R n ≤ a →
        (Kh n).activeStage a = (Kh n).activeStage (σ n) →
      ∀ A : BackwardPointTrace (Kh n) ((Kh n).activeStage a) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono haσ) x,
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : a ≤ v) (hvt : v ≤ σ n),
        (Kh n).time ((Kh n).activeStage v) < (v : ℝ) → (v : ℝ) < (Kh n).horizon →
        Cg * R n < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (A.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
            ((Kh n).activeStage_mono hvt)) →
        |derivWithin (fun s => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) s)
          (A.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
            ((Kh n).activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
          Ctime' * metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (A.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono hvt)) ^ 2 := by
  intro D T hD hT
  filter_upwards [DifferentialGeometry.Analysis.eventually_le_sq_and_le_of_tendsto_atTop hL T D, hwin T hT, hdistW D T hD hT]
    with n hsc hw hd
  intro x hx a haσ hTa hact A
  have haS : aSeed n ≤ a := show (aSeed n : ℝ) ≤ a from hw.trans hTa
  have hLT : (σ n : ℝ) - L n ^ 2 / R n ≤ (σ n : ℝ) - T / R n :=
    sub_le_sub_left (div_le_div_of_nonneg_right hsc.1 (hR n).le) _
  refine EventData.ObservedHistory.timeFootprint_of_hgood_stopped (Kh n) (haT n) (hsT n) (has n) (seedTrace n) (y n)
    (R n) (L n) (hgood n) haσ le_rfl haS (hLT.trans hTa) A ?_
  intro v hav hvt
  have hvact : (Kh n).activeStage v = (Kh n).activeStage (σ n) :=
    le_antisymm ((Kh n).activeStage_mono hvt) (hact ▸ (Kh n).activeStage_mono hav)
  exact hd x hx v (haS.trans hav) hvt (hTa.trans hav) hvact
    (A.restrictFirst ((Kh n).activeStage_mono hav) ((Kh n).activeStage_mono hvt))

end ObservedHistory

namespace RetainedCoreHistory

theorem timeFootprint_of_eventSlabsDerivative (K : RetainedCoreHistory.{u}) {Ccap : ℝ≥0}
    {q : ℝ} {k : Fin (K.eventCount + 1)} (hJ9 : K.EventSlabsDerivative Ccap q k)
    {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t)
    {z : (K.toHistory.stageAt t).Carrier}
    (A : BackwardPointTrace K.toHistory (K.toHistory.activeStage a) (K.toHistory.activeStage t)
      (K.toHistory.activeStage_mono hat) z) :
    ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      K.toHistory.activeStage v < k →
      K.toHistory.time (K.toHistory.activeStage v) < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
      q < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) s)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        Ccap * metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
          (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
            (K.toHistory.activeStage_mono hvt)) ^ 2 := by
  intro v hav hvt hvk h1 _
  have hne : K.toHistory.activeStage v ≠ Fin.last K.eventCount :=
    ne_of_lt (hvk.trans_le (Fin.le_last k))
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne
  have hvs := EventData.ObservedHistory.lt_time_succ_of_activeStage_eq K.toHistory v i hi.symm
  have key : ∀ (m : Fin (K.eventCount + 1)) (hm : i.castSucc = m)
      (hfm : K.toHistory.activeStage a ≤ m) (hml : m ≤ K.toHistory.activeStage t),
      K.toHistory.time m < v →
      q < metricScalarAt (K.toHistory.stageMetric m v) (A.point m hfm hml) →
      |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric m s) (A.point m hfm hml))
          (Iic (v : ℝ)) v| ≤
        Ccap * metricScalarAt (K.toHistory.stageMetric m v) (A.point m hfm hml) ^ 2 := by
    intro m hm hfm hml hm1 hR
    subst hm
    simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at hR ⊢
    exact hJ9 i (hi ▸ hvk) (A.point i.castSucc hfm hml) v ⟨hm1, hvs⟩ hR
  exact key _ hi _ _ h1

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem eventSlabsDerivative_rescaled_upto {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g)
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = S.tower) (n : ℕ) {c : ℝ}
    (hc : 0 < c) :
    ((F.tower.history n).rescale c hc).EventSlabsDerivative C.Ctime
      (c * qcanSup S ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount)))
      (Fin.last _) :=
  RetainedCoreHistory.eventSlabsDerivative_rescale (F.tower.history n) hc
    (eventSlabsDerivative_qcanSup_upto S εcut Dcut mcut W hshift hoffset F hTower n
      (Fin.last _))

end DifferentialGeometry.RicciFlow.LongTime
end
end TraceDerivativeBound

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped NNReal Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_le_two_mul_stopped_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb T : ℝ}
    (Kh : EventData.ObservedHistory.{u}) {Tn aSeed σ : Icc (0 : ℝ) Kh.horizon} (haT : aSeed ≤ Tn)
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
  BackwardPointTrace.scalar_le_two_mul_ceiling_trace_scaled hat A hR hQb
    (EventData.ObservedHistory.timeFootprint_of_hgood_stopped Kh haT hsT has seedTrace y R L hgood hat htσ haS haL A
      hstop) hz hdepth hstep

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_le_two_mul_sameSlab_ceiling {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {Cg Cball Qb : ℝ}
    (Kh : ℕ → EventData.ObservedHistory.{u}) (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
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
  filter_upwards [EventData.ObservedHistory.timeFootprint_sameSlab_of_hdistW Kh Tn aSeed σ haT hsT has p seedTrace y
    R L hR hL hgood hwin hdistW D T hD hT] with n hn
  intro x hx hxR a haσ hTa hact A
  have hdepth : (σ n : ℝ) - a ≤ T / R n := by linarith
  exact BackwardPointTrace.scalar_le_two_mul_ceiling_trace_scaled haσ A (hR n) hQb
    (hn x hx a haσ hTa hact A) hxR hdepth hstep

end ObservedHistory

namespace RetainedCoreHistory

theorem scalar_le_two_mul_eventSlabs_maxCeiling (K : RetainedCoreHistory.{u})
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
  refine BackwardPointTrace.scalar_le_two_mul_ceiling_trace hat A hM (le_max_right _ _)
    (fun v hav hvt => K.timeFootprint_of_eventSlabsDerivative hJ9 hat A v hav hvt
      ((K.toHistory.activeStage_mono hvt).trans_lt htk))
    (hz.trans ((mul_le_mul_of_nonneg_right hCb hRs.le).trans (le_max_left _ _))) htime

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

end DifferentialGeometry.RicciFlow.LongTime
