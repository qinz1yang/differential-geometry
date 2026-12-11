module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundedBackwardTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedChainRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreConsequences
public import DifferentialGeometry.Geometry.Metric.Distance.ScaledBallFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceLeftWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRiemannCurvatureFromScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarControl.TimeLocal

public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
section

universe u

theorem rmBounded_or_born_on_ball_of_pointwise_control (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hSL1 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ,
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 : ℝ, 4 ≤ H0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ lam0 β0 : ℝ, 0 < lam0 ∧ 0 < β0 ∧
        ∀ m : ℝ, 1 / 2 ≤ m → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        let ell := (lam0 / (m + 1)) / Real.sqrt Q
        let β := β0 / (m + 1)
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        r < q.neckRadius t →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ x : (H.stageAt t).Carrier,
          metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ m * Q →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≤ ENNReal.ofReal (d0 * r) →
        (∃ (a : Icc (0 : ℝ) H.horizon) (haa : aSeed ≤ a) (hat : a ≤ t),
          (a : ℝ) = (t : ℝ) - β / Q ∧ Q * ((t : ℝ) - a) = β ∧
          ∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
            (H.activeStage_mono hat) x,
          let A := seedTrace.restrictFirst (H.activeStage_mono haa) (H.activeStage_mono hat)
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hat) B v hav hvt < ENNReal.ofReal ((d0 + Δ) * r) ∧
              A.pairEDist (hat := hat) B v hav hvt ≤
                ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11)))
                    ((params.modelRadius - (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)) /
                      (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) ^ 2)))
                    (4 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) *
                      (DifferentialGeometry.Geometry.Neck.transitionEnd + 13))) ^ (2 * n₀) *
                  (A.pairEDist (hat := hat) B t hat le_rfl +
                    ENNReal.ofReal ((8 / ell) * ((t : ℝ) - v)))) ∨
        ∃ (u : Icc (0 : ℝ) H.horizon) (hau : aSeed ≤ u) (hut : u ≤ t),
          (t : ℝ) - β / Q < u ∧
          ∃ e : Fin H.eventCount, H.time e.succ = (u : ℝ) ∧ e.succ = H.activeStage u ∧
          ∃ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
            (H.activeStage_mono hut) x,
          (let A := seedTrace.restrictFirst (H.activeStage_mono hau) (H.activeStage_mono hut)
           ∀ (v : Icc (0 : ℝ) H.horizon) (huv : u ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hut) B v huv hvt < ENNReal.ofReal ((d0 + Δ) * r)) ∧
          ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
            HEq (((records n e).static b).window z)
              (B.point (H.activeStage u) le_rfl (H.activeStage_mono hut)) ∧
            ((records n e).static b).neck.scale ≤ 4 * (m * Q)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 m0 : ℝ, 4 ≤ H0 ∧ 1 / 2 ≤ m0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ β0 : ℝ, 0 < β0 ∧
        ∀ m : ℝ, m0 ≤ m → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        let Km := 2 * Real.sqrt 3 * ((2 * m) / 2 + max (2 * m) (2 * Real.exp 4))
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        r < q.neckRadius t →
        ∀ (y : (H.stageAt t).Carrier) (Rad dCenter : ℝ), 0 < Rad → 0 ≤ dCenter →
          dCenter + Rad / Real.sqrt H0 ≤ d0 →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p y ≤
            ENNReal.ofReal (dCenter * r) →
        let U := riemannianBallOf (H.stageMetric (H.activeStage t) t) y (Rad / Real.sqrt Q)
        (∀ x ∈ U, metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ m * Q) →
        0 < Rad / Real.sqrt Q ∧ 0 < (β0 / (m + 1)) / Q ∧
        ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), (a : ℝ) = (t : ℝ) - (β0 / (m + 1)) / Q ∧
          ∀ x ∈ U,
            (∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
                (H.activeStage_mono hat) x, B.isRmBoundedBy (hat := hat) (Km * Q)) ∨
            ∃ (u : Icc (0 : ℝ) H.horizon) (hut : u ≤ t), a < u ∧
              ∃ e : Fin H.eventCount, H.time e.succ = (u : ℝ) ∧ e.succ = H.activeStage u ∧
              ∃ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
                  (H.activeStage_mono hut) x,
                B.isRmBoundedBy (hat := hut) (Km * Q) ∧
                ∃ (b : (H.event e).RetainedBoundaryIndex)
                  (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
                  ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
                  HEq (((records n e).static b).window z)
                    (B.point (H.activeStage u) le_rfl (H.activeStage_mono hut)) ∧
                  ((records n e).static b).neck.scale ≤ 4 * (m * Q) := by
  obtain ⟨ε₀, hε₀, n₀, hpoint⟩ := hSL1
  obtain ⟨a₀, ha₀, hHI⟩ := exists_history_pinching_of_records P g
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb params records hmR hmO hmA
    hpar hcanW hold hdel hrec Afac hA
  obtain ⟨KG, TG, _hKG, _hTG, hGood⟩ :=
    seedGoodWindow_of_timeCore hb (zero_lt_one.trans hA)
  obtain ⟨H0, hH0, hpointA⟩ := hpoint S F q hTower hdiag hacc hrad hord hb params records hmR
    hmO hmA hpar hcanW hold hdel hrec Afac hA
  have hHpos : 0 < H0 := by linarith only [hH0]
  let m0 : ℝ := max (1 / 2) (1 + 10000 * KG / H0)
  refine ⟨H0, m0, hH0, le_max_left _ _, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨lam0, βold, _hlam0, hβold, hpointM⟩ := hpointA d0 Δ γ hd0 hΔ hγ hbuffer
  let β0 : ℝ := min βold (min (H0 / 4) (1 / (4 * ((Ctime : ℝ) + 1))))
  have hβ0 : 0 < β0 := by dsimp [β0]; positivity
  have hβoldle : β0 ≤ βold := min_le_left _ _
  have hβH : β0 ≤ H0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hβtime : (Ctime : ℝ) * β0 ≤ 1 / 4 := by
    have h := (min_le_right βold _).trans
      (min_le_right (H0 / 4) (1 / (4 * ((Ctime : ℝ) + 1))))
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * ((Ctime : ℝ) + 1))).mp h
    nlinarith only [hmul, hβ0]
  refine ⟨β0, hβ0, ?_⟩
  intro m hm0
  have hm : 1 / 2 ≤ m := (le_max_left _ _).trans hm0
  have hmp : 0 < m := by linarith only [hm]
  have hden : 0 < m + 1 := by linarith only [hm]
  have hGoodCoef : 10000 * KG ≤ H0 * m := by
    have h := (le_max_right (1 / 2) (1 + 10000 * KG / H0)).trans hm0
    have hratio : 10000 * KG / H0 ≤ m := by linarith only [h]
    have hh := (div_le_iff₀ hHpos).mp hratio
    nlinarith only [hh]
  obtain ⟨TS, hTS, hpointN⟩ := hpointM m hm
  refine ⟨max (2 * TG) TS, hTS.trans_le (le_max_right _ _), ?_⟩
  intro n H t p r Q Km ht htime hsmall hvol hnat y Rad dCenter hRad hdCenter hfit hcenter
    U hscalar
  have hr : 0 < r := hsmall.1
  have hQ : 0 < Q := mul_pos hHpos (inv_pos.mpr (sq_pos_of_pos hr))
  have hM : 0 < m * Q := mul_pos hmp hQ
  have hsmallCopy := hsmall
  obtain ⟨_hr, aSeed, haT, hclock, hseed⟩ := hsmallCopy
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨seedTrace, _hcontrolled⟩ := hseed p hp
  have hdist (x : (H.stageAt t).Carrier) (hx : x ∈ U) :
      riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≤ ENNReal.ofReal (d0 * r) := by
    have hx' : riemannianEDistOf (H.stageMetric (H.activeStage t) t) y x <
        ENNReal.ofReal (Rad / Real.sqrt Q) := hx
    exact Geometry.Metric.seed_closedBall_distance (H.stageMetric (H.activeStage t) t)
      hHpos hr hRad.le hdCenter hfit hcenter x hx'.le
  have hpointX (x : (H.stageAt t).Carrier) (hx : x ∈ U) :=
    hpointN n t p r ((le_max_right _ _).trans ht) htime hsmall hvol hnat
      aSeed haT hclock seedTrace x (hscalar x hx) (hdist x hx)
  let β : ℝ := β0 / (m + 1)
  have hβ : 0 < β := div_pos hβ0 hden
  have hβle : β ≤ βold / (m + 1) := div_le_div_of_nonneg_right hβoldle hden.le
  have hβH' : β ≤ H0 / 4 :=
    (div_le_self hβ0.le (by linarith only [hm] : 1 ≤ m + 1)).trans hβH
  have htau : 0 < β / Q := div_pos hβ hQ
  have htauR : β / Q ≤ r ^ 2 / 4 := calc
    β / Q ≤ (H0 / 4) / Q := div_le_div_of_nonneg_right hβH' hQ.le
    _ = r ^ 2 / 4 := by dsimp only [Q]; field_simp [hHpos.ne', hr.ne']
  let a : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) - β / Q,
    ⟨by nlinarith only [htime, htauR, sq_nonneg r], (sub_le_self _ htau.le).trans t.2.2⟩⟩
  have haa : aSeed ≤ a := by
    change (aSeed : ℝ) ≤ (t : ℝ) - β / Q
    rw [hclock]
    nlinarith only [htauR, sq_nonneg r]
  have hat : a ≤ t := sub_le_self _ htau.le
  have hhalf : (t : ℝ) - r ^ 2 / 2 ≤ (a : ℝ) := by
    change (t : ℝ) - r ^ 2 / 2 ≤ (t : ℝ) - β / Q
    nlinarith only [htauR, sq_nonneg r]
  have haClock : (a : ℝ) = (t : ℝ) - β / Q := rfl
  have hQa : 1 ≤ Q * (a : ℝ) := by
    have hra : r ^ 2 ≤ (a : ℝ) := by
      rw [haClock]
      nlinarith only [htime, htauR, sq_nonneg r]
    have hmul := mul_le_mul_of_nonneg_left hra hQ.le
    have hQr : Q * r ^ 2 = H0 := by dsimp only [Q]; field_simp [hr.ne']
    rw [hQr] at hmul
    linarith only [hmul, hH0]
  have hbudget : Ctime * (m * Q) * ((t : ℝ) - a) ≤ 1 / 2 := by
    have heq : (m + 1) * β = β0 := mul_div_cancel₀ _ hden.ne'
    have hmb : m * β ≤ β0 := by nlinarith only [heq, hβ]
    have htb := (mul_le_mul_of_nonneg_left hmb Ctime.coe_nonneg).trans hβtime
    have hc : Ctime * (m * Q) * ((t : ℝ) - a) = Ctime * (m * β) := by
      rw [haClock, sub_sub_cancel]
      field_simp [hQ.ne']
    rw [hc]
    linarith only [htb]
  have hGoodThreshold : (10000 * KG) * (r ^ 2)⁻¹ ≤ m * Q := by
    have hmul := mul_le_mul_of_nonneg_right hGoodCoef (inv_nonneg.mpr (sq_nonneg r))
    dsimp only [Q]
    nlinarith only [hmul]
  have key : ∀ (c : Icc (0 : ℝ) H.horizon) (hac : a ≤ c) (hct : c ≤ t)
      (x : (H.stageAt t).Carrier), x ∈ U →
      ∀ Bc : BackwardPointTrace H (H.activeStage c) (H.activeStage t)
        (H.activeStage_mono hct) x,
      (∀ (v : Icc (0 : ℝ) H.horizon) (hcv : c ≤ v) (hvt : v ≤ t),
        (seedTrace.restrictFirst (H.activeStage_mono (haa.trans hac))
          (H.activeStage_mono hct)).pairEDist (hat := hct) Bc v hcv hvt <
            ENNReal.ofReal ((d0 + Δ) * r)) →
      Bc.isRmBoundedBy (hat := hct) (Km * Q) := by
    intro c hac hct x hx Bc hrow
    have hca : (a : ℝ) ≤ c := hac
    have hbudgetc : Ctime * (m * Q) * ((t : ℝ) - c) ≤ 1 / 2 := by
      have hle : (t : ℝ) - c ≤ (t : ℝ) - a := sub_le_sub_left hca _
      have hnn : 0 ≤ (Ctime : ℝ) * (m * Q) := by positivity
      exact (mul_le_mul_of_nonneg_left hle hnn).trans hbudget
    have hQc : 1 ≤ Q * (c : ℝ) := hQa.trans (mul_le_mul_of_nonneg_left hca hQ.le)
    have hcontrol := Bc.scalar_le_two_mul_of_time_local_derivative_control hct hM
      (fun v hcv hvt hage htop hRv => by
        have hfoot : Bc.point (H.activeStage v) (H.activeStage_mono hcv)
            (H.activeStage_mono hvt) ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono ((haa.trans hac).trans hcv))
              (H.activeStage_mono hvt)) (Afac * r) :=
          (hrow v hcv hvt).trans_le (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by linarith only [hbuffer, hγ] : d0 + Δ ≤ Afac) hr.le))
        have hGoodV := hGood n t p r ((le_max_left _ _).trans ht)
          htime hsmall hvol aSeed haT hclock seedTrace v ((haa.trans hac).trans hcv) hvt
          (hhalf.trans (hca.trans (show (c : ℝ) ≤ v from hcv))) _ hfoot
          (hGoodThreshold.trans_lt hRv).le
        exact hGoodV.2 hage htop) (hscalar x hx) hbudgetc
    exact Bc.isRmBoundedBy_of_scalar_and_hamiltonIvey ha₀.le hQ (by positivity) hQc
      (fun v z => hHI F n (records n) v z)
      (fun v hcv hvt => by simpa only [mul_assoc] using hcontrol v hcv hvt)
  refine ⟨div_pos hRad (Real.sqrt_pos.mpr hQ), htau, a, hat, rfl, ?_⟩
  intro x hx
  rcases hpointX x hx with ⟨ax, _haxSeed, _haxt, hxClock, _hxDepth, Bold, hBold⟩ |
    ⟨u, hau, hut, _hlt, e, he1, he2, Bu, hrow, b, z, hz, hw, hsc⟩
  · have haxa : ax ≤ a := by
      change (ax : ℝ) ≤ (t : ℝ) - β / Q
      rw [hxClock]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hβle hQ.le) _
    exact Or.inl ⟨Bold.restrictFirst (H.activeStage_mono haxa) (H.activeStage_mono hat),
      key a le_rfl hat x hx _ (fun v hav hvt => (hBold v (haxa.trans hav) hvt).1)⟩
  · by_cases hua : u ≤ a
    · exact Or.inl ⟨Bu.restrictFirst (H.activeStage_mono hua) (H.activeStage_mono hat),
        key a le_rfl hat x hx _ (fun v hav hvt => hrow v (hua.trans hav) hvt)⟩
    · have hau' : a < u := lt_of_not_ge hua
      exact Or.inr ⟨u, hut, hau', e, he1, he2, Bu,
        key u hau'.le hut x hx Bu (fun v huv hvt => hrow v huv hvt), b, z, hz, hw, hsc⟩

end


universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem uniform_local_curvature_derivative_bound_of_trace_window (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hSL1 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ,
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 : ℝ, 4 ≤ H0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ lam0 β0 : ℝ, 0 < lam0 ∧ 0 < β0 ∧
        ∀ m : ℝ, 1 / 2 ≤ m → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        let ell := (lam0 / (m + 1)) / Real.sqrt Q
        let β := β0 / (m + 1)
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        r < q.neckRadius t →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ x : (H.stageAt t).Carrier,
          metricScalarAt (H.stageMetric (H.activeStage t) t) x ≤ m * Q →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p x ≤ ENNReal.ofReal (d0 * r) →
        (∃ (a : Icc (0 : ℝ) H.horizon) (haa : aSeed ≤ a) (hat : a ≤ t),
          (a : ℝ) = (t : ℝ) - β / Q ∧ Q * ((t : ℝ) - a) = β ∧
          ∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
            (H.activeStage_mono hat) x,
          let A := seedTrace.restrictFirst (H.activeStage_mono haa) (H.activeStage_mono hat)
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hat) B v hav hvt < ENNReal.ofReal ((d0 + Δ) * r) ∧
              A.pairEDist (hat := hat) B v hav hvt ≤
                ENNReal.ofReal (max (1 + 4 * (22 / min (1 / (2 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11)))
                    ((params.modelRadius - (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)) /
                      (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) ^ 2)))
                    (4 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 11) *
                      (DifferentialGeometry.Geometry.Neck.transitionEnd + 13))) ^ (2 * n₀) *
                  (A.pairEDist (hat := hat) B t hat le_rfl +
                    ENNReal.ofReal ((8 / ell) * ((t : ℝ) - v)))) ∨
        ∃ (u : Icc (0 : ℝ) H.horizon) (hau : aSeed ≤ u) (hut : u ≤ t),
          (t : ℝ) - β / Q < u ∧
          ∃ e : Fin H.eventCount, H.time e.succ = (u : ℝ) ∧ e.succ = H.activeStage u ∧
          ∃ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
            (H.activeStage_mono hut) x,
          (let A := seedTrace.restrictFirst (H.activeStage_mono hau) (H.activeStage_mono hut)
           ∀ (v : Icc (0 : ℝ) H.horizon) (huv : u ≤ v) (hvt : v ≤ t),
            A.pairEDist (hat := hut) B v huv hvt < ENNReal.ofReal ((d0 + Δ) * r)) ∧
          ∃ (b : (H.event e).RetainedBoundaryIndex) (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
            ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
            HEq (((records n e).static b).window z)
              (B.point (H.activeStage u) le_rfl (H.activeStage_mono hut)) ∧
            ((records n e).static b).neck.scale ≤ 4 * (m * Q))
    (hBorn :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder →
        CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ (params : CutoffParameters)
        (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params),
        params.modelRadius = pBase.modelRadius → params.modelOrder = pBase.modelOrder →
        params.modelAccuracy = pBase.modelAccuracy →
        (∀ t : ℝ, 0 ≤ t → params.delta t = q.delta t ∧
          params.neckRadius t = q.neckRadius t) →
        (∀ n e b, ((records n e).static b).hasCanonicalWindow) →
        (∀ n e, ((F.tower.history n).toHistory.event e).old =
          ((F.tower.history n).toHistory.event e).transition.trace.retainedCore) →
        Tendsto params.delta atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ∀ e : Fin (F.tower.history n).eventCount,
            (F.tower.history n).time e.succ ∈ Icc (t / 2) t →
            ∀ h, (records n e).nominalRadius h ≤ η * params.neckRadius t) →
      ∀ (R Rwide θ K c : ℝ), 0 < R → R < Rwide → 0 < θ → 0 < K → 0 < c → ∀ k : ℕ,
      ∃ J T : ℝ, 0 ≤ J ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (y : (H.stageAt t).Carrier) (Q : ℝ) (hQ : 0 < Q)
          (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), T ≤ (t : ℝ) →
          (a : ℝ) = (t : ℝ) - θ / Q →
        let Born : (H.stageAt t).Carrier → Prop := fun x =>
          ∃ (u : Icc (0 : ℝ) H.horizon) (hut : u ≤ t), a < u ∧
            ∃ e : Fin H.eventCount, H.time e.succ = (u : ℝ) ∧ e.succ = H.activeStage u ∧
            ∃ B : BackwardPointTrace H (H.activeStage u) (H.activeStage t)
                (H.activeStage_mono hut) x,
              B.isRmBoundedBy (hat := hut) (K * Q) ∧
              ∃ (b : (H.event e).RetainedBoundaryIndex)
                (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
                ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
                HEq (((records n e).static b).window z)
                  (B.point (H.activeStage u) le_rfl (H.activeStage_mono hut)) ∧
                ((records n e).static b).neck.scale ≤ c * Q
        (∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (Rwide / Real.sqrt Q),
          (∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t)
              (H.activeStage_mono hat) x, B.isRmBoundedBy (hat := hat) (K * Q)) ∨ Born x) →
        (∃ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y (Rwide / Real.sqrt Q),
          Born x) →
        ∀ w ∈ riemannianClosedBallOf
            (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) y R,
          CurvatureOperator.Derivatives.curvDerivNorm k (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) w ≤ J) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ Afac : ℝ, 1 < Afac →
      ∃ (Haux : ℝ) (hHaux : 4 ≤ Haux),
        ∀ d0 Δ gamma : ℝ, 0 ≤ d0 → 0 < Δ → 0 < gamma → d0 + Δ + gamma ≤ Afac →
        ∀ chi : ℝ, ∀ hchi : 1 ≤ chi,
        ∀ Rad dAnchor : ℝ, 0 ≤ dAnchor →
          dAnchor + Rad / Real.sqrt (chi * Haux) ≤ d0 →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (time : ∀ i, Icc (0 : ℝ) (H i).horizon)
          (p anchor : ∀ i, ((H i).stageAt (time i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (time i : ℝ)) →
        ∀ hsmall : ∀ i, hasSmallParabolicCurvature (H i) (time i) (p i) (r i),
          (∀ i, ENNReal.ofReal (Afac⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (time i)) (time i)) (p i) (r i)) →
          (∀ i, r i < q.neckRadius (time i)) →
          Tendsto (fun i => (time i : ℝ)) atTop atTop →
        let stage : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} := fun i => (H i).stageAt (time i)
        let metric : ∀ i, (stage i).Metric :=
          fun i => (H i).stageMetric ((H i).activeStage (time i)) (time i)
        let Qbase : ℕ → ℝ := fun i => chi * (Haux * (r i ^ 2)⁻¹)
        let hQbase : ∀ i, 0 < Qbase i := fun i =>
          mul_pos (zero_lt_one.trans_le hchi)
            (mul_pos (by linarith only [hHaux]) (inv_pos.mpr (sq_pos_of_pos (hsmall i).1)))
        let Xall : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
          { obj := fun i =>
              { M := (stage i).Carrier
                basepoint := anchor i
                metric := scaleMetric (Qbase i) (hQbase i) (metric i) } };
          (∀ i, metricScalarAt (metric i) (anchor i) = Qbase i) →
          (∀ i, riemannianEDistOf (metric i) (p i) (anchor i) ≤
            ENNReal.ofReal (dAnchor * r i)) →
        ∀ R Rwide : ℝ, 0 < R → R < Rwide → Rwide ≤ Rad →
        ∀ B : ℝ, (∀ᶠ i in atTop, ∀ z : (stage i).Carrier,
            riemannianEDistOf (Xall.obj i).metric (anchor i) z < ENNReal.ofReal Rwide →
            metricScalarAt (metric i) z / Qbase i ≤ B) →
        ∀ k : ℕ, ∃ J : ℝ, 0 ≤ J ∧
          ∀ᶠ i in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (Xall.obj i) (Xall.obj i).basepoint R k J := by
  obtain ⟨ε₁, hε₁, hG1⟩ := rmBounded_or_born_on_ball_of_pointwise_control P g hSL1
  obtain ⟨ε₂, hε₂, hB2⟩ := hBorn
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨params, records, hmR, hmO, hmA, hpar, hcanW, hold, hdel, hrec⟩ :=
    exists_records_of_prepared_chain S F hTower q hdiag
  obtain ⟨H0, m0, hH0, _hm0, hG1A⟩ := hG1 S F q hTower hdiag (hacc.trans (min_le_left _ _))
    hrad hord hb params records hmR hmO hmA hpar hcanW hold hdel hrec Afac hA
  refine ⟨H0, hH0, ?_⟩
  intro d0 Δ gamma hd0 hΔ hgamma hbuffer
  obtain ⟨β0, hβ0, hG1M⟩ := hG1A d0 Δ gamma hd0 hΔ hgamma hbuffer
  intro chi hchi Rad dAnchor hdAnchor hfit idx H time p anchor r htime hsmall hvol hnat htlim
    stage metric Qbase hQbase Xall _hanchorR hanchorDist R Rwide hR hRRwide hRwRad B hB k
  have hchip : 0 < chi := zero_lt_one.trans_le hchi
  have hHpos : 0 < H0 := by linarith only [hH0]
  have hr (i : ℕ) : 0 < r i := (hsmall i).1
  have hRwide : 0 < Rwide := hR.trans hRRwide
  let m : ℝ := max m0 (max 1 (B * chi))
  have hmm0 : m0 ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmp : 0 < m := zero_lt_one.trans_le hm1
  have hBm : B * chi ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hden : 0 < m + 1 := by linarith only [hm1]
  let RadAux : ℝ := Rwide / Real.sqrt chi
  have hRadAux : 0 < RadAux := div_pos hRwide (Real.sqrt_pos.mpr hchip)
  have hradEq : ∀ {Q' : ℝ}, 0 < Q' → RadAux / Real.sqrt Q' = Rwide / Real.sqrt (chi * Q') := by
    intro Q' hQ'
    change (Rwide / Real.sqrt chi) / Real.sqrt Q' = _
    rw [Real.sqrt_mul hchip.le]
    field_simp [(Real.sqrt_pos.mpr hchip).ne', (Real.sqrt_pos.mpr hQ').ne']
  have hfitAux : dAnchor + RadAux / Real.sqrt H0 ≤ d0 := by
    have hfitR : Rwide / Real.sqrt (chi * H0) ≤ Rad / Real.sqrt (chi * H0) :=
      div_le_div_of_nonneg_right hRwRad (Real.sqrt_nonneg _)
    rw [hradEq hHpos]
    linarith only [hfitR, hfit]
  let Km : ℝ := 2 * Real.sqrt 3 * ((2 * m) / 2 + max (2 * m) (2 * Real.exp 4))
  have hKm : 0 < Km := by dsimp only [Km]; positivity
  let theta : ℝ := chi * (β0 / (m + 1))
  let Kprim : ℝ := Km / chi
  have htheta : 0 < theta := mul_pos hchip (div_pos hβ0 hden)
  have hKprim : 0 < Kprim := div_pos hKm hchip
  let cB : ℝ := 4 * m / chi
  have hcB : 0 < cB := div_pos (by linarith only [hmp]) hchip
  obtain ⟨Tm, _hTm, hG1N⟩ := hG1M m hmm0
  obtain ⟨J1, hJ1, hmain⟩ := innerJets_or_born_of_dichotomy R Rwide theta Kprim hR.le
    hRRwide htheta hKprim
  obtain ⟨J2, T2, hJ2, hB2N⟩ := hB2 S F q hTower hdiag (hacc.trans (min_le_right _ _)) hrad hord
    hb params records hmR hmO hmA hpar hcanW hold hdel hrec R Rwide theta Kprim cB hR hRRwide
    htheta hKprim hcB k
  refine ⟨max (J1 k) J2, (zero_le_one.trans (hJ1 k)).trans (le_max_left _ _), ?_⟩
  filter_upwards [hB, htlim.eventually_ge_atTop (max Tm T2)] with i hi hti
  let Qaux : ℝ := H0 * (r i ^ 2)⁻¹
  have hQaux : 0 < Qaux := mul_pos hHpos (inv_pos.mpr (sq_pos_of_pos (hr i)))
  have hprimary : Qbase i = chi * Qaux := rfl
  have hradius : RadAux / Real.sqrt Qaux = Rwide / Real.sqrt (Qbase i) := by
    rw [hprimary]
    exact hradEq hQaux
  have hterminal : ∀ w ∈ riemannianBallOf (metric i) (anchor i)
      (RadAux / Real.sqrt Qaux), metricScalarAt (metric i) w ≤ m * Qaux := by
    intro w hw
    have hwN : w ∈ riemannianBallOf (scaleMetric (Qbase i) (hQbase i) (metric i))
        (anchor i) Rwide := by
      have h := riemannianBallOf_scaleMetric (Qbase i) (hQbase i) (metric i) (anchor i)
        (Rwide / Real.sqrt (Qbase i))
      rw [mul_div_cancel₀ Rwide (Real.sqrt_pos.mpr (hQbase i)).ne'] at h
      rw [h, ← hradius]
      exact hw
    have hRz : metricScalarAt (metric i) w ≤ B * Qbase i :=
      (div_le_iff₀ (hQbase i)).mp (hi w hwN)
    refine hRz.trans ?_
    rw [hprimary]
    calc B * (chi * Qaux) = (B * chi) * Qaux := by ring
         _ ≤ m * Qaux := mul_le_mul_of_nonneg_right hBm hQaux.le
  obtain ⟨_hradpos, _htaupos, a, hat, ha, hdich⟩ := hG1N (idx i) (time i) (p i) (r i)
    ((le_max_left _ _).trans hti) (htime i) (hsmall i) (hvol i) (hnat i) (anchor i) RadAux
    dAnchor hRadAux hdAnchor hfitAux (hanchorDist i) hterminal
  have hKeq : Km * Qaux = Kprim * Qbase i := by
    rw [hprimary]
    change Km * Qaux = Km / chi * (chi * Qaux)
    field_simp [hchip.ne']
  have hceq : 4 * (m * Qaux) = cB * Qbase i := by
    rw [hprimary]
    change 4 * (m * Qaux) = 4 * m / chi * (chi * Qaux)
    field_simp [hchip.ne']
  have ha' : (a : ℝ) = (time i : ℝ) - theta / Qbase i := by
    rw [ha, hprimary]
    congr 1
    change β0 / (m + 1) / Qaux = chi * (β0 / (m + 1)) / (chi * Qaux)
    field_simp [hchip.ne', hQaux.ne']
  have hdich' : ∀ x ∈ riemannianBallOf (metric i) (anchor i) (Rwide / Real.sqrt (Qbase i)),
      (∃ Bt : BackwardPointTrace (H i) ((H i).activeStage a) ((H i).activeStage (time i))
          ((H i).activeStage_mono hat) x, Bt.isRmBoundedBy (hat := hat) (Kprim * Qbase i)) ∨
        ∃ (u : Icc (0 : ℝ) (H i).horizon) (hut : u ≤ time i), a < u ∧
          ∃ e : Fin (H i).eventCount, (H i).time e.succ = (u : ℝ) ∧
            e.succ = (H i).activeStage u ∧
          ∃ Bt : BackwardPointTrace (H i) ((H i).activeStage u) ((H i).activeStage (time i))
              ((H i).activeStage_mono hut) x,
            Bt.isRmBoundedBy (hat := hut) (Kprim * Qbase i) ∧
            ∃ (b : ((H i).event e).RetainedBoundaryIndex)
              (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
              ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10 ∧
              HEq (((records (idx i) e).static b).window z)
                (Bt.point ((H i).activeStage u) le_rfl ((H i).activeStage_mono hut)) ∧
              ((records (idx i) e).static b).neck.scale ≤ cB * Qbase i := by
    intro x hx
    rw [← hradius] at hx
    rcases hdich x hx with ⟨Bt, hBt⟩ | ⟨u, hut, hau, e, he1, he2, Bt, hBt, b, z, hz, hw, hsc⟩
    · exact Or.inl ⟨Bt, hKeq ▸ hBt⟩
    · exact Or.inr ⟨u, hut, hau, e, he1, he2, Bt, hKeq ▸ hBt, b, z, hz, hw, hceq ▸ hsc⟩
  intro w hw
  rcases hmain (H i) (time i) (anchor i) (Qbase i) (hQbase i) a hat ha' _ hdich' with
    hborn | hjets
  · exact (hB2N (idx i) (time i) (anchor i) (Qbase i) (hQbase i) a hat
      ((le_max_right _ _).trans hti) ha' hdich' hborn w hw).trans (le_max_right _ _)
  · exact (hjets k w hw).trans (le_max_left _ _)

end DifferentialGeometry.RicciFlow.LongTime
