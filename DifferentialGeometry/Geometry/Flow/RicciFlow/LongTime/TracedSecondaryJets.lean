module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeSecondaryBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRiemannCurvatureFromScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionShiWholeBall


@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal





open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem exists_prepared_time_traced_region
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 L0 : ℝ, 4 ≤ H0 ∧ 3 ≤ L0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ θ K0 : ℝ, 0 < θ ∧ 0 < K0 ∧
        ∀ L : ℝ, L0 ≤ L → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
        q.neckRadius t ≤ r →
        ∀ (y : (H.stageAt t).Carrier) (dCenter : ℝ), 0 ≤ dCenter →
          dCenter + 1 / Real.sqrt H0 ≤ d0 →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p y ≤
            ENNReal.ofReal (dCenter * r) →
        let Rn := metricScalarAt (H.stageMetric (H.activeStage t) t) y
        Q * (L - 1) < Rn → Rn < Q * (L + 1) →
        H.isTracedRegion t y (Real.sqrt Rn)⁻¹ (θ / Rn) (K0 * Rn) := by
  obtain ⟨ε₀, hε₀, hsecondary⟩ := exists_prepared_time_secondary_ball P g
  obtain ⟨a₀, ha₀, hHI⟩ := exists_history_pinching_of_records P g
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨params, records, _hmodelR, _hmodelO, _hmodelA, _hparams, _hcan, _hOld,
    _hdecay, _hrecent⟩ := exists_records_of_prepared_chain S F hTower q hdiag
  obtain ⟨H0, L0, hH0, hL0, hsecondaryA⟩ :=
    hsecondary S F q hTower hdiag hacc hrad hord hb Afac hA
  refine ⟨H0, L0, hH0, hL0, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨lam0, β0, _hlam0, hβ0, hsecondaryC⟩ :=
    hsecondaryA d0 Δ γ hd0 hΔ hγ hbuffer
  let C : ℝ := max 1 (2 * C2)
  have hC : 1 ≤ C := le_max_left _ _
  have hC2 : 2 * C2 ≤ C := le_max_right _ _
  obtain ⟨θ, hθ, hθeq, hsecondaryL⟩ := hsecondaryC C hC hC2
  let K0 : ℝ := 2 * Real.sqrt 3 * ((4 * C) / 2 + max (4 * C) (2 * Real.exp 4))
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  refine ⟨θ, K0, hθ, hK0, ?_⟩
  intro L hL
  obtain ⟨T₀, hT₀, hsecondaryN⟩ := hsecondaryL L hL
  refine ⟨T₀, hT₀, ?_⟩
  intro n H t p r Q ht htime hsmall hvol hguard y dCenter hdCenter hfit hcenter
    Rn hlower hupper
  have hr : 0 < r := hsmall.1
  have hQ : 0 < Q := mul_pos (by linarith) (inv_pos.mpr (sq_pos_of_pos hr))
  have hL3 : 3 ≤ L := hL0.trans hL
  have hRn : 0 < Rn := (mul_pos hQ (by linarith)).trans hlower
  have hQR : Q ≤ Rn := by nlinarith
  have hsmallCopy := hsmall
  obtain ⟨_hr, aSeed, haT, hclock, hseed⟩ := hsmallCopy
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨seedTrace, _hcontrolled⟩ := hseed p hp
  obtain ⟨a, haa, hat, haClock, _hdepth, _hhalf, hQa, _hstart, htraces⟩ :=
    hsecondaryN n t p r ht htime hsmall hvol hguard aSeed haT hclock seedTrace
      y dCenter hdCenter hfit hcenter hlower hupper
  have hratio : L - 1 < Rn / Q := by
    apply (lt_div_iff₀ hQ).mpr
    simpa only [mul_comm] using hlower
  have hdepth : θ / Rn < (β0 / (C * L + 1)) / Q := by
    rw [hθeq]
    exact (secondary_depth_lt_uniform_window hC hL3 hQ hratio hβ0).2
  have habound : (a : ℝ) ≤ (t : ℝ) - θ / Rn := by
    rw [haClock]
    exact (sub_lt_sub_left hdepth _).le
  have hbt : (t : ℝ) - θ / Rn ≤ (t : ℝ) := sub_le_self _ (div_pos hθ hRn).le
  let b : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) - θ / Rn,
    a.2.1.trans habound, hbt.trans t.2.2⟩
  have hab : a ≤ b := habound
  have hbt' : b ≤ t := hbt
  have hRnb : 1 ≤ Rn * (b : ℝ) :=
    hQa.trans ((mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ b from hab) hQ.le).trans
      (mul_le_mul_of_nonneg_right hQR b.2.1))
  have hscalarCompare : 2 * ((C * L) * Q) ≤ (4 * C) * Rn := by
    have hLQ : L * Q ≤ 2 * Rn := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hLQ (by positivity : 0 ≤ 2 * C)
    nlinarith only [hmul]
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hRn), div_pos hθ hRn, b, hbt', rfl, ?_⟩
  intro x hx
  obtain ⟨B, hB⟩ := htraces x hx
  let B' := B.restrictFirst (H.activeStage_mono hab) (H.activeStage_mono hbt')
  refine ⟨B', ?_⟩
  exact B'.isRmBoundedBy_of_scalar_and_hamiltonIvey ha₀.le hRn (by positivity) hRnb
    (fun v z => hHI F n (records n) v z)
    (fun v hbv hvt => ((hB v (hab.trans hbv) hvt).2.2).trans hscalarCompare)

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_secondary_jets_of_traced_region
    (θ K0 : ℝ) (hθ : 0 < θ) (hK0 : 0 < K0) :
    ∃ J : ℕ → ℝ, (∀ m, 1 ≤ J m) ∧
      ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
        (y : (H.stageAt t).Carrier) (Rn : ℝ) (hRn : 0 < Rn),
        H.isTracedRegion t y (Real.sqrt Rn)⁻¹ (θ / Rn) (K0 * Rn) →
        ∀ m : ℕ, ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y
          (1 / (2 * Real.sqrt Rn)),
          curvDerivNorm m (H.stageMetric (H.activeStage t) t) z ≤
              J m * Real.sqrt Rn ^ (m + 2) ∧
            curvDerivNorm m
              (scaleMetric Rn hRn (H.stageMetric (H.activeStage t) t)) z ≤ J m := by
  let D : ℕ → ℝ := fun m =>
    shiLocalUniformBound 3 m ((K0 / 4) * (4 * θ) / 2)
        (Real.sqrt (K0 / 4) /
          (8 * Real.exp ((3 : ℝ) ^ 2 * ((K0 / 4) * (4 * θ) / 2)))) *
      (K0 / 4) / Real.sqrt ((4 * θ) / 2) ^ m
  let J : ℕ → ℝ := fun m => max 1 (D m * 2 ^ (m + 2))
  refine ⟨J, fun m => le_max_left _ _, ?_⟩
  intro H t y Rn hRn htraced m z hz
  have hsqrt : 0 < Real.sqrt Rn := Real.sqrt_pos.mpr hRn
  let s := 1 / (2 * Real.sqrt Rn)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs2 : s ^ 2 = 1 / (4 * Rn) := by
    dsimp only [s]
    rw [div_pow, mul_pow, Real.sq_sqrt hRn.le]
    norm_num
  have hradius : 2 * s = (Real.sqrt Rn)⁻¹ := by
    dsimp only [s]
    field_simp [hsqrt.ne']
  have hdepth : (4 * θ) * s ^ 2 = θ / Rn := by
    rw [hs2]
    field_simp [hRn.ne']
  have hcurvature : (K0 / 4) / s ^ 2 = K0 * Rn := by
    rw [hs2]
    field_simp [hRn.ne']
  have htr : H.isTracedRegion t y (2 * s) ((4 * θ) * s ^ 2)
      ((K0 / 4) / s ^ 2) := by
    rwa [hradius, hdepth, hcurvature]
  have hb := ObservedHistory.shi_curvDerivNorm_le_on_ball_of_isTracedRegion H t y
    (by positivity : 0 < 4 * θ) hs (by positivity : 0 < K0 / 4) htr m z hz
  change curvDerivNorm m (H.stageMetric (H.activeStage t) t) z ≤
    D m / s ^ (m + 2) at hb
  have hrescale : D m / s ^ (m + 2) =
      (D m * 2 ^ (m + 2)) * Real.sqrt Rn ^ (m + 2) := by
    dsimp only [s]
    rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]
    ring
  rw [hrescale] at hb
  have hphysical : curvDerivNorm m (H.stageMetric (H.activeStage t) t) z ≤
      J m * Real.sqrt Rn ^ (m + 2) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hsqrt.le _))
  refine ⟨hphysical, ?_⟩
  rw [curvDerivNorm_scaleMetric]
  apply (div_le_iff₀ (mul_pos hRn (pow_pos hsqrt m))).mpr
  calc
    curvDerivNorm m (H.stageMetric (H.activeStage t) t) z ≤
        J m * Real.sqrt Rn ^ (m + 2) := hphysical
    _ = J m * (Rn * Real.sqrt Rn ^ m) := by
      rw [pow_add, Real.sq_sqrt hRn.le]
      ring

theorem exists_prepared_time_secondary_jets
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
      ∀ Afac : ℝ, 1 < Afac → ∃ H0 L0 : ℝ, 4 ≤ H0 ∧ 3 ≤ L0 ∧
        ∀ d0 Δ γ : ℝ, 0 ≤ d0 → 0 < Δ → 0 < γ → d0 + Δ + γ ≤ Afac →
        ∃ θ K0 : ℝ, ∃ J : ℕ → ℝ, 0 < θ ∧ 0 < K0 ∧ (∀ m, 1 ≤ J m) ∧
        ∀ L : ℝ, L0 ≤ L → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ n : ℕ,
        let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        let Q := H0 * (r ^ 2)⁻¹
        T₀ ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (Afac⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
        q.neckRadius t ≤ r →
        ∀ (y : (H.stageAt t).Carrier) (dCenter : ℝ), 0 ≤ dCenter →
          dCenter + 1 / Real.sqrt H0 ≤ d0 →
          riemannianEDistOf (H.stageMetric (H.activeStage t) t) p y ≤
            ENNReal.ofReal (dCenter * r) →
        let Rn := metricScalarAt (H.stageMetric (H.activeStage t) t) y
        Q * (L - 1) < Rn → Rn < Q * (L + 1) →
        H.isTracedRegion t y (Real.sqrt Rn)⁻¹ (θ / Rn) (K0 * Rn) ∧
          ∀ (hRn : 0 < Rn) (m : ℕ),
          ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) y
            (1 / (2 * Real.sqrt Rn)),
            curvDerivNorm m
              (scaleMetric Rn hRn (H.stageMetric (H.activeStage t) t)) z ≤ J m := by
  obtain ⟨ε₀, hε₀, htraced⟩ := exists_prepared_time_traced_region P g
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb Afac hA
  obtain ⟨H0, L0, hH0, hL0, htracedA⟩ :=
    htraced S F q hTower hdiag hacc hrad hord hb Afac hA
  refine ⟨H0, L0, hH0, hL0, ?_⟩
  intro d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨θ, K0, hθ, hK0, htracedL⟩ := htracedA d0 Δ γ hd0 hΔ hγ hbuffer
  obtain ⟨J, hJpos, hJ⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_secondary_jets_of_traced_region θ K0 hθ hK0
  refine ⟨θ, K0, J, hθ, hK0, hJpos, ?_⟩
  intro L hL
  obtain ⟨T₀, hT₀, htracedN⟩ := htracedL L hL
  refine ⟨T₀, hT₀, ?_⟩
  intro n H t p r Q ht htime hsmall hvol hguard y dCenter hdCenter hfit hcenter
    Rn hlower hupper
  have htr := htracedN n t p r ht htime hsmall hvol hguard
    y dCenter hdCenter hfit hcenter hlower hupper
  exact ⟨htr, fun hRn m z hz => (hJ H t y Rn hRn htr m z hz).2⟩

end DifferentialGeometry.RicciFlow.LongTime
