import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KappaBridgeP6B
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterAge_P6L
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterGood_P6L

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem eventually_window_of_margin_P6B2 {t s r Q : ℕ → ℝ} (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hmargin : Tendsto (fun n => Q n * (s n - (t n - r n ^ 2 / 2))) atTop atTop) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, t n - r n ^ 2 / 2 ≤ s n - T / Q n := by
  intro T _
  filter_upwards [hQ, hmargin.eventually_ge_atTop T] with n hq hm
  have h : T / Q n ≤ s n - (t n - r n ^ 2 / 2) := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem tendsto_margin_of_eventually_window_P6B2 {t s r Q : ℕ → ℝ}
    (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, t n - r n ^ 2 / 2 ≤ s n - T / Q n) :
    Tendsto (fun n => Q n * (s n - (t n - r n ^ 2 / 2))) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hQ, hwin (max b 1) (lt_max_of_lt_right one_pos)] with n hq hw
  have h : max b 1 / Q n ≤ s n - (t n - r n ^ 2 / 2) := by linarith
  rw [div_le_iff₀ hq] at h
  linarith [le_max_left b 1]

theorem tendsto_margin_iff_window_P6B2 {t s r Q : ℕ → ℝ} (hQ : ∀ᶠ n in atTop, 0 < Q n) :
    Tendsto (fun n => Q n * (s n - (t n - r n ^ 2 / 2))) atTop atTop ↔
      ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, t n - r n ^ 2 / 2 ≤ s n - T / Q n :=
  ⟨eventually_window_of_margin_P6B2 hQ, tendsto_margin_of_eventually_window_P6B2 hQ⟩

theorem tendsto_margin_of_eventually_selection_P6B2 {T s r Q L : ℕ → ℝ}
    (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hsel : ∀ᶠ n in atTop, T n - r n ^ 2 / 2 ≤ s n - L n ^ 2 / Q n)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => Q n * (s n - (T n - r n ^ 2 / 2))) atTop atTop := by
  have hL2 : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hL
  refine tendsto_atTop_mono' atTop ?_ hL2
  filter_upwards [hQ, hsel] with n hq hs
  have h : L n ^ 2 / Q n ≤ s n - (T n - r n ^ 2 / 2) := by linarith
  calc L n ^ 2 = Q n * (L n ^ 2 / Q n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hq.le

theorem tracedKappa_of_window_margin_P6B2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {A₀ Astar κ : ℝ} (hA₀ : 0 < A₀) (hA₀le : A₀ ≤ Astar)
    (hW : LocalKappaWindowAt_P6B F (fun _ => 0) Astar κ) (ind : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A₀⁻¹ * r n ^ 3) ≤
      ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n))
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n) (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (hst : ∀ n, s n ≤ t n)
    (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hmargin : Tendsto (fun n => R n * ((s n : ℝ) - ((t n : ℝ) - r n ^ 2 / 2))) atTop atTop)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hvs : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage v)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hvs) x,
      ∀ hav : aSeed n ≤ v,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage v) v)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage v)
            ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hvs.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hvs)) <
          ENNReal.ofReal (Astar * r n)) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hvt : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage v)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ r n / 200 →
        (F.tower.history (ind n)).toHistory.isParabolicallyRmControlledBall v
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage v) v)
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hvt)) r'' :=
  tracedKappa_of_window_P6B hW ind t p r hlate htime hsmall
    (fun n => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ hA₀ hA₀le)
      (pow_nonneg (hsmall n).1.le 3))).trans (hvol n))
    aSeed haT hclock seedTrace s hst y R
    (eventually_window_of_margin_P6B2 (t := fun n => (t n : ℝ)) (s := fun n => (s n : ℝ))
      hR hmargin) hdist

theorem hdist_fixed_of_D1_P6B2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {A₀ : ℝ} (ind : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n)
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (hst : ∀ n, s n ≤ t n)
    (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
    (hR : ∀ᶠ n in atTop, 0 < R n)
    (hX : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hD1 : ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hvs : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage v)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hvs) x,
      ∀ hav : aSeed n ≤ v,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage v) v)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage v)
            ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hvs.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hvs)) <
          ENNReal.ofReal (A₀ * r n + C / Real.sqrt (R n))) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hvs : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage v)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hvs) x,
      ∀ hav : aSeed n ≤ v,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage v) v)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage v)
            ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hvs.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hvs)) <
          ENNReal.ofReal ((A₀ + 1) * r n) := by
  intro D T hD hT
  obtain ⟨C, hC⟩ := hD1 D T hD hT
  have hsq : Tendsto (fun n => Real.sqrt (R n * r n ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hX
  have hlim : Tendsto (fun n => Real.sqrt (R n) * r n) atTop atTop :=
    hsq.congr' (by
      filter_upwards [hR] with n hn
      rw [Real.sqrt_mul hn.le, Real.sqrt_sq (hr n).le])
  filter_upwards [hC, hR, hlim.eventually_ge_atTop C] with n hn hRn hCn
  intro x hx v hvs hv tr hav
  refine (hn x hx v hvs hv tr hav).trans_le (ENNReal.ofReal_le_ofReal ?_)
  have hCr : C / Real.sqrt (R n) ≤ r n := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hRn)]
    linarith
  linarith

attribute [local instance] CheegerGromovCompactness.PointedRiemannianManifold.topology
  CheegerGromovCompactness.PointedRiemannianManifold.charted
  CheegerGromovCompactness.PointedRiemannianManifold.smooth
  CheegerGromovCompactness.PointedRiemannianManifold.t2
  CheegerGromovCompactness.PointedRiemannianManifold.sigmaCompact

end DifferentialGeometry.RicciFlow.LongTime
