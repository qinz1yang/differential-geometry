module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FreshSeedKappa
public import DifferentialGeometry.Topology.Filter.AtTop

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem volume_lower_bound_of_seed_window_footprint {H : ObservedHistory.{u}} {nr : ℝ → ℝ} {A κ Tf : ℝ}
    (hsup : LongTime.PickedBallKappaSeed.KappaSeedWindowFwd nr (A + 3) κ Tf H) (Tn : Icc (0 : ℝ) H.horizon)
    (pT : (H.stageAt Tn).Carrier) (hT : Tf ≤ (Tn : ℝ)) (h2 : 2 * (1 : ℝ) ^ 2 < (Tn : ℝ))
    (hsm : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT 1)
    (hvol : ENNReal.ofReal ((A + 3)⁻¹ * (1 : ℝ) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage Tn) Tn) pT 1)
    (hnr : ∀ w : ℝ, (Tn : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn : ℝ) → nr w ≤ 1)
    (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (hclock : (aSeed : ℝ) = Tn - 1 ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {k : Fin (H.eventCount + 1)} (c0 : (H.stage k).Carrier) (U : Set (H.stage k).Carrier)
    {a t ρU : ℝ} (ha : (Tn : ℝ) - 1 ^ 2 / 2 ≤ a) (ht : t ≤ (Tn : ℝ))
    (τ : Icc (0 : ℝ) H.horizon) (haτ : a ≤ (τ : ℝ)) (hτt : (τ : ℝ) ≤ t)
    (hact : H.activeStage τ = k)
    (hUρ : ∀ z ∈ U, ∀ zz cc : (H.stageAt τ).Carrier, HEq zz z → HEq cc c0 →
      riemannianEDistOf (H.stageMetric (H.activeStage τ) τ) cc zz < ENNReal.ofReal ρU)
    (hfoot : ∀ (hav : aSeed ≤ τ) (hvt : τ ≤ Tn), ∀ cc : (H.stageAt τ).Carrier, HEq cc c0 →
      riemannianEDistOf (H.stageMetric (H.activeStage τ) τ)
          (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          cc + ENNReal.ofReal ρU ≤ ENNReal.ofReal ((A + 3) * 1))
    (z : (H.stage k).Carrier) (hz : z ∈ U) (zz : (H.stageAt τ).Carrier) (hzz : HEq zz z)
    (b : ℝ) (hb : 0 < b) (hb200 : b ≤ 1 / 200)
    (hctrl : H.isParabolicallyRmControlledBall τ zz b) (hκ : 0 < κ) :
    ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stageAt τ).Carrier (H.stageMetric (H.activeStage τ) τ)
        (riemannianBallOf (H.stageMetric (H.activeStage τ) τ) zz b) := by
  have hav : aSeed ≤ τ := by
    change (aSeed : ℝ) ≤ (τ : ℝ)
    rw [hclock]
    linarith only [ha, haτ]
  have hvt : τ ≤ Tn := by
    change (τ : ℝ) ≤ (Tn : ℝ)
    exact hτt.trans ht
  have hτw : (Tn : ℝ) - 1 ^ 2 / 2 ≤ (τ : ℝ) := by exact ha.trans haτ
  obtain ⟨cc, hcc⟩ := ObservedHistory.exists_heq_stageAt H hact c0
  have hfp := hfoot hav hvt cc hcc
  have hU := hUρ z hz zz cc hzz hcc
  have hball' : zz ∈ riemannianBallOf (H.stageMetric (H.activeStage τ) τ)
      (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav) (H.activeStage_mono hvt))
      ((A + 3) * 1) := by
    change riemannianEDistOf _ _ zz < ENNReal.ofReal ((A + 3) * 1)
    have hne : riemannianEDistOf (H.stageMetric (H.activeStage τ) τ)
        (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav) (H.activeStage_mono hvt))
        cc ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hfp)
    refine lt_of_le_of_lt (riemannianEDistOf_triangle _ _ cc zz) ?_
    exact lt_of_lt_of_le (ENNReal.add_lt_add_left hne hU) hfp
  have hb100 : b < 1 / 100 := by exact lt_of_le_of_lt hb200 (by norm_num)
  have key := hsup Tn pT 1 hT h2 hsm hvol hnr aSeed haT hclock seedTrace τ hav hvt hτw zz hball'
    b hb.le hb100 hctrl
  rw [← ENNReal.ofReal_pow hb.le, ← ENNReal.ofReal_mul hκ.le]
  exact key

theorem eventually_kappa_volume_lower_bound_of_fresh_window
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {nr : ℕ → ℝ → ℝ}
    {Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {A : ℝ} {T : ℕ → ℝ} {κ : ℝ}
    (hsup : ∀ n, LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (nr n) (A + 3) κ (T n) (K n).toHistory)
    (hTle : ∀ᶠ n in atTop, T n ≤ (Tn n : ℝ))
    (hκ : 0 < κ)
    (h2 : ∀ᶠ n in atTop, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ))
    (hsm : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature
      (K n).toHistory (Tn n) (pT n) 1)
    (hvol : ∀ᶠ n in atTop, ENNReal.ofReal ((A + 3)⁻¹ * (1 : ℝ) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (Tn n)) (Tn n))
        (pT n) 1)
    (hnr : ∀ᶠ n in atTop, ∀ w : ℝ, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) →
      nr n w ≤ 1)
    (haT : ∀ n, aSeed n ≤ Tn n)
    (hck : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory
      ((K n).toHistory.activeStage (aSeed n)) ((K n).toHistory.activeStage (Tn n))
      ((K n).toHistory.activeStage_mono (haT n)) (pT n)) :
      ∀ᶠ n in atTop, ∀ (j : Fin (K n).toHistory.eventCount)
        (c : ((K n).toHistory.stage j.castSucc).Carrier)
        (U : Set ((K n).toHistory.stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (K n).toHistory.time j.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j.succ →
          ∀ z ∈ U, ∀ zz cc : ((K n).toHistory.stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((K n).toHistory.stageMetric
              ((K n).toHistory.activeStage τ) τ) cc zz < ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (K n).toHistory.time j.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j.succ →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n),
            ∀ cc : ((K n).toHistory.stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((K n).toHistory.stageMetric
                ((K n).toHistory.activeStage τ) τ)
                ((seedTrace n).point ((K n).toHistory.activeStage τ)
                  ((K n).toHistory.activeStage_mono hav)
                  ((K n).toHistory.activeStage_mono hvt)) cc +
              ENNReal.ofReal ρU ≤ ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (K n).toHistory.time j.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j.succ →
          ∀ z ∈ U, ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ 1 / 200 →
            (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                ((K n).toHistory.stageAt τ).Carrier
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                (riemannianBallOf ((K n).toHistory.stageMetric
                  ((K n).toHistory.activeStage τ) τ) zz b) := by
  filter_upwards [hTle, h2, hvol, hnr] with n hTle h2 hvol hnr
  · intro j c0 U a t ρU ha ht hUρ hfoot τ haτ hτt hjτ hτj z hz zz hzz b hb hbρ hctrl
    exact volume_lower_bound_of_seed_window_footprint (hsup n) (Tn n) (pT n) hTle h2 (hsm n) hvol hnr
      (aSeed n) (haT n) (hck n) (seedTrace n) c0 U ha ht τ haτ hτt
      ((K n).activeStage_eq_of_mem_slab j τ hjτ.le hτj) (hUρ τ haτ hτt hjτ hτj)
      (hfoot τ haτ hτt hjτ hτj) z hz zz hzz b hb hbρ hctrl hκ

theorem eventually_kappa_volume_lower_bound_of_fresh_window_at_last_stage
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {nr : ℕ → ℝ → ℝ}
    {Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {A : ℝ} {T : ℕ → ℝ} {κ : ℝ}
    (hsup : ∀ n, LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (nr n) (A + 3) κ (T n) (K n).toHistory)
    (hTle : ∀ᶠ n in atTop, T n ≤ (Tn n : ℝ))
    (hκ : 0 < κ)
    (h2 : ∀ᶠ n in atTop, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ))
    (hsm : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature
      (K n).toHistory (Tn n) (pT n) 1)
    (hvol : ∀ᶠ n in atTop, ENNReal.ofReal ((A + 3)⁻¹ * (1 : ℝ) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (Tn n)) (Tn n))
        (pT n) 1)
    (hnr : ∀ᶠ n in atTop, ∀ w : ℝ, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) →
      nr n w ≤ 1)
    (haT : ∀ n, aSeed n ≤ Tn n)
    (hck : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory
      ((K n).toHistory.activeStage (aSeed n)) ((K n).toHistory.activeStage (Tn n))
      ((K n).toHistory.activeStage_mono (haT n)) (pT n)) :
    ∀ᶠ n in atTop, ∀ (c : ((K n).toHistory.stage (Fin.last (K n).toHistory.eventCount)).Carrier)
      (U : Set ((K n).toHistory.stage (Fin.last (K n).toHistory.eventCount)).Carrier)
      (a t ρU : ℝ),
      (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (K n).toHistory.time (Fin.last (K n).toHistory.eventCount) < τ →
        (τ : ℝ) < (K n).toHistory.horizon →
        ∀ z ∈ U, ∀ zz cc : ((K n).toHistory.stageAt τ).Carrier, HEq zz z → HEq cc c →
          riemannianEDistOf ((K n).toHistory.stageMetric
            ((K n).toHistory.activeStage τ) τ) cc zz < ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (K n).toHistory.time (Fin.last (K n).toHistory.eventCount) < τ →
        (τ : ℝ) < (K n).toHistory.horizon →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n),
          ∀ cc : ((K n).toHistory.stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((K n).toHistory.stageMetric
              ((K n).toHistory.activeStage τ) τ)
              ((seedTrace n).point ((K n).toHistory.activeStage τ)
                ((K n).toHistory.activeStage_mono hav)
                ((K n).toHistory.activeStage_mono hvt)) cc +
            ENNReal.ofReal ρU ≤ ENNReal.ofReal ((A + 3) * 1)) →
      ∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (K n).toHistory.time (Fin.last (K n).toHistory.eventCount) < τ →
        (τ : ℝ) < (K n).toHistory.horizon →
        ∀ z ∈ U, ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ 1 / 200 →
          (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              ((K n).toHistory.stageAt τ).Carrier
              ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
              (riemannianBallOf ((K n).toHistory.stageMetric
                ((K n).toHistory.activeStage τ) τ) zz b) := by
  filter_upwards [hTle, h2, hvol, hnr] with n hTle h2 hvol hnr
  · intro c0 U a t ρU ha ht hUρ hfoot τ haτ hτt hjτ hτj z hz zz hzz b hb hbρ hctrl
    exact volume_lower_bound_of_seed_window_footprint (hsup n) (Tn n) (pT n) hTle h2 (hsm n) hvol hnr
      (aSeed n) (haT n) (hck n) (seedTrace n) c0 U ha ht τ haτ hτt
      ((K n).toHistory.activeStage_eq_last_of_time_last_le τ hjτ.le)
      (hUρ τ haτ hτt hjτ hτj) (hfoot τ haτ hτt hjτ hτj) z hz zz hzz b hb hbρ hctrl hκ

theorem exists_kappa_volume_lower_bound_of_fresh_window
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {nr : ℕ → ℝ → ℝ}
    {Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon}
    {pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier}
    {R : ℕ → ℝ}
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℕ → ℝ,
      (∀ᶠ n in atTop, T n ≤ (Tn n : ℝ)) ∧
      ∀ n, LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (nr n) A κ (T n) (K n).toHistory)
    {A : ℝ} (hA : 1 < A)
    (h2 : ∀ᶠ n in atTop, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ))
    (hsm : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature
      (K n).toHistory (Tn n) (pT n) 1)
    (hvol : ∀ᶠ n in atTop, ENNReal.ofReal ((A + 3)⁻¹ * (1 : ℝ) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (Tn n)) (Tn n))
        (pT n) 1)
    (hnr : ∀ᶠ n in atTop, ∀ w : ℝ, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn n : ℝ) →
      nr n w ≤ 1)
    (haT : ∀ n, aSeed n ≤ Tn n)
    (hck : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory
      ((K n).toHistory.activeStage (aSeed n)) ((K n).toHistory.activeStage (Tn n))
      ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) :
    ∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
      Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop ∧
      ∀ᶠ n in atTop, ∀ (j : Fin (K n).toHistory.eventCount)
        (c : ((K n).toHistory.stage j.castSucc).Carrier)
        (U : Set ((K n).toHistory.stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (K n).toHistory.time j.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j.succ →
          ∀ z ∈ U, ∀ zz cc : ((K n).toHistory.stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((K n).toHistory.stageMetric
              ((K n).toHistory.activeStage τ) τ) cc zz < ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (K n).toHistory.time j.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j.succ →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n),
            ∀ cc : ((K n).toHistory.stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((K n).toHistory.stageMetric
                ((K n).toHistory.activeStage τ) τ)
                ((seedTrace n).point ((K n).toHistory.activeStage τ)
                  ((K n).toHistory.activeStage_mono hav)
                  ((K n).toHistory.activeStage_mono hvt)) cc +
              ENNReal.ofReal ρU ≤ ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (K n).toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (K n).toHistory.time j.castSucc < τ → (τ : ℝ) < (K n).toHistory.time j.succ →
          ∀ z ∈ U, ∀ zz : ((K n).toHistory.stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n →
            (K n).toHistory.isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                ((K n).toHistory.stageAt τ).Carrier
                ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ) τ)
                (riemannianBallOf ((K n).toHistory.stageMetric
                  ((K n).toHistory.activeStage τ) τ) zz b) := by
  have hA0 : (0 : ℝ) < A := lt_trans zero_lt_one hA
  obtain ⟨κ, hκ, T, hTle, hsup⟩ := hfresh (A + 3) (by linarith)
  refine ⟨κ, fun _ => 1 / 200, hκ, ?_, ?_⟩
  · have hRlim : Tendsto R atTop atTop :=
      tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact (Real.tendsto_sqrt_atTop.comp hRlim).const_mul_atTop (by norm_num)
  · exact eventually_kappa_volume_lower_bound_of_fresh_window hsup hTle hκ h2 hsm hvol hnr
      haT hck seedTrace

theorem exists_kappa_volume_lower_bound_of_fresh_window_fourfold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ) {Ctime₀ : ℝ≥0} {a₀ : ℝ}
    {T₀ Qt : ℕ → ℝ}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory) :
    ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
          (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
          (∀ᶠ k in atTop,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
          (∀ k, ∃ j : Fin (Kh k).eventCount, (Kh k).time j.castSucc < (σ k : ℝ) ∧
          (σ k : ℝ) < (Kh k).time j.succ) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → Surgery.Topology.CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount),
            max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time i.succ →
              Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time
            i.succ → q.delta ((Ho n).time i.succ) ≤ δ₀ Ctime₀ n) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ ζ Ctime₀ n) →
          (∀ n : ℕ, Rn Ctime₀ n ≤ (p n).modelRadius) →
          (∀ n : ℕ, m₀ Ctime₀ n ≤ (p n).modelOrder) →
          (∀ n i hi b, max (0 : ℝ) 1 ≤ Cb Ctime₀ n * ((recordsK n i hi).static b).neck.scale) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ Tδ : ℝ, ∀ (n : ℕ) (τ : ℝ), Tδ ≤ τ →
            (p n).recenterConstant * (p n).delta τ ≤ 1 / 2) →
          (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ τ : ℝ, T ≤ τ → ∀ n (i : Fin (Ho n).eventCount),
            (Ho n).time i.succ ∈ Icc (τ / 2) τ →
            ∀ (hi : max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time i.succ) h,
              (recordsK n i hi).nominalRadius h ≤ ε * q.neckRadius τ) →
          (∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
            (Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop) ∧
            (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
        (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                  ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)))) := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt Qs p recordsK _ _ _ _ _ _ _ _ _ _
  have hA0 : (0 : ℝ) < A := lt_trans zero_lt_one hA
  obtain ⟨κ, hκ, Tf, hsup⟩ := hfresh (A + 3) (add_pos hA0 (by norm_num))
  have hfres : ∀ A' : ℝ, 0 < A' → ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℕ → ℝ,
      (∀ᶠ n in atTop, T n ≤ (Tn n : ℝ)) ∧
      ∀ n, LongTime.PickedBallKappaSeed.KappaSeedWindowFwd
        (fun w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n)) A' κ (T n)
        (K n).toHistory := by
    intro A' hA'
    obtain ⟨κ', hκ', Tf', hsup'⟩ := hfresh A' hA'
    refine ⟨κ', hκ', fun n => Tf' / c n, ?_, ?_⟩
    · filter_upwards [Filter.eventually_nat_add_one_ge Tf'] with n hn
      have hTf' : Tf' ≤ (Tno n : ℝ) := hn.trans (hk n)
      change Tf' / c n ≤ ((Tno n : ℝ) / c n)
      exact div_le_div_of_nonneg_right hTf' (hc n).le
    · intro n
      exact DifferentialGeometry.RicciFlow.LongTime.fresh_rescale_adapter hsup' ind c hc n
  have hprep := (Filter.eventually_nat_add_one_ge Tf).mono fun n hn =>
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.freshK_prep hanti (Ho n) (Tno n) (pTo n) (hr n) hA0
      (hn.trans (hk n)) (h2r n) (hvolo n)
      ((le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)).trans (hRr n)) (hRρ n)
  exact exists_kappa_volume_lower_bound_of_fresh_window (K := K)
    (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
    (Tn := Tn) (aSeed := aSeed) (pT := pT) (R := R) hfres hA
    (hprep.mono fun n hn => hn.2.1) (fun n => hsm n)
    (hprep.mono fun n hn => hn.2.2.1) (hprep.mono fun n hn => hn.2.2.2)
    haT hclock seedTrace hRr

theorem exists_kappa_volume_lower_bound_of_fresh_window_eightfold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ) {Ctime₀ : ℝ≥0} {a₀ : ℝ}
    {T₀ Qt : ℕ → ℝ}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory) :
    ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl (LongTime.p6FineEta ε)
            (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))
            (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))
            (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)).toNNReal (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
          (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
          (∀ᶠ k in atTop,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
          (∀ k, ∃ j : Fin (Kh k).eventCount, (Kh k).time j.castSucc < (σ k : ℝ) ∧
          (σ k : ℝ) < (Kh k).time j.succ) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → Surgery.Topology.CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount),
            max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time i.succ →
              Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time
            i.succ → q.delta ((Ho n).time i.succ) ≤ δ₀ Ctime₀ n) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ ζ Ctime₀ n) →
          (∀ n : ℕ, Rn Ctime₀ n ≤ (p n).modelRadius) →
          (∀ n : ℕ, m₀ Ctime₀ n ≤ (p n).modelOrder) →
          (∀ n i hi b, max (0 : ℝ) 1 ≤ Cb Ctime₀ n * ((recordsK n i hi).static b).neck.scale) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ Tδ : ℝ, ∀ (n : ℕ) (τ : ℝ), Tδ ≤ τ →
            (p n).recenterConstant * (p n).delta τ ≤ 1 / 2) →
          (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ τ : ℝ, T ≤ τ → ∀ n (i : Fin (Ho n).eventCount),
            (Ho n).time i.succ ∈ Icc (τ / 2) τ →
            ∀ (hi : max (T₀ n) (c n * ((σ n : ℝ) - L n / R n)) ≤ (Ho n).time i.succ) h,
              (recordsK n i hi).nominalRadius h ≤ ε * q.neckRadius τ) →
          (∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
            (Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop) ∧
            (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
        (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                  ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)))) := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt Qs p recordsK _ _ _ _ _ _ _ _ _ _
  have hA0 : (0 : ℝ) < A := lt_trans zero_lt_one hA
  obtain ⟨κ, hκ, Tf, hsup⟩ := hfresh (A + 3) (add_pos hA0 (by norm_num))
  have hfres : ∀ A' : ℝ, 0 < A' → ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℕ → ℝ,
      (∀ᶠ n in atTop, T n ≤ (Tn n : ℝ)) ∧
      ∀ n, LongTime.PickedBallKappaSeed.KappaSeedWindowFwd
        (fun w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n)) A' κ (T n)
        (K n).toHistory := by
    intro A' hA'
    obtain ⟨κ', hκ', Tf', hsup'⟩ := hfresh A' hA'
    refine ⟨κ', hκ', fun n => Tf' / c n, ?_, ?_⟩
    · filter_upwards [Filter.eventually_nat_add_one_ge Tf'] with n hn
      have hTf' : Tf' ≤ (Tno n : ℝ) := hn.trans (hk n)
      change Tf' / c n ≤ ((Tno n : ℝ) / c n)
      exact div_le_div_of_nonneg_right hTf' (hc n).le
    · intro n
      exact DifferentialGeometry.RicciFlow.LongTime.fresh_rescale_adapter hsup' ind c hc n
  have hprep := (Filter.eventually_nat_add_one_ge Tf).mono fun n hn =>
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.freshK_prep hanti (Ho n) (Tno n) (pTo n) (hr n) hA0
      (hn.trans (hk n)) (h2r n) (hvolo n)
      ((le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)).trans (hRr n)) (hRρ n)
  exact exists_kappa_volume_lower_bound_of_fresh_window (K := K)
    (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
    (Tn := Tn) (aSeed := aSeed) (pT := pT) (R := R) hfres hA
    (hprep.mono fun n hn => hn.2.1) (fun n => hsm n)
    (hprep.mono fun n hn => hn.2.2.1) (hprep.mono fun n hn => hn.2.2.2)
    haT hclock seedTrace hRr

theorem exists_volume_lower_bound_terminal_of_fresh_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {a₀ : ℝ}
    {T₀ Qt : ℕ → ℝ}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory) :
    ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
          (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
          (∀ᶠ k in atTop,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → Surgery.Topology.CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
            (Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop) ∧
            (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
        (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                  ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)) ∧
            (∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
        (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
          ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                  ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
          ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)))) := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt Qs p recordsK _ _ _ _ _ _ _
  have hA0 : (0 : ℝ) < A := lt_trans zero_lt_one hA
  obtain ⟨κ, hκ, Tf, hsup⟩ := hfresh (A + 3) (add_pos hA0 (by norm_num))
  have hsupK := DifferentialGeometry.RicciFlow.LongTime.fresh_rescale_adapter hsup ind c hc
  have hprep := (Filter.eventually_nat_add_one_ge Tf).mono fun n hn =>
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.freshK_prep hanti (Ho n) (Tno n) (pTo n) (hr n) hA0
      (hn.trans (hk n)) (h2r n) (hvolo n)
      ((le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)).trans (hRr n)) (hRρ n)
  refine ⟨κ, fun _ => 1 / 200, hκ, hradii, ?_, ?_⟩
  · exact eventually_kappa_volume_lower_bound_of_fresh_window (K := K)
      (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
      (Tn := Tn) (aSeed := aSeed) (pT := pT) (A := A) (T := fun n => Tf / c n)
      (κ := κ) hsupK (hprep.mono fun n hn => hn.1) hκ
      (hprep.mono fun n hn => hn.2.1) (fun n => hsm n)
      (hprep.mono fun n hn => hn.2.2.1) (hprep.mono fun n hn => hn.2.2.2)
      haT hclock seedTrace
  · exact eventually_kappa_volume_lower_bound_of_fresh_window_at_last_stage (K := K)
      (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
      (Tn := Tn) (aSeed := aSeed) (pT := pT) (A := A) (T := fun n => Tf / c n)
      (κ := κ) hsupK (hprep.mono fun n hn => hn.1) hκ
      (hprep.mono fun n hn => hn.2.1) (fun n => hsm n)
      (hprep.mono fun n hn => hn.2.2.1) (hprep.mono fun n hn => hn.2.2.2)
      haT hclock seedTrace

theorem exists_volume_lower_bound_terminal_of_fresh_window_of_eight_mul_le_scalar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {a₀ : ℝ}
    {T₀ Qt : ℕ → ℝ}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory) :
    ∀ A : ℝ, 1 < A → ∀ (ind : ℕ → ℕ),
        let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
        ∀ (Tno : ∀ k, Icc (0 : ℝ) (Ho k).toHistory.horizon)
          (pTo : ∀ k, ((Ho k).toHistory.stageAt (Tno k)).Carrier) (r : ℕ → ℝ)
          (hr : ∀ k, 0 < r k), (∀ k : ℕ, (k : ℝ) + 1 ≤ (Tno k : ℝ)) →
          (∀ k, 2 * r k ^ 2 < (Tno k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Ho k).toHistory (Tno k) (pTo k) (r k)) →
          (∀ k, ENNReal.ofReal (A⁻¹ * r k ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ((Ho k).toHistory.stageMetric
            ((Ho k).toHistory.activeStage (Tno k)) (Tno k)) (pTo k) (r k)) →
        let c : ℕ → ℝ := fun k => r k ^ 2
        let hc : ∀ k, 0 < c k := fun k => pow_pos (hr k) 2
        let K : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => (Ho k).rescale (c k) (hc k)
        let Kh : ℕ → ObservedHistory.{u} := fun k => (K k).toHistory
        let Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon := fun k => (Ho k).rescaleTime (hc k) (Tno k)
        let pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier := fun k =>
          (Ho k).castRescale (hc k) (Tno k) (pTo k)
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
          (∀ k, T₀ k ≤ c k * (aSeed k : ℝ)) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) → (∀ k, Qt k < R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl (LongTime.p6FineEta ε)
            (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))
            (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))
            (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)).toNNReal (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
          (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          (∀ k, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ σ k - L k ^ 2 / R k) →
          (∀ k, y k ∈ riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
            ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
              ((Kh k).activeStage_mono (hsT k))) ((A + 1) * 1)) →
          (∀ᶠ k in atTop,
            riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                  ((Kh k).activeStage_mono (hsT k))) (y k) +
              ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((A + 3) * 1)) →
          (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
            (σ k : ℝ) < (Kh k).horizon) →
          (∀ k : ℕ, (k : ℝ) + 1 < R k) →
        let Qs : ℕ → ℝ := fun n => max (((n : ℝ) + 1) / c n) (q.neckRadius (Tno n) ^ 2)⁻¹
        (∀ (p : ℕ → Surgery.Topology.CutoffParameters)
          (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n)),
          (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
          (∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
            q.delta ((Ho n).time i.succ) ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1)) →
          (∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) →
          (∀ n : ℕ, n + 2 ≤ (p n).modelOrder) →
          (∀ n i hi b, 1 ≤ a₀ * ((recordsK n i hi).static b).neck.scale) →
          (∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c n) (Qs n) ≤
            ((recordsK n i hi).static b).neck.scale) →
          (∃ (κ : ℝ) (ρV : ℕ → ℝ), 0 < κ ∧
            (Tendsto (fun n => ρV n * Real.sqrt (R n)) atTop atTop) ∧
            (∀ᶠ n in atTop, ∀ (j : Fin (Kh n).eventCount) (c : ((Kh n).stage j.castSucc).Carrier)
        (U : Set ((Kh n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                  ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time j.castSucc < τ → (τ : ℝ) < (Kh n).time j.succ →
          ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)) ∧
            (∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
        (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
        (Tn n : ℝ) - 1 ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
          ∀ z ∈ U, ∀ zz cc : ((Kh n).stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
          ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n), ∀ cc : ((Kh n).stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                ((seedTrace n).point ((Kh n).activeStage τ) ((Kh n).activeStage_mono hav)
                  ((Kh n).activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal ((A + 3) * 1)) →
        ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
          ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
          ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
                ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
                (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b)))) := by
  intro A hA ind Ho Tno pTo r hr hk h2r hsmo hvolo c hc K Kh Tn pT aSeed haT hclock h1 hsm hlate
    seedTrace σ y R hsT has L hRdef hRpos hRr hQR hL hsel hgood hwin hwin' hRt hradii hRρ hroom
    hball hdistσ hev hlt Qs p recordsK _ _ _ _ _ _ _
  have hA0 : (0 : ℝ) < A := lt_trans zero_lt_one hA
  obtain ⟨κ, hκ, Tf, hsup⟩ := hfresh (A + 3) (add_pos hA0 (by norm_num))
  have hsupK := DifferentialGeometry.RicciFlow.LongTime.fresh_rescale_adapter hsup ind c hc
  have hprep := (Filter.eventually_nat_add_one_ge Tf).mono fun n hn =>
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.freshK_prep hanti (Ho n) (Tno n) (pTo n) (hr n) hA0
      (hn.trans (hk n)) (h2r n) (hvolo n)
      ((le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)).trans (hRr n)) (hRρ n)
  refine ⟨κ, fun _ => 1 / 200, hκ, hradii, ?_, ?_⟩
  · exact eventually_kappa_volume_lower_bound_of_fresh_window (K := K)
      (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
      (Tn := Tn) (aSeed := aSeed) (pT := pT) (A := A) (T := fun n => Tf / c n)
      (κ := κ) hsupK (hprep.mono fun n hn => hn.1) hκ
      (hprep.mono fun n hn => hn.2.1) (fun n => hsm n)
      (hprep.mono fun n hn => hn.2.2.1) (hprep.mono fun n hn => hn.2.2.2)
      haT hclock seedTrace
  · exact eventually_kappa_volume_lower_bound_of_fresh_window_at_last_stage (K := K)
      (nr := fun n w => q.neckRadius (4 * (c n * w) / 3) / Real.sqrt (c n))
      (Tn := Tn) (aSeed := aSeed) (pT := pT) (A := A) (T := fun n => Tf / c n)
      (κ := κ) hsupK (hprep.mono fun n hn => hn.1) hκ
      (hprep.mono fun n hn => hn.2.1) (fun n => hsm n)
      (hprep.mono fun n hn => hn.2.2.1) (hprep.mono fun n hn => hn.2.2.2)
      haT hclock seedTrace



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

universe v

theorem hfresh_of_certifiedTower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {g : P.Metric} {Cdist : ℝ≥0} {εReserve : ℝ}
    (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve)
    (hcert : ∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hF : F.tower = T.toChain.tower) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t)
    (hP3 : CollarWindowSupply.{v} pB) (hprof : ModelConstraintsSupply pB εProf.{v})
    (hacc₀ : pB.modelAccuracy ≤
      epsilon0 Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory := by
  intro A hA
  obtain ⟨κ, hκ, Tf, -, h⟩ :=
    freshSupply_q_of_certifiedTower T hcert F hF q hq hP3 hprof hacc₀ hA
  exact ⟨κ, hκ, Tf, h⟩

end DifferentialGeometry.RicciFlow.LongTime
