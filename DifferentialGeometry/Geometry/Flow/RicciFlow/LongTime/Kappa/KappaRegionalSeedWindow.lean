module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaRegionalCenter
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaSeedWindowScale

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regionalKappa_of_seedWindow_center {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        (∀ w : ℝ, (t : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (t : ℝ) → nr w ≤ r) →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ')
    (ind : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n))
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n) (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (hanti : AntitoneOn nr (Ici 0))
    (hseedWin : ∀ᶠ n in atTop, nr ((t n : ℝ) - r n ^ 2 / 2) ≤ r n) :
    ∀ᶠ n in atTop,
      ∀ (j : Fin (F.tower.history (ind n)).eventCount)
        (c : ((F.tower.history (ind n)).stage j.castSucc).Carrier)
        (U : Set ((F.tower.history (ind n)).stage j.castSucc).Carrier) (a v ρU : ℝ),
      (t n : ℝ) - r n ^ 2 / 2 ≤ a → v ≤ (t n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon),
        a ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
        (F.tower.history (ind n)).time j.castSucc < τ →
        (τ : ℝ) < (F.tower.history (ind n)).time j.succ →
        ∀ z ∈ U,
        ∀ zz cc : ((F.tower.history (ind n)).toHistory.stageAt τ).Carrier,
        HEq zz z → HEq cc c →
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage τ) τ) cc zz < ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon),
        a ≤ (τ : ℝ) → (τ : ℝ) ≤ v →
        (F.tower.history (ind n)).time j.castSucc < τ →
        (τ : ℝ) < (F.tower.history (ind n)).time j.succ →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ t n),
        ∀ cc : ((F.tower.history (ind n)).toHistory.stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage τ) τ)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage τ)
              ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
              ((F.tower.history (ind n)).toHistory.activeStage_mono hvt)) cc +
              ENNReal.ofReal ρU ≤ ENNReal.ofReal (A * r n)) →
      RegionalKappa (F.tower.history (ind n)) j U a v (r n / 200) κ := by
  obtain ⟨T, -, hK⟩ := hW
  have hnrs := seedScale_of_seedWindow hanti htime hseedWin
  filter_upwards [hlate.eventually_ge_atTop T, hnrs] with n hn hns
  intro j c U a v ρU ha hv hUc hdistV τ haτ hτv hs1 hs2 z hz zz hzz b hb hbr hball
  have hr0 : 0 < r n := (hsmall n).1
  have hav : aSeed n ≤ τ := by
    change (aSeed n : ℝ) ≤ (τ : ℝ)
    rw [hclock n]
    nlinarith [sq_nonneg (r n)]
  have hvt : τ ≤ t n := by
    change (τ : ℝ) ≤ (t n : ℝ)
    linarith
  have hcc : HEq (cast (type_eq_of_heq hzz).symm c) c := cast_heq _ _
  have hx := DifferentialGeometry.riemannianEDistOf_lt_of_add_le
    ((F.tower.history (ind n)).toHistory.stageMetric
      ((F.tower.history (ind n)).toHistory.activeStage τ) τ)
    (hUc τ haτ hτv hs1 hs2 z hz zz _ hzz hcc)
    (hdistV τ haτ hτv hs1 hs2 hav hvt _ hcc)
  have h := hK (ind n) (t n) (p n) (r n) hn (htime n) (hsmall n) (hvol n) hns (aSeed n)
    (haT n) (hclock n) (seedTrace n) τ hav hvt (by linarith) zz hx b hb.le
    (by linarith) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem hκRF_of_seedWindow_center (Kh : ℕ → EventData.ObservedHistory.{u}) {nr : ℝ → ℝ} {A κ : ℝ}
    (hκ : 0 ≤ κ)
    (hW : ∃ T : ℝ, 0 < T ∧
      ∀ n, ∀ (t : Icc (0 : ℝ) (Kh n).horizon) (p : ((Kh n).stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature (Kh n) t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((Kh n).stageMetric ((Kh n).activeStage t) t) p r →
        (∀ w : ℝ, (t : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (t : ℝ) → nr w ≤ r) →
        ∀ (aSeed : Icc (0 : ℝ) (Kh n).horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace (Kh n) ((Kh n).activeStage aSeed)
          ((Kh n).activeStage t) ((Kh n).activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (seedTrace.point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
            ((Kh n).activeStage_mono hvt)) (A * r),
        ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → (Kh n).isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Kh n).stageMetric ((Kh n).activeStage v) v) x ρ')
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (r ρV : ℕ → ℝ)
    (hlate : Tendsto (fun n => (Tn n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hρV : ∀ n, ρV n ≤ r n / 200)
    (hanti : AntitoneOn nr (Ici 0))
    (hseedWin : ∀ᶠ n in atTop, nr ((Tn n : ℝ) - r n ^ 2 / 2) ≤ r n) :
    ∀ᶠ n in atTop, ∀ (c : ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier)
      (U : Set ((Kh n).stage (Fin.last (Kh n).eventCount)).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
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
            ENNReal.ofReal (A * r n)) →
      ∀ (τ : Icc (0 : ℝ) (Kh n).horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
        (Kh n).time (Fin.last (Kh n).eventCount) < τ → (τ : ℝ) < (Kh n).horizon →
        ∀ z ∈ U, ∀ zz : ((Kh n).stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n → (Kh n).isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh n).stageAt τ).Carrier
              ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
              (riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage τ) τ) zz b) := by
  obtain ⟨T, -, hK⟩ := hW
  have hnrs := seedScale_of_seedWindow hanti htime hseedWin
  filter_upwards [hlate.eventually_ge_atTop T, hnrs] with n hn hns
  intro c U a t ρU ha ht hUc hdistV τ haτ hτt hs1 hs2 z hz zz hzz b hb hbr hball
  have hr0 : 0 < r n := (hsmall n).1
  have hav : aSeed n ≤ τ := by
    change (aSeed n : ℝ) ≤ (τ : ℝ)
    rw [hclock n]
    nlinarith [sq_nonneg (r n)]
  have hvt : τ ≤ Tn n := by
    change (τ : ℝ) ≤ (Tn n : ℝ)
    linarith
  have hcc : HEq (cast (type_eq_of_heq hzz).symm c) c := cast_heq _ _
  have hx := DifferentialGeometry.riemannianEDistOf_lt_of_add_le
    ((Kh n).stageMetric ((Kh n).activeStage τ) τ)
    (hUc τ haτ hτt hs1 hs2 z hz zz _ hzz hcc)
    (hdistV τ haτ hτt hs1 hs2 hav hvt _ hcc)
  have h := hK n (Tn n) (pT n) (r n) hn (htime n) (hsmall n) (hvol n) hns (aSeed n)
    (haT n) (hclock n) (seedTrace n) τ hav hvt (by linarith) zz hx b hb.le
    (by linarith [hρV n]) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem hκRF_of_tower_seedWindow {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {A κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        (∀ w : ℝ, (t : ℝ) - r ^ 2 / 2 ≤ w → w ≤ (t : ℝ) → nr w ≤ r) →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ')
    (ind : ℕ → ℕ)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ Tn n)
    (pT : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (Tn n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (pT n))
    (r ρV : ℕ → ℝ)
    (hlate : Tendsto (fun n => (Tn n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (Tn n) (pT n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (Tn n)) (Tn n)) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hρV : ∀ n, ρV n ≤ r n / 200)
    (hanti : AntitoneOn nr (Ici 0))
    (hseedWin : ∀ᶠ n in atTop, nr ((Tn n : ℝ) - r n ^ 2 / 2) ≤ r n) :
    ∀ᶠ n in atTop,
      ∀ (c : ((F.tower.history (ind n)).toHistory.stage
          (Fin.last (F.tower.history (ind n)).toHistory.eventCount)).Carrier)
        (U : Set ((F.tower.history (ind n)).toHistory.stage
          (Fin.last (F.tower.history (ind n)).toHistory.eventCount)).Carrier) (a t ρU : ℝ),
      (Tn n : ℝ) - r n ^ 2 / 2 ≤ a → t ≤ (Tn n : ℝ) →
      (∀ (τ : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon), a ≤ (τ : ℝ) →
        (τ : ℝ) ≤ t →
        (F.tower.history (ind n)).toHistory.time
          (Fin.last (F.tower.history (ind n)).toHistory.eventCount) < τ →
        (τ : ℝ) < (F.tower.history (ind n)).toHistory.horizon →
        ∀ z ∈ U, ∀ zz cc : ((F.tower.history (ind n)).toHistory.stageAt τ).Carrier,
          HEq zz z → HEq cc c →
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage τ) τ) cc zz <
            ENNReal.ofReal ρU) →
      (∀ (τ : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon), a ≤ (τ : ℝ) →
        (τ : ℝ) ≤ t →
        (F.tower.history (ind n)).toHistory.time
          (Fin.last (F.tower.history (ind n)).toHistory.eventCount) < τ →
        (τ : ℝ) < (F.tower.history (ind n)).toHistory.horizon →
        ∀ (hav : aSeed n ≤ τ) (hvt : τ ≤ Tn n),
        ∀ cc : ((F.tower.history (ind n)).toHistory.stageAt τ).Carrier, HEq cc c →
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage τ) τ)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage τ)
              ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
              ((F.tower.history (ind n)).toHistory.activeStage_mono hvt)) cc +
              ENNReal.ofReal ρU ≤ ENNReal.ofReal (A * r n)) →
      ∀ (τ : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon), a ≤ (τ : ℝ) →
        (τ : ℝ) ≤ t →
        (F.tower.history (ind n)).toHistory.time
          (Fin.last (F.tower.history (ind n)).toHistory.eventCount) < τ →
        (τ : ℝ) < (F.tower.history (ind n)).toHistory.horizon →
        ∀ z ∈ U, ∀ zz : ((F.tower.history (ind n)).toHistory.stageAt τ).Carrier, HEq zz z →
        ∀ b : ℝ, 0 < b → b ≤ ρV n →
          (F.tower.history (ind n)).toHistory.isParabolicallyRmControlledBall τ zz b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              ((F.tower.history (ind n)).toHistory.stageAt τ).Carrier
              ((F.tower.history (ind n)).toHistory.stageMetric
                ((F.tower.history (ind n)).toHistory.activeStage τ) τ)
              (riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
                ((F.tower.history (ind n)).toHistory.activeStage τ) τ) zz b) :=
  hκRF_of_seedWindow_center (fun n => (F.tower.history (ind n)).toHistory) hκ
    (hW.imp fun _ h => ⟨h.1, fun n => h.2 (ind n)⟩) Tn aSeed haT pT seedTrace r ρV hlate htime
    hsmall hvol hclock hρV hanti hseedWin

end DifferentialGeometry.RicciFlow.LongTime
