module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BootstrapBallGridTransport

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open EventData.ObservedHistory

theorem hderivLStar_of_hgood_stayStar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {Cg : ℝ} (hCg4 : 4 ≤ Cg)
    (hstayStar :
      ∀ (T r : ℝ), 0 < T → 0 < r →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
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
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
            ∀ (first : Fin ((Kh k).eventCount + 1)) (hfl : first ≤ (i k).castSucc),
            ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                (r / Real.sqrt (R k)),
            ∀ (B : Surgery.Topology.BackwardPointTrace (Kh k) first (i k).castSucc hfl z)
              (i' : Fin (Kh k).eventCount) (hf : first ≤ i'.castSucc)
              (hij : i'.castSucc ≤ (i k).castSucc),
            ∀ v' ∈ Ioo ((Kh k).time i'.castSucc) ((Kh k).time i'.succ), v' < t →
              t - T / R k ≤ v' →
              (t - v') * max (max 4 Cg * R k) (((Kh k).event (i k)).incoming.flow.scalar t z) ≤
                1 / (2 * max (Ctime : ℝ) 1) →
              Cg * R k < ((Kh k).event i').incoming.flow.scalar v' (B.point i'.castSucc hf hij) →
            ∀ (vv : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ vv) (hvs : vv ≤ σ k),
              (vv : ℝ) = v' →
            ∀ x : ((Kh k).stageAt vv).Carrier, HEq x (B.point i'.castSucc hf hij) →
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage vv) vv)
                  ((seedTrace k).point ((Kh k).activeStage vv) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) x ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k))) :
      ∀ (T r : ℝ), 0 < T → 0 < r →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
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
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
            (∀ (first : Fin ((Kh k).eventCount + 1)) (hfl : first ≤ (i k).castSucc),
              ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                  (r / Real.sqrt (R k)),
              ∀ (B : Surgery.Topology.BackwardPointTrace (Kh k) first (i k).castSucc hfl z)
                (i' : Fin (Kh k).eventCount) (hf : first ≤ i'.castSucc)
                (hij : i'.castSucc < (i k).castSucc),
              ∀ v' ∈ Ioo ((Kh k).time i'.castSucc) ((Kh k).time i'.succ), t - T / R k ≤ v' →
                Cg * R k < ((Kh k).event i').incoming.flow.scalar v'
                  (B.point i'.castSucc hf hij.le) →
                (t - v') * max (max 4 Cg * R k) (((Kh k).event (i k)).incoming.flow.scalar t z) ≤
                  1 / (2 * max (Ctime : ℝ) 1) →
                |derivWithin (fun w' => ((Kh k).event i').incoming.flow.scalar w'
                    (B.point i'.castSucc hf hij.le)) (Iic v') v'| ≤
                  Ctime * ((Kh k).event i').incoming.flow.scalar v'
                    (B.point i'.castSucc hf hij.le) ^ 2) ∧
            ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                (r / Real.sqrt (R k)),
              ∀ v' ∈ Ioo ((Kh k).time (i k).castSucc) t, t - T / R k ≤ v' →
                Cg * R k < ((Kh k).event (i k)).incoming.flow.scalar v' z →
                (t - v') * max (max 4 Cg * R k) (((Kh k).event (i k)).incoming.flow.scalar t z) ≤
                  1 / (2 * max (Ctime : ℝ) 1) →
                |derivWithin (fun w' => ((Kh k).event (i k)).incoming.flow.scalar w' z)
                    (Iic v') v'| ≤
                  Ctime * ((Kh k).event (i k)).incoming.flow.scalar v' z ^ 2 := by
  intro T r hT hr ind c hc Kh Tn pT hTc aSeed haT hclock hone hsm seedTrace σ y R hsT has L hRdef
    hRpos hRr hL hsel hgood haS hTnS hroom hradii i hi
  have hst := hstayStar T r hT hr
    ind c hc Tn pT hTc aSeed haT hclock hone hsm seedTrace σ y R hsT has L
    hRdef hRpos hRr hL hsel hgood haS hTnS hroom hradii i hi
  have h2T : (0 : ℝ) < 2 * T := by positivity
  filter_upwards [hst, hL.eventually_ge_atTop (2 * T + 1), haS (2 * T) h2T] with k hsk hLk haSk
  intro p' q hq hcross
  have hRk := hRpos k
  have hσs : (σ k : ℝ) = (Kh k).time (i k).succ := hi k
  have hcs : (Kh k).time (i k).castSucc < (Kh k).time (i k).succ :=
    (Kh k).time_strictMono Fin.castSucc_lt_succ
  have hTR : 0 < T / R k := div_pos hT hRk
  have hL2 : 2 * T / R k ≤ L k ^ (2 : ℕ) / R k := by
    refine div_le_div_of_nonneg_right ?_ hRk.le
    nlinarith [mul_le_mul hLk hLk (by linarith) (by linarith)]
  have h2TR : 2 * T / R k = T / R k + T / R k := by ring
  have h4R : 4 * R k ≤ Cg * R k := mul_le_mul_of_nonneg_right hCg4 hRk.le
  filter_upwards [hsk p' q hq hcross, Ioo_mem_nhdsLT (show max ((Kh k).time (i k).castSucc)
      ((Kh k).time (i k).succ - T / R k) < (Kh k).time (i k).succ from max_lt hcs (by linarith))]
    with t hstt ht
  have ht1 : (Kh k).time (i k).castSucc < t := lt_of_le_of_lt (le_max_left _ _) ht.1
  have ht2 : (Kh k).time (i k).succ - T / R k < t := lt_of_le_of_lt (le_max_right _ _) ht.1
  have haA : (aSeed k : ℝ) ≤ t - T / R k := by linarith
  have hbσ : t ≤ (σ k : ℝ) := by linarith [ht.2]
  have haL : (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ t - T / R k := by linarith
  refine ⟨?_, ?_⟩
  · intro first hfl z hz B i' hf hij v' hv' hwin hRv' hg
    have hsi : i'.succ ≤ (i k).castSucc := by
      rw [Fin.le_def]
      have h := Fin.lt_def.mp hij
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
      omega
    have hlt : v' < t :=
      lt_of_lt_of_le hv'.2 (((Kh k).time_strictMono.monotone hsi).trans ht1.le)
    have hv0 : 0 ≤ v' := ((Kh k).time_nonneg _).trans hv'.1.le
    have hvH : v' ≤ (Kh k).horizon := hv'.2.le.trans ((Kh k).time_le_horizon_at _)
    let vv : Icc (0 : ℝ) (Kh k).horizon := ⟨v', hv0, hvH⟩
    have hav : aSeed k ≤ vv := show (aSeed k : ℝ) ≤ v' by linarith
    have hvs : vv ≤ σ k := show v' ≤ (σ k : ℝ) by linarith
    exact (Kh k).deriv_incoming_of_hgood i' (B.point i'.castSucc hf hij.le) vv hv'.1 hv'.2
      (q := 4 * R k) (lt_of_le_of_lt h4R hRv').le
      (fun zz hzz h4 => hgood k vv hav hvs (haL.trans hwin) zz
        (hstt first hfl z hz B i' hf hij.le v' hv' hlt hwin hg hRv' vv hav hvs rfl zz hzz) h4)
  · intro z hz v' hv' hwin hRv' hg
    have hv2 : v' < (Kh k).time (i k).succ := hv'.2.trans ht.2
    have hv0 : 0 ≤ v' := ((Kh k).time_nonneg _).trans hv'.1.le
    have hvH : v' ≤ (Kh k).horizon := hv2.le.trans ((Kh k).time_le_horizon_at _)
    let vv : Icc (0 : ℝ) (Kh k).horizon := ⟨v', hv0, hvH⟩
    have hav : aSeed k ≤ vv := show (aSeed k : ℝ) ≤ v' by linarith
    have hvs : vv ≤ σ k := show v' ≤ (σ k : ℝ) by linarith [hv'.2]
    exact (Kh k).deriv_incoming_of_hgood (i k) z vv hv'.1 hv2
      (q := 4 * R k) (lt_of_le_of_lt h4R hRv').le
      (fun zz hzz h4 => hgood k vv hav hvs (haL.trans hwin) zz
        (hstt (i k).castSucc le_rfl z hz (Surgery.Topology.BackwardPointTrace.singleton (Kh k) (i k).castSucc z)
          (i k) le_rfl le_rfl v' ⟨hv'.1, hv2⟩ hv'.2 hwin hg hRv' vv hav hvs rfl zz hzz) h4)

theorem hgradLStar_of_hgood_stayStar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0} {Cg : ℝ} (hCg4 : 4 ≤ Cg)
    (hstayStar :
      ∀ (T r : ℝ), 0 < T → 0 < r →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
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
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
            ∀ (first : Fin ((Kh k).eventCount + 1)) (hfl : first ≤ (i k).castSucc),
            ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                (r / Real.sqrt (R k)),
            ∀ (B : Surgery.Topology.BackwardPointTrace (Kh k) first (i k).castSucc hfl z)
              (i' : Fin (Kh k).eventCount) (hf : first ≤ i'.castSucc)
              (hij : i'.castSucc ≤ (i k).castSucc),
            ∀ v' ∈ Ioo ((Kh k).time i'.castSucc) ((Kh k).time i'.succ), v' < t →
              t - T / R k ≤ v' →
              (t - v') * max (max 4 Cg * R k) (((Kh k).event (i k)).incoming.flow.scalar t z) ≤
                1 / (2 * max (Ctime : ℝ) 1) →
              Cg * R k < ((Kh k).event i').incoming.flow.scalar v' (B.point i'.castSucc hf hij) →
            ∀ (vv : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ vv) (hvs : vv ≤ σ k),
              (vv : ℝ) = v' →
            ∀ x : ((Kh k).stageAt vv).Carrier, HEq x (B.point i'.castSucc hf hij) →
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage vv) vv)
                  ((seedTrace k).point ((Kh k).activeStage vv) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) x ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k))) :
      ∀ (T r : ℝ), 0 < T → 0 < r →
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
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
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
        ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
          (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
          ((Kh k).event (i k)).RegularCrossing p' q →
          ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ,
            ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                (r / Real.sqrt (R k)),
              ∀ v' ∈ Ioo ((Kh k).time (i k).castSucc) t, t - T / R k ≤ v' →
                Cg * R k < ((Kh k).event (i k)).incoming.flow.scalar v' z →
                (t - v') * max (max 4 Cg * R k) (((Kh k).event (i k)).incoming.flow.scalar t z) ≤
                  1 / (2 * max (Ctime : ℝ) 1) →
                ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
                  |Evolution.Curvature.scalarDifferential ((Kh k).event (i k)).incoming.flow v' z ξ| ≤
                    (C2.toNNReal : ℝ) * ((Kh k).event (i k)).incoming.flow.scalar v' z *
                      Real.sqrt (((Kh k).event (i k)).incoming.flow.scalar v' z) *
                      Real.sqrt
                        ((((Kh k).event (i k)).incoming.flow.metric v').inner z ξ ξ) := by
  intro T r hT hr ind c hc Kh Tn pT hTc aSeed haT hclock hone hsm seedTrace σ y R hsT has L hRdef
    hRpos hRr hL hsel hgood haS hTnS hroom hradii i hi
  have hst := hstayStar T r hT hr
    ind c hc Tn pT hTc aSeed haT hclock hone hsm seedTrace σ y R hsT has L
    hRdef hRpos hRr hL hsel hgood haS hTnS hroom hradii i hi
  have h2T : (0 : ℝ) < 2 * T := by positivity
  filter_upwards [hst, hL.eventually_ge_atTop (2 * T + 1), haS (2 * T) h2T] with k hsk hLk haSk
  intro p' q hq hcross
  have hRk := hRpos k
  have hσs : (σ k : ℝ) = (Kh k).time (i k).succ := hi k
  have hcs : (Kh k).time (i k).castSucc < (Kh k).time (i k).succ :=
    (Kh k).time_strictMono Fin.castSucc_lt_succ
  have hTR : 0 < T / R k := div_pos hT hRk
  have hL2 : 2 * T / R k ≤ L k ^ (2 : ℕ) / R k := by
    refine div_le_div_of_nonneg_right ?_ hRk.le
    nlinarith [mul_le_mul hLk hLk (by linarith) (by linarith)]
  have h2TR : 2 * T / R k = T / R k + T / R k := by ring
  have h4R : 4 * R k ≤ Cg * R k := mul_le_mul_of_nonneg_right hCg4 hRk.le
  filter_upwards [hsk p' q hq hcross, Ioo_mem_nhdsLT (show max ((Kh k).time (i k).castSucc)
      ((Kh k).time (i k).succ - T / R k) < (Kh k).time (i k).succ from max_lt hcs (by linarith))]
    with t hstt ht
  have ht1 : (Kh k).time (i k).castSucc < t := lt_of_le_of_lt (le_max_left _ _) ht.1
  have ht2 : (Kh k).time (i k).succ - T / R k < t := lt_of_le_of_lt (le_max_right _ _) ht.1
  have haA : (aSeed k : ℝ) ≤ t - T / R k := by linarith
  have hbσ : t ≤ (σ k : ℝ) := by linarith [ht.2]
  have haL : (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ t - T / R k := by linarith
  intro z hz v' hv' hwin hRv' hg ξ
  have hv0 : 0 ≤ v' := ((Kh k).time_nonneg _).trans hv'.1.le
  have hv2 : v' < (Kh k).time (i k).succ := hv'.2.trans ht.2
  have hvH : v' ≤ (Kh k).horizon := hv2.le.trans ((Kh k).time_le_horizon_at _)
  let vv : Icc (0 : ℝ) (Kh k).horizon := ⟨v', hv0, hvH⟩
  have hav : aSeed k ≤ vv := show (aSeed k : ℝ) ≤ v' by linarith
  have hvs : vv ≤ σ k := show v' ≤ (σ k : ℝ) by linarith [hv'.2]
  have hact : (Kh k).activeStage vv = (i k).castSucc :=
    (Kh k).activeStage_eq_castSucc (i k) vv hv'.1.le hv2
  obtain ⟨zz, hzz⟩ := exists_heq_stageAt (Kh k) hact z
  have hd := hstt (i k).castSucc le_rfl z hz (Surgery.Topology.BackwardPointTrace.singleton (Kh k) (i k).castSucc z)
    (i k) le_rfl le_rfl v' ⟨hv'.1, hv2⟩ hv'.2 hwin hg hRv' vv hav hvs rfl zz hzz
  have hsc := EventData.ObservedHistory.scalar_transport hact (rfl : (vv : ℝ) = v') zz z hzz
  have h4R' : 4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage vv) vv) zz := by
    rw [hsc, EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact h4R.trans hRv'.le
  have hσL : (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (vv : ℝ) := haL.trans hwin
  have hctl := hgood k vv hav hvs hσL zz hd h4R'
  have key : ∀ (m : Fin ((Kh k).eventCount + 1)) (hm : (Kh k).activeStage vv = m)
      (x' : ((Kh k).stage m).Carrier), HEq zz x' →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Kh k).stageMetric m v') ε C1 C2 x',
        W.capTubeHasNeckChart ε := by
    intro m hm x' hx'
    subst hm
    obtain rfl := eq_of_heq hx'
    exact hctl.1
  have hres := key (i k).castSucc hact z hzz
  rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hres
  obtain ⟨W, -⟩ := hres
  have hR0 : 0 ≤ ((Kh k).event (i k)).incoming.flow.scalar v' z := W.Q_pos.le
  exact (W.gradient ξ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C2) hR0) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end DifferentialGeometry.RicciFlow.LongTime
