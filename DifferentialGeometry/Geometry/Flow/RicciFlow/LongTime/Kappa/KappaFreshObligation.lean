module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaBlockBand
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaSeedWinSelect
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.KappaNoncollapsingTowerSeedWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.KappaRegionalNoncollapsingTower

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_kappaNoncollapsing_of_retention_fresh (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory)) (rad : ℕ → ℝ),
      (∀ k : ℕ, N.params.neckRadius ((3 : ℝ) ^ k) = rad (k + 1)) ∧
      (∀ (k : ℕ) (w : ℝ), (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) →
        N.params.neckRadius w = rad (k + 1)) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      N.params.modelAccuracy ≤ epsilon0ScaleSeed N.epsilon N.C1 N.C2 P →
      ∀ (ind : ℕ → ℕ)
        (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ),
      Tendsto (fun n => (t n : ℝ)) atTop atTop →
      (∀ n, 2 * r n ^ 2 < (t n : ℝ)) →
      (∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
        (r n)) →
      (∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n)) →
      ∀ (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (haT : ∀ n, aSeed n ≤ t n), (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      ∀ (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
        ((F.tower.history (ind n)).toHistory.activeStage (t n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
        (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (hst : ∀ n, s n ≤ t n)
        (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
        (hR : ∀ n, 0 < R n),
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
          (s n : ℝ) - T / R n ≤ w →
        ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
          ((F.tower.history (ind n)).toHistory.activeStage w)
          ((F.tower.history (ind n)).toHistory.activeStage (s n))
          ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
        ∀ haw : aSeed n ≤ w,
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage w) w)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
              ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
              ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
            ENNReal.ofReal (A * r n)) →
      (∀ n, R n ≤ (N.params.neckRadius (t n) ^ 2)⁻¹) →
      (∀ᶠ n in atTop, ∀ k : ℕ, (t n : ℝ) - r n ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k →
        (5 / 6 : ℝ) * 3 ^ k < (t n : ℝ) → N.params.neckRadius ((5 / 6 : ℝ) * 3 ^ k) ≤ r n) →
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR)) := by
  obtain ⟨F, N, rad, Df, εf, cap, mf, hrad, hnr1, hev, hdomK3, hdomE, hdomU, hbridge, hband⟩ :=
    exists_blockData_nrBand P g
  refine ⟨F, N, rad, hbridge, hband, ?_⟩
  intro A hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hRle hfresh
  have hle := eventually_native_le_of_ceiling (t := fun n => (t n : ℝ))
    (fun n => N.params.neckRadius_pos _ (t n).2.1) hRle hradii
  have hseedWin := eventually_seedWin_of_fresh (c := fun k => rad (k + 1)) hband hlate
    htime hle hfresh
  exact nonempty_kappaNoncollapsing_of_retention_seedWindow N rad Df εf cap mf hrad hnr1 hev hdomK3
    hdomE hdomU hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s
    hst y R hR hradii hwin hdist hseedWin

theorem exists_kappaNoncollapsing_of_retention_large (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory)) (rad : ℕ → ℝ),
      (∀ k : ℕ, N.params.neckRadius ((3 : ℝ) ^ k) = rad (k + 1)) ∧
      (∀ (k : ℕ) (w : ℝ), (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) →
        N.params.neckRadius w = rad (k + 1)) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      N.params.modelAccuracy ≤ epsilon0ScaleSeed N.epsilon N.C1 N.C2 P →
      ∀ (ind : ℕ → ℕ)
        (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ),
      Tendsto (fun n => (t n : ℝ)) atTop atTop →
      (∀ n, 2 * r n ^ 2 < (t n : ℝ)) →
      (∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
        (r n)) →
      (∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n)) →
      ∀ (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (haT : ∀ n, aSeed n ≤ t n), (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      ∀ (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
        ((F.tower.history (ind n)).toHistory.activeStage (t n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
        (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (hst : ∀ n, s n ≤ t n)
        (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
        (hR : ∀ n, 0 < R n),
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
          (s n : ℝ) - T / R n ≤ w →
        ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
          ((F.tower.history (ind n)).toHistory.activeStage w)
          ((F.tower.history (ind n)).toHistory.activeStage (s n))
          ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
        ∀ haw : aSeed n ≤ w,
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage w) w)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
              ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
              ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
            ENNReal.ofReal (A * r n)) →
      (∀ᶠ n in atTop, 1 ≤ r n) →
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR)) := by
  obtain ⟨F, N, rad, Df, εf, cap, mf, hrad, hnr1, hev, hdomK3, hdomE, hdomU, hbridge, hband⟩ :=
    exists_blockData_nrBand P g
  refine ⟨F, N, rad, hbridge, hband, ?_⟩
  intro A hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hlarge
  exact nonempty_kappaNoncollapsing_of_retention_seedWindow N rad Df εf cap mf hrad hnr1 hev hdomK3
    hdomE hdomU hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s
    hst y R hR hradii hwin hdist
    (eventually_seedWin_of_large hnr1 htime hlarge)

theorem exists_kappaNoncollapsing_of_retention_rbar (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory)) (rad : ℕ → ℝ),
      (∀ k : ℕ, N.params.neckRadius ((3 : ℝ) ^ k) = rad (k + 1)) ∧
      (∀ (k : ℕ) (w : ℝ), (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) →
        N.params.neckRadius w = rad (k + 1)) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      N.params.modelAccuracy ≤ epsilon0ScaleSeed N.epsilon N.C1 N.C2 P →
      ∀ (ind : ℕ → ℕ)
        (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ),
      Tendsto (fun n => (t n : ℝ)) atTop atTop →
      (∀ n, 2 * r n ^ 2 < (t n : ℝ)) →
      (∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
        (r n)) →
      (∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n)) →
      ∀ (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (haT : ∀ n, aSeed n ≤ t n), (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      ∀ (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
        ((F.tower.history (ind n)).toHistory.activeStage (t n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
        (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (hst : ∀ n, s n ≤ t n)
        (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
        (hR : ∀ n, 0 < R n),
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
          (s n : ℝ) - T / R n ≤ w →
        ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
          ((F.tower.history (ind n)).toHistory.activeStage w)
          ((F.tower.history (ind n)).toHistory.activeStage (s n))
          ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
        ∀ haw : aSeed n ≤ w,
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage w) w)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
              ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
              ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
            ENNReal.ofReal (A * r n)) →
      (∃ rbar : ℝ, 0 < rbar ∧ ∀ n, rbar * Real.sqrt (t n) < r n) →
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR)) := by
  obtain ⟨F, N, rad, hbridge, hband, h⟩ := exists_kappaNoncollapsing_of_retention_large P g
  refine ⟨F, N, rad, hbridge, hband, ?_⟩
  intro A hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hrbar
  obtain ⟨rb, hrb, hbr⟩ := hrbar
  exact h hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist (eventually_one_le_of_rbar hrb hbr hlate)

theorem exists_kappaNoncollapsing_and_regionalKappa_of_retention_fresh (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g : P.Metric) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory)) (rad : ℕ → ℝ),
      (∀ k : ℕ, N.params.neckRadius ((3 : ℝ) ^ k) = rad (k + 1)) ∧
      (∀ (k : ℕ) (w : ℝ), (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) →
        N.params.neckRadius w = rad (k + 1)) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      N.params.modelAccuracy ≤ epsilon0ScaleSeed N.epsilon N.C1 N.C2 P →
      ∀ (ind : ℕ → ℕ)
        (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ),
      Tendsto (fun n => (t n : ℝ)) atTop atTop →
      (∀ n, 2 * r n ^ 2 < (t n : ℝ)) →
      (∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
        (r n)) →
      (∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n)) →
      ∀ (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (haT : ∀ n, aSeed n ≤ t n), (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      ∀ (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
        ((F.tower.history (ind n)).toHistory.activeStage (t n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
        (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (hst : ∀ n, s n ≤ t n)
        (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
        (hR : ∀ n, 0 < R n),
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
          (s n : ℝ) - T / R n ≤ w →
        ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
          ((F.tower.history (ind n)).toHistory.activeStage w)
          ((F.tower.history (ind n)).toHistory.activeStage (s n))
          ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
        ∀ haw : aSeed n ≤ w,
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage w) w)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
              ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
              ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
            ENNReal.ofReal (A * r n)) →
      (∀ n, R n ≤ (N.params.neckRadius (t n) ^ 2)⁻¹) →
      (∀ᶠ n in atTop, ∀ k : ℕ, (t n : ℝ) - r n ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k →
        (5 / 6 : ℝ) * 3 ^ k < (t n : ℝ) → N.params.neckRadius ((5 / 6 : ℝ) * 3 ^ k) ≤ r n) →
      ∃ d : NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR,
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
        RegionalKappa (F.tower.history (ind n)) j U a v (r n / 200) d.kappa) := by
  obtain ⟨F, N, rad, Df, εf, cap, mf, hrad, hnr1, hev, hdomK3, hdomE, hdomU, hbridge, hband⟩ :=
    exists_blockData_nrBand P g
  refine ⟨F, N, rad, hbridge, hband, ?_⟩
  intro A hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hRle hfresh
  have hle := eventually_native_le_of_ceiling (t := fun n => (t n : ℝ))
    (fun n => N.params.neckRadius_pos _ (t n).2.1) hRle hradii
  have hseedWin := eventually_seedWin_of_fresh (c := fun k => rad (k + 1)) hband hlate
    htime hle hfresh
  exact exists_kappaNoncollapsing_and_regionalKappa_of_retention_seedWindow N rad Df εf cap mf hrad hnr1
    hev hdomK3 hdomE hdomU hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock
    seedTrace s hst y R hR hradii hwin hdist hseedWin

def FreshActivation (nr : ℝ → ℝ) (t r : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ k : ℕ, t n - r n ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k →
    (5 / 6 : ℝ) * 3 ^ k < t n → nr ((5 / 6 : ℝ) * 3 ^ k) ≤ r n

theorem freshActivation_of_large {nr : ℝ → ℝ} (hnr1 : ∀ s, 0 ≤ s → nr s ≤ 1)
    {t r : ℕ → ℝ} (hlarge : ∀ᶠ n in atTop, 1 ≤ r n) : FreshActivation nr t r := by
  filter_upwards [hlarge] with n hn
  intro k _ _
  exact (hnr1 _ (by positivity)).trans hn

theorem seedWin_of_freshActivation {nr : ℝ → ℝ} {c : ℕ → ℝ}
    (hconst : ∀ k w, (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) → nr w = c k)
    {t r : ℕ → ℝ} (hlate : Tendsto t atTop atTop) (htime : ∀ n, 2 * r n ^ 2 < t n)
    (hle : ∀ᶠ n in atTop, nr (t n) ≤ r n) (hfa : FreshActivation nr t r) :
    ∀ᶠ n in atTop, nr (t n - r n ^ 2 / 2) ≤ r n :=
  eventually_seedWin_of_fresh hconst hlate htime hle hfa

theorem freshActivation_of_seedWin {nr : ℝ → ℝ} {c : ℕ → ℝ}
    (hconst : ∀ k w, (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) → nr w = c k)
    {t r : ℕ → ℝ} (hlate : Tendsto t atTop atTop) (htime : ∀ n, 2 * r n ^ 2 < t n)
    (hseed : ∀ᶠ n in atTop, nr (t n - r n ^ 2 / 2) ≤ r n) : FreshActivation nr t r := by
  filter_upwards [hseed, hlate.eventually_gt_atTop (5 / 2)] with n hn hT
  intro k hk1 hk2
  have ht := htime n
  cases k with
  | zero =>
    exfalso
    rw [pow_zero, mul_one] at hk1
    nlinarith [sq_nonneg (r n)]
  | succ j =>
    have hp : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
    have hlow : (5 / 6 : ℝ) * 3 ^ j < t n - r n ^ 2 / 2 := by
      rw [pow_succ] at hk2
      nlinarith [sq_nonneg (r n)]
    have hjj : (5 / 6 : ℝ) * 3 ^ j < (5 / 6 : ℝ) * 3 ^ (j + 1) := by
      rw [pow_succ]
      nlinarith
    rw [hconst j _ hjj le_rfl, ← hconst j _ hlow hk1]
    exact hn

theorem seedWin_of_freshActivation_native {H : ℕ → EventData.ObservedHistory.{u}}
    (N : CanonicalCurvatureHypotheses H) {rad : ℕ → ℝ}
    (hband : ∀ (k : ℕ) (w : ℝ), (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) →
      N.params.neckRadius w = rad (k + 1))
    (t : ∀ n, Icc (0 : ℝ) (H n).horizon) {r R : ℕ → ℝ}
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop) (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hRle : ∀ n, R n ≤ (N.params.neckRadius (t n) ^ 2)⁻¹)
    (hradii : Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop)
    (hfa : FreshActivation N.params.neckRadius (fun n => (t n : ℝ)) r) :
    ∀ᶠ n in atTop, N.params.neckRadius ((t n : ℝ) - r n ^ 2 / 2) ≤ r n :=
  seedWin_of_freshActivation (c := fun k => rad (k + 1)) hband hlate htime
    (eventually_native_le_of_ceiling (t := fun n => (t n : ℝ))
      (fun n => N.params.neckRadius_pos _ (t n).2.1) hRle hradii) hfa

theorem canonicalLateCore_of_regimes {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {nr : ℝ → ℝ} {c : ℕ → ℝ}
    (hconst : ∀ k w, (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) → nr w = c k)
    (hcan : ∀ n (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
      (nr t ^ 2)⁻¹ < metricScalarAt ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
        ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) ε C1 C2 x,
        W.capTubeHasNeckChart ε)
    (hR1 : ∀ A : ℝ, 0 < A → ∃ K1 T : ℝ, 0 < K1 ∧ 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → nr ((t : ℝ) - r ^ 2 / 2) ≤ r →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
          K1 * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
            (H.stageMetric (H.activeStage t) t) ε C1 C2 y, W.capTubeHasNeckChart ε)
    (hR3 : ∀ A : ℝ, 0 < A → ∃ K1 T : ℝ, 0 < K1 ∧ 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → nr t < r →
        (∃ k : ℕ, (t : ℝ) - r ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k ∧ (5 / 6 : ℝ) * 3 ^ k < (t : ℝ) ∧
          r < nr ((5 / 6 : ℝ) * 3 ^ k)) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
          K1 * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
            (H.stageMetric (H.activeStage t) t) ε C1 C2 y, W.capTubeHasNeckChart ε) :
    CanonicalLateCore F ε C1 C2 := by
  intro A hA
  obtain ⟨K₁, T₁, -, hT₁, h1⟩ := hR1 A hA
  obtain ⟨K₃, T₃, -, hT₃, h3⟩ := hR3 A hA
  refine ⟨max (max K₁ K₃) 2, max (max T₁ T₃) 3, by positivity, by positivity,
    fun n t p r hT ht hs hv y hy hK => ?_⟩
  have hr : 0 < r := hs.1
  have hrinv : 0 < (r ^ 2)⁻¹ := by positivity
  have hT1 : T₁ ≤ (t : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT3 : T₃ ≤ (t : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT5 : (5 / 2 : ℝ) < (t : ℝ) := by linarith [(le_max_right (max T₁ T₃) 3).trans hT]
  have hK1 : K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt _ y := (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_left _ _)) hrinv.le).trans hK
  have hK3 : K₃ * (r ^ 2)⁻¹ ≤ metricScalarAt _ y := (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_left _ _)) hrinv.le).trans hK
  have hK2 : 2 * (r ^ 2)⁻¹ ≤ metricScalarAt _ y :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hrinv.le).trans hK
  by_cases hw : nr ((t : ℝ) - r ^ 2 / 2) ≤ r
  · exact h1 n t p r hT1 ht hw hs hv y hy hK1
  by_cases hle : r ≤ nr t
  · refine hcan n t y ?_
    have hsq : r ^ 2 ≤ nr t ^ 2 := pow_le_pow_left₀ hr.le hle 2
    have hinv : (nr t ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    linarith
  · have hlt : nr t < r := lt_of_not_ge hle
    have hgt : r < nr ((t : ℝ) - r ^ 2 / 2) := lt_of_not_ge hw
    rcases window_value hconst ht hT5 with heq | ⟨k, hk1, hk2, hk3⟩
    · rw [heq] at hgt
      exact absurd hlt (not_lt.mpr hgt.le)
    · exact h3 n t p r hT3 ht hlt ⟨k, hk1, hk2, hk3 ▸ hgt⟩ hs hv y hy hK3

theorem exists_kappaNoncollapsing_of_retention_freshActivation (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g : P.Metric) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory)) (rad : ℕ → ℝ),
      (∀ k : ℕ, N.params.neckRadius ((3 : ℝ) ^ k) = rad (k + 1)) ∧
      (∀ (k : ℕ) (w : ℝ), (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) →
        N.params.neckRadius w = rad (k + 1)) ∧
      (∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
      ModelConstraintsSupply N.params εProf.{u} →
      N.params.modelAccuracy ≤ epsilon0ScaleSeed N.epsilon N.C1 N.C2 P →
      ∀ (ind : ℕ → ℕ)
        (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ),
      Tendsto (fun n => (t n : ℝ)) atTop atTop →
      (∀ n, 2 * r n ^ 2 < (t n : ℝ)) →
      (∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
        (r n)) →
      (∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
        DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n)) →
      ∀ (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (haT : ∀ n, aSeed n ≤ t n), (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      ∀ (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
        ((F.tower.history (ind n)).toHistory.activeStage (t n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
        (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
        (hst : ∀ n, s n ≤ t n)
        (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
        (hR : ∀ n, 0 < R n),
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
          (s n : ℝ) - T / R n ≤ w →
        ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
          ((F.tower.history (ind n)).toHistory.activeStage w)
          ((F.tower.history (ind n)).toHistory.activeStage (s n))
          ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
        ∀ haw : aSeed n ≤ w,
          riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
              ((F.tower.history (ind n)).toHistory.activeStage w) w)
            ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
              ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
              ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
            (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
              ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
            ENNReal.ofReal (A * r n)) →
      (∀ n, R n ≤ (N.params.neckRadius (t n) ^ 2)⁻¹) →
      FreshActivation N.params.neckRadius (fun n => (t n : ℝ)) r →
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR)) :=
  exists_kappaNoncollapsing_of_retention_fresh P g

end DifferentialGeometry.RicciFlow.LongTime
