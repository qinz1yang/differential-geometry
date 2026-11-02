import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaBlockDataBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaNrDoubling
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.KappaNoncollapsingTowerSeedScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem nrDoubling_of_lookahead {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (q : CutoffParameters)
    (hobs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (T.toChain.observation n).parameters.neckRadius t)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < q.neckRadius t)
    (hlook : ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.block j).radius ≤ C' * (T.lookahead j).rNext) :
    ∃ C' T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → q.neckRadius (3 * t / 4) ≤ C' * q.neckRadius t :=
  nrDoubling_of_blockRatio_three hanti hpos (nrBlockRatio_of_lookahead T q hobs hlook)

theorem exists_kappaNoncollapsing_of_retention_blockRadius (P : OrientedThreeStage.{u})
    (g : P.Metric) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory)) (rad : ℕ → ℝ),
      (∀ k : ℕ, N.params.neckRadius ((3 : ℝ) ^ k) = rad (k + 1)) ∧
      ((∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j → rad j ≤ C' * rad (j + 1)) →
      ∀ {A : ℝ}, 0 < A → CollarWindowSupply.{u} N.params →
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
        ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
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
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR)) := by
  obtain ⟨F, N, rad, Df, εf, cap, mf, hrad, hnr1, hev, hdomK3, hdomE, hdomU, hbridge⟩ :=
    exists_blockData_nrBridge P g
  refine ⟨F, N, rad, hbridge, fun hrat => ?_⟩
  intro A hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R
    hR hradii hwin hdist hRle
  have hratio : ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      N.params.neckRadius ((3 : ℝ) ^ k) ≤ C' * N.params.neckRadius ((3 : ℝ) ^ (k + 1)) := by
    obtain ⟨C', k₀, h⟩ := hrat
    refine ⟨C', k₀, fun k hk => ?_⟩
    rw [hbridge k, hbridge (k + 1)]
    exact h (k + 1) (by omega)
  exact nonempty_kappaNoncollapsing_of_retention_seedScale N rad Df εf cap mf hrad hnr1 hev hdomK3
    hdomE hdomU hA hP3 hprof hacc₀ ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s
    hst y R hR hradii hwin hdist
    (nrDoubling_of_blockRatio_three N.radius_antitone
      (fun τ hτ => N.params.neckRadius_pos τ hτ) hratio) hRle

end DifferentialGeometry.RicciFlow.LongTime
