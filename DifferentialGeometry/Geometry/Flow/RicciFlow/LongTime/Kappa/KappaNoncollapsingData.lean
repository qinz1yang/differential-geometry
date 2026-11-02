import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaDataSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaEndToEnd
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaUREBlock
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem blockKappa_eq_ure : blockKappa = ureBlockKappa :=
  rfl

theorem kappa_noncollapsing_data_of_canonical_supplies (ε C1 C2 : ℝ) {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {Cw Db : ℝ → ℝ} {Ctime : ℝ≥0}
    (records : CutoffRecords F q)
    (hP3 : CollarWindowSupply.{u} q) (hprof : ModelConstraintsSupply q εProf.{u})
    (hacc₀ : q.modelAccuracy ≤ modelAccuracyThreshold ε C1 C2 P)
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hcw : CanonicalWindowsSupply records)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hrecent : RecentCutoffSupply records)
    (hP2 : TimeDerivativeSupply F q.neckRadius Ctime)
    (hW : WeightedMinBound F q.delta (diagonalAccuracy q.delta) q.neckRadius Cw)
    (hB : SeedRegularBlock F q.delta (diagonalAccuracy q.delta) q.neckRadius
      (weightedMinLengthConst Cw) Db blockKappa)
    (hscale : KappaWindowScale P g q (diagonalAccuracy q.delta) q.neckRadius
      (weightedMinLevel Cw) (fun t => (q.neckRadius t ^ 2)⁻¹)
      (fun t => q.neckRadius (t / 2)) Ctime)
    {A : ℝ} (hA : 0 < A)
    (ind : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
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
    (hR : ∀ n, 0 < R n)
    (hradii : Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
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
          ENNReal.ofReal (A * r n)) :
    Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR) := by
  have hacc := largerBallAccuracySupply_diagonal q hδanti
  have hwide := localKappaWideSupply_of_native
    (nativeDataOfSupplies F q records ε C1 C2 Ctime hρanti hδanti hδlim hconst hcw hcan hP2
      hrecent) hW hB blockKappa_pos (fun _ _ => le_rfl) hscale
  obtain ⟨κ', hκ', hsmallScale⟩ := (hsmallScale_of_wideSupply.{u} ε C1 C2 P).choose_spec.2
    hA hP3 hprof hacc₀ records hcw hδanti hρanti hcan hwide
  exact nonempty_kappaNoncollapsing_of_native
    (nativeDataOfSupplies F q records ε C1 C2 Ctime hρanti hδanti hδlim hconst hcw hcan hP2
      hrecent) hW hB blockKappa_pos (fun _ _ => le_rfl) hscale hacc hA hκ' hsmallScale
    ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist

def chainC1 (Γ : ClosedBirthConstants) : ℝ :=
  max Γ.C1s Γ.Cbirth

def chainC2 (Γ : ClosedBirthConstants) : ℝ :=
  max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))

theorem tupleData_of_chain {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase Γ P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (hacc₀ : pBase.modelAccuracy ≤
      modelAccuracyThreshold Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
      (records : CutoffRecords F q), F.tower = S.tower ∧
      CollarWindowSupply.{u} q ∧ ModelConstraintsSupply q εProf.{u} ∧
      q.modelAccuracy ≤ modelAccuracyThreshold Γ.epsilon (chainC1 Γ) (chainC2 Γ) P ∧
      CanonicalConstantsSupply Γ.epsilon (chainC1 Γ) (chainC2 Γ) ∧
      CanonicalWindowsSupply records ∧ AntitoneOn q.delta (Ici 0) ∧
      AntitoneOn q.neckRadius (Ici 0) ∧ Tendsto q.delta atTop (𝓝 0) ∧
      HistoryCanonicalSupply F q.neckRadius Γ.epsilon (chainC1 Γ)
        (chainC2 Γ) ∧
      RecentCutoffSupply records ∧ TimeDerivativeSupply F q.neckRadius Γ.Ctime := by
  obtain ⟨F, q, κ, records, hTower, hstatic, hκ, hκanti, hδanti, hρanti, hpref, -, hcan, hwin,
    hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  obtain ⟨hfixed, hrad, hord, hacc, -⟩ := hstatic
  exact ⟨F, q, records, hTower, collarWindowSupply_of_static hfixed hrad hP3,
    modelConstraintsSupply_of_static hacc hord hrad hprof, hacc.le.trans hacc₀,
    canonicalConstantsSupply_of_closedBirthConstants Γ, hwin, hδanti, hρanti, hδlim, hcan,
    hrecent,
    timeDerivativeSupply_of_astra S εcut Dcut mcut W hshift hoffset F hTower q hρanti
      (diagonal_neckRadius_of_prefix S q (fun n t ht => (hpref n t ht).2.1))⟩

theorem kappa_noncollapsing_data_of_chain {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pBase Γ P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
      (S.accuracy m) (1 / ((m : ℝ) + 2)) (εcut m) (Dcut m) (mcut m))
    (hshift : ∀ m, (S.state (m + 1)).shift =
      (S.state m).history.time (Fin.last (S.state m).history.eventCount))
    (hoffset : ∀ m, (S.state (m + 1)).offset = (S.state m).history.eventCount)
    (hacc₀ : pBase.modelAccuracy ≤
      modelAccuracyThreshold Γ.epsilon (chainC1 Γ) (chainC2 Γ) P) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = S.tower ∧
      ∀ {Cw Db : ℝ → ℝ},
      WeightedMinBound F q.delta (diagonalAccuracy q.delta) q.neckRadius Cw →
      SeedRegularBlock F q.delta (diagonalAccuracy q.delta) q.neckRadius
        (weightedMinLengthConst Cw) Db blockKappa →
      KappaWindowScale P g q (diagonalAccuracy q.delta) q.neckRadius
        (weightedMinLevel Cw) (fun t => (q.neckRadius t ^ 2)⁻¹)
        (fun t => q.neckRadius (t / 2)) Γ.Ctime →
      ∀ {A : ℝ}, 0 < A → ∀ (ind : ℕ → ℕ)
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
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR) := by
  obtain ⟨F, q, records, hTower, hP3q, hprofq, hq, hconst, hcw, hδanti, hρanti, hδlim, hcan,
    hrecent, hP2⟩ := tupleData_of_chain S hP3 hprof εcut Dcut mcut W hshift hoffset hacc₀
  refine ⟨F, q, hTower, ?_⟩
  intro Cw Db hW hB hscale A hA ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace s hst
    y R hR hradii hwin hdist
  exact kappa_noncollapsing_data_of_canonical_supplies Γ.epsilon (chainC1 Γ) (chainC2 Γ) records hP3q
    hprofq hq hconst hcw hδanti hρanti hδlim hcan hrecent hP2 hW hB hscale hA ind t p r hlate htime
    hsmall hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist

end DifferentialGeometry.RicciFlow.LongTime
