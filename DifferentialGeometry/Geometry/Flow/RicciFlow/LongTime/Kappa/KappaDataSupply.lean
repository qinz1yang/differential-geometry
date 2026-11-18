module

public import DifferentialGeometry.Analysis.Order.Monotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistorySliceScalarBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.ProfileAlign
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.LowActionRegularMinimizerBlock

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem history_curvatureLower_of_records {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
        InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a + t) x ∧
          -3 / (2 * ((t : ℝ) + a / 2)) ≤
            metricScalarAt (H.stageMetric (H.activeStage t) t) x := by
  obtain ⟨a, ha, hfixed, hscalar⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨a, ha, ?_⟩
  intro n H t x
  have hzero := (F.tower.initial n).fixedHamiltonIveyRegion_and_scalar_lower_bound hfixed hscalar
  have hpinching := H.fixedHamiltonIveyRegion_and_scalar_lower (records n) ha hzero.1 hzero.2
  have hscalarZero : ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (a / 2)) ≤ metricScalarAt (H.initialMetric 0) y := by
    intro y
    simpa only [show 2 * (a / 2) = a by ring] using hzero.2 y
  exact ⟨(hpinching.1 (H.activeStage t) t (H.activeStage_mem t) x).1,
    LongTime.stageMetric_scalar_lower_bound H (records n) (half_pos ha) hscalarZero
      (H.activeStage t) t (H.activeStage_mem t) x⟩

def curvatureShift {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) : ℝ :=
  (history_curvatureLower_of_records F records).choose

def nativeDataOfSupplies {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hδanti : AntitoneOn q.delta (Ici 0)) (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hwin : CanonicalWindowsSupply records)
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hP2 : TimeDerivativeSupply F q.neckRadius Ctime)
    (hrecent : RecentCutoffSupply records) :
    CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory) where
  params := q
  records := records
  canonical_windows := hwin
  radius_antitone := hρanti
  delta_antitone := hδanti
  delta_tendsto := hδlim
  epsilon := ε
  epsilon_pos := hconst.1
  epsilon_small := hconst.2.1
  C1 := C1
  C2 := C2
  C1_ge_one := hconst.2.2.1
  C2_ge_one := hconst.2.2.2
  canonical := hcan
  Ctime := Ctime
  time_derivative_event := hP2.1
  time_derivative_horizonSlab := hP2.2
  scalarShift := curvatureShift F records / 2
  scalarShift_pos := half_pos (history_curvatureLower_of_records F records).choose_spec.1
  scalar_lower := fun n t x =>
    ((history_curvatureLower_of_records F records).choose_spec.2 n t x).2
  pinchingShift := curvatureShift F records
  pinchingShift_pos := (history_curvatureLower_of_records F records).choose_spec.1
  pinching := fun n t x =>
    ((history_curvatureLower_of_records F records).choose_spec.2 n t x).1
  recent_cutoff_smallness := hrecent

theorem nativeDataOfSupplies_params {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (ε C1 C2 : ℝ) (Ctime : ℝ≥0) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hδanti : AntitoneOn q.delta (Ici 0)) (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hwin : CanonicalWindowsSupply records)
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hP2 : TimeDerivativeSupply F q.neckRadius Ctime)
    (hrecent : RecentCutoffSupply records) :
    (nativeDataOfSupplies F q records ε C1 C2 Ctime hρanti hδanti hδlim hconst hwin hcan hP2
      hrecent).params = q :=
  rfl


theorem blockKappa_pos : ∀ A : ℝ, 0 < A → 0 < ureBlockKappa A := by
  intro A _
  have h : 0 < max A 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  unfold ureBlockKappa
  positivity

theorem hsmallScale_of_wideSupply (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {A : ℝ}, 0 < A →
      CollarWindowSupply.{u} q → ModelConstraintsSupply q εProf.{u} →
      q.modelAccuracy ≤ ε₀ →
      ∀ records : CutoffRecords F q, CanonicalWindowsSupply records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      ∃ κ' : ℝ, 0 < κ' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) →
          2 * r ^ 2 < (t : ℝ) →
          hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 < ρ' → ρ' < q.neckRadius v / 100 → ρ' < r / 100 →
            H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ' := by
  obtain ⟨N, hN, hdeg⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_uniform_stageDegreeBound.{u} P
  obtain ⟨ε₀, hε₀, hE⟩ := hsmall_of_wide_window_late.{u}
    (4 * StandardCap.transitionEnd + 6) le_rfl ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro g F q A hA hP3 hprof hq records hwin hδanti hρanti hcanon hwide
  have hD : 4 * StandardCap.transitionEnd + 6 ≤ q.modelRadius :=
    four_transitionEnd_le_modelRadius hP3
  have hS7 := largerBallAccuracySupply_diagonal q hδanti
  obtain ⟨c, c', hc, hc', hHI, hlow⟩ := history_hamiltonIvey_and_scalar_lower_bound_of_records records
  have hcomp := invSq_le_scalar_of_hamiltonIvey (nr := q.neckRadius) (M := q.neckRadius 0)
    (q.neckRadius_pos 0 le_rfl) (fun s hs => hρanti (Set.mem_Ici.mpr le_rfl) hs hs) hc hc' hHI hlow
  obtain ⟨T₀, hcan⟩ := hcan_late_of_canonicalSupply hρanti hcanon hcomp
  obtain ⟨κ, hκ, hL⟩ := wideLate_of_wideSupply hS7
    (localKappaWideSupply_clamp hwide) hA
  obtain ⟨κ', hκ', T, hT, hK⟩ := hE (nr := fun s => q.neckRadius (max s 0))
    (M := q.neckRadius 0) hA hκ (DifferentialGeometry.Analysis.Order.antitoneOn_max_zero_le hρanti)
    (wideWindow_of_wideLate (F := F) (nr := fun s => q.neckRadius (max s 0)) (κ := κ) hA
      hL)
    (hcapS_restrict_of_records records hwin hq hprof.2.1 hD)
    ⟨T₀, by
      intro n H v v' hT0 hv'v w s hs hsnr hvs hcont
      have hmax : max (v : ℝ) 0 = v := max_eq_left v.2.1
      exact hcan n v v' hT0 hv'v w s hs (by simpa only [hmax] using hsnr) hvs hcont⟩
    (hdeg F)
  refine ⟨κ', hκ', T, hT, ?_⟩
  intro n H t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hρ' hρnr hρr
    hball
  have hmax : max (v : ℝ) 0 = v := max_eq_left v.2.1
  exact hK n t p r hTt hr hsm hvol aSeed haT hclock seedTrace v hav hvt hv x hx ρ' hρ'
    (by simpa only [hmax] using hρnr) hρr hball

def modelAccuracyThreshold (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) : ℝ :=
  (hsmallScale_of_wideSupply.{u} ε C1 C2 P).choose

theorem modelAccuracyThreshold_pos (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    0 < modelAccuracyThreshold ε C1 C2 P :=
  (hsmallScale_of_wideSupply.{u} ε C1 C2 P).choose_spec.1

end DifferentialGeometry.RicciFlow.LongTime
