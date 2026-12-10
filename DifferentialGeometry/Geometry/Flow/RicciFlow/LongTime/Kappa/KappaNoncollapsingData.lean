module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaEndToEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.LowActionRegularMinimizerBlock
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.InitialScalarBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Analysis.Order.Monotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.ProfileAlign
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace FILL910
universe u
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology

theorem stageMetricAssertion_of_heq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {h : Q.Metric} (hP : P = Q) (hg : HEq g h)
    (A : (S : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) → S.Metric → Prop) (ha : A P g) : A Q h := by
  cases hP
  cases hg
  exact ha

theorem postStage_prefix {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (O : ObservationTower P g) (t : ℝ) (ht : 0 ≤ t) :
    DifferentialGeometry.RicciFlow.LongTime.postStage O t = (O.history (Nat.ceil t)).stage
      ((O.history (Nat.ceil t)).activeStage
        ⟨t, ht, by rw [O.horizon_eq]; exact Nat.le_ceil t⟩) := by
  have he : O.observe (max t 0) (le_max_right t 0) = O.observe t ht := by
    have hsub : (⟨max t 0, le_max_right t 0⟩ : {s : ℝ // 0 ≤ s}) = ⟨t, ht⟩ :=
      Subtype.ext (max_eq_left ht)
    exact congrArg (fun a : {s : ℝ // 0 ≤ s} => O.observe a.val a.property) hsub
  change (O.observe (max t 0) (le_max_right t 0)).stage
    (Fin.last (O.observe (max t 0) (le_max_right t 0)).eventCount) = _
  refine (congrArg (fun H : EventData.ObservedHistory.{u} => H.stage (Fin.last H.eventCount)) he).trans ?_
  change (O.history (Nat.ceil t)).stage
    (Fin.castLE _ (Fin.last (O.observe t ht).eventCount)) = _
  congr 1

theorem postMetric_prefix {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (O : ObservationTower P g) (t : ℝ) (ht : 0 ≤ t) :
    HEq (DifferentialGeometry.RicciFlow.LongTime.postMetric O t) ((O.history (Nat.ceil t)).stageMetric
      ((O.history (Nat.ceil t)).activeStage
        ⟨t, ht, by rw [O.horizon_eq]; exact Nat.le_ceil t⟩) t) := by
  let H := O.history (Nat.ceil t)
  let a : Icc (0 : ℝ) H.horizon := ⟨t, ht, by rw [O.horizon_eq]; exact Nat.le_ceil t⟩
  have hmem : t ∈ (H.restrict a).stageDomain (Fin.last (H.restrict a).eventCount) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, Set.mem_Icc]
    change H.time (H.activeStage a) ≤ t ∧ t ≤ t
    exact ⟨H.activeStage_time_le a, le_rfl⟩
  have hm := H.restrict_stageMetric a (Fin.last (H.restrict a).eventCount) t hmem
  have hj : Fin.castLE
      (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage a).isLt) 1)
      (Fin.last (H.restrict a).eventCount) = H.activeStage a := by
    apply Fin.ext
    rfl
  rw [hj] at hm
  have he : O.observe (max t 0) (le_max_right t 0) = O.observe t ht := by
    have hsub : (⟨max t 0, le_max_right t 0⟩ : {s : ℝ // 0 ≤ s}) = ⟨t, ht⟩ :=
      Subtype.ext (max_eq_left ht)
    exact congrArg (fun a : {s : ℝ // 0 ≤ s} => O.observe a.val a.property) hsub
  have hmetric : ∀ (J J' : EventData.ObservedHistory.{u}), J = J' → ∀ s τ : ℝ, s = τ →
      HEq (J.stageMetric (Fin.last J.eventCount) s)
        (J'.stageMetric (Fin.last J'.eventCount) τ) := by
    intro J J' hJ s τ hs
    cases hJ
    cases hs
    rfl
  exact (hmetric _ _ he (max t 0) t (max_eq_left ht)).trans hm

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.stageMetric_scalar_lower_bound (H : EventData.ObservedHistory.{u}) {p : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i p) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ y : (H.stage 0).Carrier, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) y) :
    ∀ j : Fin (H.eventCount + 1), ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -3 / (2 * (t + c)) ≤ metricScalarAt (H.stageMetric j t) x := by
  have hi := stageInitial_scalarLowerBound_of_history cutoff hc
    (by simpa only [H.time_zero, zero_add] using h0)
  intro j
  cases j using Fin.lastCases with
  | last =>
    intro t ht x
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, Set.mem_Icc] at ht
    simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last]
    split_ifs with h
    · apply closedSlab_scalarLowerBarrier_le h (H.time_nonneg _) hc (H.finalSlab h)
      · intro y
        rw [H.final_initial h]
        exact hi _ y
      · exact ht
    · have he : t = H.time (Fin.last H.eventCount) := by
        linarith [H.time_le_horizon]
      subst t
      exact hi _ x
  | cast i =>
    intro t ht x
    simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    apply incomingSlab_scalarLowerBarrier_le (H.time_nonneg _) hc (H.event i).incoming
    · intro y
      rw [H.event_initial i]
      exact hi _ y
    · simpa only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht

theorem _root_.DifferentialGeometry.RicciFlow.LongTime.postMetric_scalar_lower_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (p : ℕ → CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (p n))
    {c : ℝ} (hc : 0 < c) (h0 : ∀ x : P.Carrier, -3 / (2 * c) ≤ metricScalarAt g x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : (DifferentialGeometry.RicciFlow.LongTime.postStage F.observation t).Carrier,
      -3 / (2 * (t + c)) ≤ metricScalarAt (DifferentialGeometry.RicciFlow.LongTime.postMetric F.observation t) x := by
  intro t ht
  let O := F.observation
  let H := O.history (Nat.ceil t)
  let a : Icc (0 : ℝ) H.horizon := ⟨t, ht, by rw [O.horizon_eq]; exact Nat.le_ceil t⟩
  have hinit : ∀ y : (H.stage 0).Carrier,
      -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) y := by
    have hi := (O.initial (Nat.ceil t)).stageZero_scalarLowerBound h0
    simpa only [EventData.ObservedHistory.time_zero, zero_add] using hi
  have hb := LongTime.stageMetric_scalar_lower_bound H (records (Nat.ceil t)) hc hinit
    (H.activeStage a) t (H.activeStage_mem a)
  exact stageMetricAssertion_of_heq (postStage_prefix O t ht).symm
    (postMetric_prefix O t ht).symm
    (fun S m => ∀ x : S.Carrier, -3 / (2 * (t + c)) ≤ metricScalarAt m x) hb

end FILL910
end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem history_curvatureLower_of_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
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

def curvatureShift {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) : ℝ :=
  (history_curvatureLower_of_records F records).choose

def nativeDataOfSupplies {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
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

theorem nativeDataOfSupplies_params {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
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

theorem hsmallScale_of_wideSupply (ε C1 C2 : ℝ) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) :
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
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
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
              DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ' := by
  obtain ⟨N, hN, hdeg⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_uniform_stageDegreeBound.{u} P
  obtain ⟨ε₀, hε₀, hE⟩ := hsmall_of_wide_window_late.{u}
    (4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6) le_rfl ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro g F q A hA hP3 hprof hq records hwin hδanti hρanti hcanon hwide
  have hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ q.modelRadius :=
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

def modelAccuracyThreshold (ε C1 C2 : ℝ) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : ℝ :=
  (hsmallScale_of_wideSupply.{u} ε C1 C2 P).choose

theorem modelAccuracyThreshold_pos (ε C1 C2 : ℝ) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) :
    0 < modelAccuracyThreshold ε C1 C2 P :=
  (hsmallScale_of_wideSupply.{u} ε C1 C2 P).choose_spec.1

end DifferentialGeometry.RicciFlow.LongTime
end
end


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

theorem kappa_noncollapsing_data_of_canonical_supplies (ε C1 C2 : ℝ) {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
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
      (weightedMinLengthConst Cw) Db LongTime.ureBlockKappa)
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
      DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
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
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pBase Γ P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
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
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pBase Γ P g)
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (εcut Dcut : ℕ → ℝ) (mcut : ℕ → ℕ)
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (S.state m) (S.state (m + 1))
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
        (weightedMinLengthConst Cw) Db LongTime.ureBlockKappa →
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
