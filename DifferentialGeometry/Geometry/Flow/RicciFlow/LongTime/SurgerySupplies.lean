module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Analysis.Calculus.ProductDecay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

abbrev CutoffRecords {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) :=
  ∀ n (i : Fin (F.tower.history n).eventCount),
    GeometricCutoffRecord (F.tower.history n).toHistory i q

def AccuracyDecaySupply (δ : ℝ → ℝ) : Prop :=
  AntitoneOn δ (Ici 0) ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε

theorem accuracyDecaySupply_of_tendsto {δ : ℝ → ℝ} (hanti : AntitoneOn δ (Ici 0))
    (hlim : Tendsto δ atTop (𝓝 0)) : AccuracyDecaySupply δ := by
  refine ⟨hanti, fun ε hε => ?_⟩
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨B, fun t ht => ?_⟩
  have hd := hB t ht.le
  rw [Real.dist_eq, sub_zero] at hd
  exact (le_abs_self _).trans_lt hd

def RadiusAntitoneSupply (q : CutoffParameters) : Prop :=
  AntitoneOn q.neckRadius (Ici 0)

def CanonicalWindowsSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) : Prop :=
  ∀ n i b, ((records n i).static b).hasCanonicalWindow

def CanonicalConstantsSupply (ε C1 C2 : ℝ) : Prop :=
  0 < ε ∧ ε < 1 / 100 ∧ 1 ≤ C1 ∧ 1 ≤ C2

def CanonicalSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ x : (postStage F.observation t).Carrier,
    (ρ t ^ 2)⁻¹ < metricScalarAt (postMetric F.observation t) x →
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (postMetric F.observation t) ε C1 C2 x,
      W.capTubeHasNeckChart ε

def HistoryCanonicalSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
    (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
    (ρ t ^ 2)⁻¹ < metricScalarAt
      ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) x →
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
      ((F.tower.history n).toHistory.stageMetric
        ((F.tower.history n).toHistory.activeStage t) t) ε C1 C2 x,
      W.capTubeHasNeckChart ε

theorem canonicalSupply_of_history {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ)
    (h : HistoryCanonicalSupply F ρ ε C1 C2) : CanonicalSupply F ρ ε C1 C2 := by
  intro t ht x hx
  let n := Nat.ceil (max t 0)
  let H := (F.tower.history n).toHistory
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨max t 0, le_max_right t 0, by
      change max t 0 ≤ (F.tower.history n).horizon
      rw [F.tower.horizon_eq]
      exact Nat.le_ceil (max t 0)⟩
  have hdomain : max t 0 ∈ (H.restrict b).stageDomain
      (Fin.last (H.restrict b).eventCount) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, Set.mem_Icc]
    exact ⟨H.activeStage_time_le b, le_rfl⟩
  have hmetric : postMetric F.observation t =
      H.stageMetric (H.activeStage b) (max t 0) :=
    eq_of_heq (H.restrict_stageMetric b (Fin.last (H.restrict b).eventCount)
      (max t 0) hdomain)
  rw [hmetric] at hx ⊢
  have hρ : ρ (max t 0) = ρ t := by rw [max_eq_left ht]
  apply h n b x
  change (ρ (max t 0) ^ 2)⁻¹ < _
  rw [hρ]
  exact hx

def NoncollapseSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (κ : ℝ → ℝ) (ε : ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 < κ t) ∧ AntitoneOn κ (Ici 0) ∧
    ∀ n, (F.tower.history n).NoncollapsedBefore (κ n) ε n

def LargerBallAccuracySupply (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) : Prop :=
  (∀ A t, 0 < A → 0 ≤ t → 0 < α A t) ∧
    (∀ A, 0 < A → AntitoneOn (α A) (Ici 0)) ∧
    (∀ t, 0 ≤ t → AntitoneOn (fun A => α A t) (Ioi 0)) ∧
    ∀ t, 0 < t → δ t < α (2 * t) (2 * t)

def diagonalAccuracy (δ : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun A _ => 2 * δ (max 0 (A / 4))

theorem largerBallAccuracySupply_diagonal (q : CutoffParameters)
    (hanti : AntitoneOn q.delta (Ici 0)) :
    LargerBallAccuracySupply q.delta (diagonalAccuracy q.delta) := by
  refine ⟨fun A t _ _ => ?_, fun A _ => ?_, fun t _ => ?_, fun t ht => ?_⟩
  · have := q.delta_pos (max 0 (A / 4)) (le_max_left _ _)
    change 0 < 2 * q.delta (max 0 (A / 4))
    linarith
  · intro s _ s' _ _
    exact le_rfl
  · intro A _ A' _ hAA'
    change 2 * q.delta (max 0 (A' / 4)) ≤ 2 * q.delta (max 0 (A / 4))
    have hm : max 0 (A / 4) ≤ max 0 (A' / 4) :=
      max_le_max le_rfl (by linarith)
    have := hanti (mem_Ici.2 (le_max_left 0 (A / 4))) (mem_Ici.2 (le_max_left 0 (A' / 4))) hm
    linarith
  · change q.delta t < 2 * q.delta (max 0 (2 * t / 4))
    have hmax : max 0 (2 * t / 4) = t / 2 := by
      rw [max_eq_right (by linarith)]
      ring
    rw [hmax]
    have hpos := q.delta_pos (t / 2) (by linarith)
    have hle := hanti (show t / 2 ∈ Ici (0 : ℝ) from by simp only [mem_Ici]; linarith)
      (show t ∈ Ici (0 : ℝ) from ht.le) (by linarith)
    linarith

def LargerBallScalarAt {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ rbar K : ℝ, 0 < rbar ∧ 0 < K ∧
    ∀ n, let H := (F.tower.history n).toHistory;
    ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
      2 * r ^ 2 < (t : ℝ) →
      (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
      hasSmallParabolicCurvature H t p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
      r ≤ rbar * Real.sqrt t →
      ∀ q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        metricScalarAt (H.stageMetric (H.activeStage t) t) q ≤ K * (r ^ 2)⁻¹

def LargerBallScalarLargeSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) : Prop :=
  ∀ A, 1 < A → LargerBallScalarAt F δ α A

theorem hasSmallParabolicCurvature_scalar_abs_le
    {H : EventData.ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {r : ℝ}
    (h : hasSmallParabolicCurvature H t p r)
    {q : (H.stageAt t).Carrier}
    (hq : q ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r) :
    |metricScalarAt (H.stageMetric (H.activeStage t) t) q| ≤ 3 * (r ^ 2)⁻¹ := by
  obtain ⟨hr, a, hat, _, htrace⟩ := h
  obtain ⟨B, hB⟩ := htrace q hq
  have hbound := hB.1 t hat le_rfl
  rw [B.endpoint_eq] at hbound
  have hscalar := sq_mul_scalar_abs_le_of_rm_bound
    (H.stageMetric (H.activeStage t) t) q hbound
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hscalar
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  rw [hdim] at hscalar
  norm_num at hscalar
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  nlinarith

theorem largerBallScalarAt_of_le_one {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) {A : ℝ}
    (hA1 : A ≤ 1) : LargerBallScalarAt F δ α A := by
  refine ⟨1, 3, one_pos, by norm_num, ?_⟩
  intro n H t p r _ _ hsmall _ _ q hq
  have hr : 0 < r := hsmall.1
  have hAr : A * r ≤ r := by nlinarith
  have hq' := DifferentialGeometry.riemannianBallOf_mono _ p hAr hq
  exact (le_abs_self _).trans (hasSmallParabolicCurvature_scalar_abs_le hsmall hq')

theorem largerBallScalar_of_large {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hLB : LargerBallScalarLargeSupply F δ α) :
    ∀ A, LargerBallScalarAt F δ α A := by
  intro A
  rcases le_or_gt A 1 with hA1 | hA1
  · exact largerBallScalarAt_of_le_one F δ α hA1
  · exact hLB A hA1

def RecentCutoffSupply {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ t, T ≤ t → ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).time i.succ ∈ Icc (t / 2) t →
      ∀ h, (records n i).nominalRadius h ≤ ε * q.neckRadius t

def RecentScaleSupply (q : CutoffParameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ∀ u ∈ Icc (t / 2) t,
    q.delta u ^ 2 * q.neckRadius u ≤ ε * q.neckRadius t

def RadiusDoublingSupply (q : CutoffParameters) : Prop :=
  ∃ C T₀ : ℝ, 0 < C ∧ ∀ t, T₀ ≤ t → ∀ u ∈ Icc (t / 2) t, q.neckRadius u ≤ C * q.neckRadius t

theorem recentCutoffSupply_of_recentScale {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q) (h : RecentScaleSupply q) :
    RecentCutoffSupply records := by
  intro ε hε
  obtain ⟨T, hT, hscale⟩ := h ε hε
  refine ⟨T, hT, fun t ht n i hi h' => ?_⟩
  exact ((records n i).nominal_small h').le.trans (hscale t ht _ hi)

theorem recentScaleSupply_of_doubling (q : CutoffParameters)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → q.delta t < ε)
    (hdbl : RadiusDoublingSupply q) : RecentScaleSupply q := by
  obtain ⟨C, T₀, hC, hdbl⟩ := hdbl
  intro ε hε
  obtain ⟨B, hB⟩ := hdec (min 1 (ε / C)) (lt_min one_pos (div_pos hε hC))
  refine ⟨max T₀ (2 * |B| + 2), lt_max_of_lt_right (by positivity), fun t ht u hu => ?_⟩
  have hB0 := abs_nonneg B
  have hBB := le_abs_self B
  have ht0 : 2 * |B| + 2 ≤ t := (le_max_right _ _).trans ht
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hδ : q.delta u < ε / C := (hB u (by linarith [hu.1])).trans_le (min_le_right _ _)
  have hδpos := q.delta_pos u hu0
  have hδ1 := q.delta_lt_one u hu0
  have hru := q.neckRadius_pos u hu0
  have hrt := q.neckRadius_pos t (by linarith)
  have hd := hdbl t ((le_max_left _ _).trans ht) u hu
  exact DifferentialGeometry.sq_mul_le_of_le_div_mul_of_le_mul hC hε hδpos hδ1.le hδ.le
    hru.le hrt hd

theorem stageMetric_scalarLowerBarrier_of_cutoff_records
    (H : EventData.ObservedHistory.{u}) {parameters : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {c : ℝ} (hc : 0 < c)
    (hzero : ∀ x : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + c)) ≤ metricScalarAt (H.initialMetric 0) x)
    (j : Fin (H.eventCount + 1)) {t : ℝ} (ht : t ∈ H.stageDomain j)
    (x : (H.stage j).Carrier) :
    -3 / (2 * (t + c)) ≤ metricScalarAt (H.stageMetric j t) x := by
  have hstage := stageInitial_scalarLowerBound_of_history records hc hzero
  cases j using Fin.lastCases with
  | last =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] at ht
    by_cases hfin : H.time (Fin.last H.eventCount) < H.horizon
    · have hmetric : H.stageMetric (Fin.last H.eventCount) t =
          (H.finalSlab hfin).flow.metric t := by
        simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left hfin]
      rw [hmetric]
      exact closedSlab_scalarLowerBarrier_le hfin (H.time_nonneg _) hc (H.finalSlab hfin)
        (fun z => by rw [H.final_initial hfin]; exact hstage _ z) ht x
    · have ht' : t = H.time (Fin.last H.eventCount) :=
        le_antisymm (ht.2.trans (le_of_not_gt hfin)) ht.1
      have hmetric : H.stageMetric (Fin.last H.eventCount) t =
          H.initialMetric (Fin.last H.eventCount) := by
        simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_right hfin]
      rw [hmetric, ht']
      exact hstage _ x
  | cast i =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at ht
    have hmetric : H.stageMetric i.castSucc t = (H.event i).incoming.flow.metric t := by
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    rw [hmetric]
    exact incomingSlab_scalarLowerBarrier_le (H.time_nonneg _) hc (H.event i).incoming
      (fun z => by rw [H.event_initial i]; exact hstage _ z) ht x

theorem exists_postMetric_curvature_bounds_of_cutoff_records
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (parameters : ℕ → CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i (parameters n)) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → ∀ x : (postStage F.observation t).Carrier,
      InFixedHamiltonIveyRegion (postMetric F.observation t) (a + t) x ∧
        -3 / (2 * (t + a / 2)) ≤ metricScalarAt (postMetric F.observation t) x := by
  obtain ⟨a, ha, hfixed, hscalar⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨a, ha, ?_⟩
  intro t ht x
  let n := Nat.ceil (max t 0)
  let H := (F.tower.history n).toHistory
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨max t 0, le_max_right t 0, by
      change max t 0 ≤ (F.tower.history n).horizon
      rw [F.tower.horizon_eq]
      exact Nat.le_ceil (max t 0)⟩
  have hzero := (F.tower.initial n).fixedHamiltonIveyRegion_and_scalar_lower_bound
    hfixed hscalar
  have hpinching := H.fixedHamiltonIveyRegion_and_scalar_lower
    (records n) ha hzero.1 hzero.2
  have hscalarZero : ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + a / 2)) ≤ metricScalarAt (H.initialMetric 0) y := by
    intro y
    simpa only [H.time_zero, zero_add, show 2 * (a / 2) = a by ring] using hzero.2 y
  have hdomain : max t 0 ∈ (H.restrict b).stageDomain
      (Fin.last (H.restrict b).eventCount) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, Set.mem_Icc]
    exact ⟨H.activeStage_time_le b, le_rfl⟩
  have hmetric : postMetric F.observation t =
      H.stageMetric (H.activeStage b) (max t 0) :=
    eq_of_heq (H.restrict_stageMetric b (Fin.last (H.restrict b).eventCount)
      (max t 0) hdomain)
  have hpin := (hpinching.1 (H.activeStage b) (max t 0) (H.activeStage_mem b) x).1
  have hsc := stageMetric_scalarLowerBarrier_of_cutoff_records H (records n)
    (half_pos ha) hscalarZero (H.activeStage b) (t := max t 0) (H.activeStage_mem b) x
  rw [hmetric]
  constructor
  · have hparameter : a + t = a + max t 0 := by rw [max_eq_left ht]
    rw [hparameter]
    exact hpin
  · have hparameter : -3 / (2 * (t + a / 2)) =
        -3 / (2 * (max t 0 + a / 2)) := by rw [max_eq_left ht]
    rw [hparameter]
    exact hsc

theorem curvatureLower_of_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → ∀ x : (postStage F.observation t).Carrier,
      InFixedHamiltonIveyRegion (postMetric F.observation t) (a + t) x ∧
        -3 / (2 * (t + a / 2)) ≤ metricScalarAt (postMetric F.observation t) x := by
  obtain ⟨a, ha, hfixed, hscalar⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨a, ha, ?_⟩
  intro t ht x
  let n := Nat.ceil (max t 0)
  let H := (F.tower.history n).toHistory
  let b : Icc (0 : ℝ) H.horizon :=
    ⟨max t 0, le_max_right t 0, by
      change max t 0 ≤ (F.tower.history n).horizon
      rw [F.tower.horizon_eq]
      exact Nat.le_ceil (max t 0)⟩
  have hzero := (F.tower.initial n).fixedHamiltonIveyRegion_and_scalar_lower_bound
    hfixed hscalar
  have hpinching := H.fixedHamiltonIveyRegion_and_scalar_lower
    (records n) ha hzero.1 hzero.2
  have hscalarZero : ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + a / 2)) ≤ metricScalarAt (H.initialMetric 0) y := by
    intro y
    simpa only [H.time_zero, zero_add, show 2 * (a / 2) = a by ring] using hzero.2 y
  have hdomain : max t 0 ∈ (H.restrict b).stageDomain
      (Fin.last (H.restrict b).eventCount) := by
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, Set.mem_Icc]
    exact ⟨H.activeStage_time_le b, le_rfl⟩
  have hmetric : postMetric F.observation t =
      H.stageMetric (H.activeStage b) (max t 0) :=
    eq_of_heq (H.restrict_stageMetric b (Fin.last (H.restrict b).eventCount)
      (max t 0) hdomain)
  have hpin := (hpinching.1 (H.activeStage b) (max t 0) (H.activeStage_mem b) x).1
  have hsc := stageMetric_scalarLowerBarrier_of_cutoff_records H (records n)
    (half_pos ha) hscalarZero (H.activeStage b) (t := max t 0) (H.activeStage_mem b) x
  rw [hmetric]
  constructor
  · have hparameter : a + t = a + max t 0 := by rw [max_eq_left ht]
    rw [hparameter]
    exact hpin
  · have hparameter : -3 / (2 * (t + a / 2)) =
        -3 / (2 * (max t 0 + a / 2)) := by rw [max_eq_left ht]
    rw [hparameter]
    exact hsc

def SurgerySupplies (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (ε C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ),
    AccuracyDecaySupply q.delta ∧ RadiusAntitoneSupply q ∧
    CanonicalWindowsSupply records ∧ CanonicalConstantsSupply ε C1 C2 ∧
    CanonicalSupply F q.neckRadius ε C1 C2 ∧ NoncollapseSupply F κ ε ∧
    LargerBallAccuracySupply q.delta α ∧ LargerBallScalarLargeSupply F q.delta α ∧
    RecentCutoffSupply records

end DifferentialGeometry.RicciFlow.LongTime
