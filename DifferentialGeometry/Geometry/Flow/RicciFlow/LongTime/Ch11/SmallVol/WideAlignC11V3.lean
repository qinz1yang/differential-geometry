import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SmallVol.HsmallAssemblyC11V2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaContractsC11Q
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralInitialBound

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem wideLate_of_wideSupply_C11V3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (hacc : LargerBallAccuracySupply_C11S δ α) (h : LocalKappaWideSupply_C11Q F δ α nr)
    {A : ℝ} (hA : 0 < A) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal ((51200 * Real.exp 57 * A)⁻¹ * r ^ 3) ≤
          ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (51200 * Real.exp 57 * A * r),
        ∀ ρ' : ℝ, nr t / 100 ≤ ρ' → ρ' ≤ 100 * (A + 1) * r →
          H.isParabolicallyRmControlledBall t x ρ' →
          ENNReal.ofReal (κ * ρ' ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) x ρ' := by
  have hA' : 0 < 51200 * Real.exp 57 * A := by positivity
  obtain ⟨κ, hκ, hK⟩ := h _ (100 * (A + 1)) hA' (by positivity)
  refine ⟨κ, hκ, 51200 * Real.exp 57 * A, hA', ?_⟩
  intro n H t p r hT hr hsm hvol x hx ρ' hlow hup hball
  exact hK n t p r hr (accuracy_on_late_half_P6A hacc hA' hT) hsm hvol x hx ρ' hlow hup hball

theorem localKappaWindow_zero_of_wideSupply_C11V3 (D : ℝ)
    (hD : 4 * StandardCap.transitionEnd + 6 ≤ D) (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ} {A M : ℝ}, 0 < A → (∀ s, nr s ≤ M) →
      LargerBallAccuracySupply_C11S δ α → LocalKappaWideSupply_C11Q F δ α nr →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
          ∃ (fixed : StaticCapScaffold) (m : ℕ) (η : ℝ)
            (S : (H.event i).PresentedStaticCap fixed D m η b),
            η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow) →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ v v' : Icc (0 : ℝ) H.horizon, v' ≤ v → ∀ (w : (H.stageAt v').Carrier) (s : ℝ),
          0 < s → s < nr v / 50 → (v : ℝ) - s ^ 2 ≤ v' →
          s ^ 4 * normSq0S (H.stageMetric (H.activeStage v') v') w 4
            (metricRm04At (H.stageMetric (H.activeStage v') v') w) = 1 →
          ∃ V : SpatialCanonicalWitness (H.stageMetric (H.activeStage v') v') ε C1 C2 w,
            V.capTubeHasNeckChart ε) →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt_P6B F (fun _ => 0) A κ'' := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_wide_window_C11V2.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ α nr A M hA hnrM hacc hwide hcapS hcan hdeg
  obtain ⟨κ, hκ, hL⟩ := wideLate_of_wideSupply_C11V3 hacc hwide hA
  exact hE hA hκ hnrM (wideWindow_of_wideLate_C11V2 hA hL) hcapS hcan hdeg

theorem nr_clamp_le_C11V3 {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) (s : ℝ) :
    (fun s' => nr (max s' 0)) s ≤ nr 0 :=
  hanti (le_refl (0 : ℝ)) (le_max_right s 0) (le_max_right s 0)

theorem localKappaWideSupply_clamp_C11V3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (h : LocalKappaWideSupply_C11Q F δ α nr) :
    LocalKappaWideSupply_C11Q F δ α (fun s => nr (max s 0)) := by
  intro A L hA hL
  obtain ⟨κ, hκ, hK⟩ := h A L hA hL
  refine ⟨κ, hκ, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ρ' hlow hup hball
  have hmax : max (t : ℝ) 0 = t := max_eq_left t.2.1
  exact hK n t p r hr hacc hsmall hvol x hx ρ' (by simpa only [hmax] using hlow) hup hball

theorem exists_stageDegreeBound_C11V3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) :
    ∃ N : ℕ, 0 < N ∧
      ∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N := by
  obtain ⟨N, hN, hb⟩ := DifferentialGeometry.RicciFlow.Surgery.initial_finite_freeFactor_bound P
  exact ⟨N, hN, fun n j => DifferentialGeometry.RicciFlow.Surgery.stage_degree_of_freeFactor_ancestry N hb
    (fun q => DifferentialGeometry.RicciFlow.Surgery.retained_history_freeFactor (F.tower.history n) (F.tower.initial n) j
      q)⟩

theorem four_transitionEnd_le_modelRadius_C11V3 {q : CutoffParameters}
    (h : CollarWindowSupply_C11E.{u} q) : 4 * StandardCap.transitionEnd + 6 ≤ q.modelRadius := by
  have hte := StandardCap.transitionEnd_pos
  have h2 := h.2
  unfold capWindowRadius_C11E at h2
  linarith

theorem hcapS_of_records_C11V3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} (records : CutoffRecords_C11S F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow) {ε₀ : ℝ}
    (hacc : q.modelAccuracy ≤ ε₀) (hord : 2 ≤ q.modelOrder) :
    ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
        ∃ (fixed : StaticCapScaffold) (m : ℕ) (η : ℝ)
          (S : (H.event i).PresentedStaticCap fixed q.modelRadius m η b),
          η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow :=
  fun n i b => ⟨q.fixed, q.modelOrder, q.modelAccuracy, (records n i).static b, hacc, hord,
    hwin n i b⟩

theorem hcan_of_canonicalSupply_C11V3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {nr : ℝ → ℝ} {ε C1 C2 : ℝ}
    (hanti : AntitoneOn nr (Ici 0))
    (hcanon : HistoryCanonicalSupply_C11S F nr ε C1 C2)
    (hcomp : ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (v' : Icc (0 : ℝ) H.horizon) (w : (H.stageAt v').Carrier) (s : ℝ),
        0 < s → s < nr v' / 50 →
        s ^ 4 * normSq0S (H.stageMetric (H.activeStage v') v') w 4
          (metricRm04At (H.stageMetric (H.activeStage v') v') w) = 1 →
        (s⁻¹) ^ 2 ≤ 2500 * metricScalarAt (H.stageMetric (H.activeStage v') v') w) :
    ∀ n, let H := (F.tower.history n).toHistory;
      ∀ v v' : Icc (0 : ℝ) H.horizon, v' ≤ v → ∀ (w : (H.stageAt v').Carrier) (s : ℝ),
        0 < s → s < nr v / 50 → (v : ℝ) - s ^ 2 ≤ v' →
        s ^ 4 * normSq0S (H.stageMetric (H.activeStage v') v') w 4
          (metricRm04At (H.stageMetric (H.activeStage v') v') w) = 1 →
        ∃ V : SpatialCanonicalWitness (H.stageMetric (H.activeStage v') v') ε C1 C2 w,
          V.capTubeHasNeckChart ε := by
  intro n H v v' hv'v w s hs hsnr hvs hcont
  have hnr : nr v ≤ nr v' := hanti v'.2.1 v.2.1 hv'v
  have hsnr' : s < nr v' / 50 := lt_of_lt_of_le hsnr (by linarith)
  have h1 := hcomp n v' w s hs hsnr' hcont
  refine hcanon n v' w ?_
  have h50 : 50 * s < nr v' := by linarith
  have hlt : (50 * s) ^ 2 < nr v' ^ 2 := pow_lt_pow_left₀ h50 (by positivity) two_ne_zero
  have hinv : (nr v' ^ 2)⁻¹ < ((50 * s) ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) hlt
  have he : ((50 * s) ^ 2)⁻¹ = (s⁻¹) ^ 2 / 2500 := by
    field_simp
    ring
  rw [he] at hinv
  have hR : (s⁻¹) ^ 2 / 2500 ≤ metricScalarAt (H.stageMetric (H.activeStage v') v') w := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  exact hinv.trans_le hR

theorem localKappaWindow_zero_of_narrowTuple_C11V3 (D : ℝ)
    (hD : 4 * StandardCap.transitionEnd + 6 ≤ D) (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {q : CutoffParameters} {A : ℝ}, 0 < A →
      q.modelRadius = D → q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
      ∀ records : CutoffRecords_C11S F q,
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) →
      AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 →
      (∀ n, let H := (F.tower.history n).toHistory;
        ∀ (v' : Icc (0 : ℝ) H.horizon) (w : (H.stageAt v').Carrier) (s : ℝ),
          0 < s → s < q.neckRadius v' / 50 →
          s ^ 4 * normSq0S (H.stageMetric (H.activeStage v') v') w 4
            (metricRm04At (H.stageMetric (H.activeStage v') v') w) = 1 →
          (s⁻¹) ^ 2 ≤ 2500 * metricScalarAt (H.stageMetric (H.activeStage v') v') w) →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      LargerBallAccuracySupply_C11S δ α → LocalKappaWideSupply_C11Q F δ α q.neckRadius →
      ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt_P6B F (fun _ => 0) A κ'' := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_wideSupply_C11V3.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ α q A hA hDq hacc' hord records hwin hanti hcanon hcomp hdeg hacc hwide
  have hcan := hcan_of_canonicalSupply_C11V3 hanti hcanon hcomp
  subst hDq
  exact hE (nr := fun s => q.neckRadius (max s 0)) (M := q.neckRadius 0) hA
    (nr_clamp_le_C11V3 hanti) hacc (localKappaWideSupply_clamp_C11V3 hwide)
    (hcapS_of_records_C11V3 records hwin hacc' hord)
    (by
      intro n H v v' hv'v w s hs hsnr hvs hcont
      have hmax : max (v : ℝ) 0 = v := max_eq_left v.2.1
      exact hcan n v v' hv'v w s hs (by simpa only [hmax] using hsnr) hvs hcont)
    hdeg

theorem hwin_of_linkedWindows_C11V3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {records : CutoffRecords_C11S F q}
    (h : LinkedWindowsSupply_C11E records) :
    ∀ n i b, ((records n i).static b).hasCanonicalWindow :=
  fun n i b => linkedCanonicalWindow_hasCanonicalWindow_C11E _ (h n i b)

end DifferentialGeometry.RicciFlow.LongTime
