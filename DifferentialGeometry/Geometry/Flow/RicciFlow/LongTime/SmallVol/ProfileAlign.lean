module

public import DifferentialGeometry.Analysis.Order.Monotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.HamiltonIveyComparison

public section


set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hcapS_restrict_of_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} (records : CutoffRecords F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow) {ε₀ : ℝ}
    (hacc : q.modelAccuracy ≤ ε₀) (hord : 2 ≤ q.modelOrder)
    (hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ q.modelRadius) :
    ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
        ∃ (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (m : ℕ) (η : ℝ)
          (S : (H.event i).PresentedStaticCap fixed (4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6) m η b),
          η ≤ ε₀ ∧ 2 ≤ m ∧ S.hasCanonicalWindow := by
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hD' : 0 < 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 := by positivity
  intro n H i b
  exact ⟨q.fixed, 2, ε₀,
    ((records n i).static b).restrictCanonicalWindow (hwin n i b) hD' hD hord hacc, le_rfl,
    le_rfl,
    ((records n i).static b).hasCanonicalWindow_restrictCanonicalWindow (hwin n i b) hD' hD
      hord hacc (by linarith)⟩

theorem smallVolWindow_of_hext (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {pBase q : CutoffParameters} {A : ℝ}, 0 < A →
      CollarWindowSupply.{u} pBase → ModelConstraintsSupply pBase εProf.{u} →
      q.modelRadius = pBase.modelRadius → q.modelOrder = pBase.modelOrder →
      q.modelAccuracy = pBase.modelAccuracy → pBase.modelAccuracy ≤ ε₀ →
      ∀ records : CutoffRecords F q, LinkedWindowsSupply records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'' := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_wide_window_late.{u}
    (4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6) le_rfl ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F pBase q A hA hP3 hprof hrad hord hacc hacc₀ records hlink hδanti hρanti hcanon hdeg
    hwide
  have hD : 4 * DifferentialGeometry.Geometry.Neck.transitionEnd + 6 ≤ q.modelRadius := by
    rw [hrad]
    exact four_transitionEnd_le_modelRadius hP3
  have hord2 : 2 ≤ q.modelOrder := by
    rw [hord]
    exact hprof.2.1
  have hq : q.modelAccuracy ≤ ε₀ := by
    rw [hacc]
    exact hacc₀
  have hS7 := largerBallAccuracySupply_diagonal q hδanti
  obtain ⟨c, c', hc, hc', hHI, hlow⟩ := history_hamiltonIvey_and_scalar_lower_bound_of_records records
  have hcomp := invSq_le_scalar_of_hamiltonIvey (nr := q.neckRadius) (M := q.neckRadius 0)
    (q.neckRadius_pos 0 le_rfl) (fun s hs => hρanti (Set.mem_Ici.mpr le_rfl) hs hs) hc hc' hHI hlow
  obtain ⟨T₀, hcan⟩ := hcan_late_of_canonicalSupply hρanti hcanon hcomp
  obtain ⟨κ, hκ, hL⟩ := wideLate_of_wideSupply hS7
    (localKappaWideSupply_clamp hwide) hA
  exact hE (nr := fun s => q.neckRadius (max s 0)) (M := q.neckRadius 0) hA hκ
    (DifferentialGeometry.Analysis.Order.antitoneOn_max_zero_le hρanti)
    (wideWindow_of_wideLate (F := F) (nr := fun s => q.neckRadius (max s 0)) (κ := κ) hA
      hL)
    (hcapS_restrict_of_records records (hwin_of_linkedWindows hlink) hq hord2 hD)
    ⟨T₀, by
      intro n H v v' hT0 hv'v w s hs hsnr hvs hcont
      have hmax : max (v : ℝ) 0 = v := max_eq_left v.2.1
      exact hcan n v v' hT0 hv'v w s hs (by simpa only [hmax] using hsnr) hvs hcont⟩
    hdeg

end DifferentialGeometry.RicciFlow.LongTime
