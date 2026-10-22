import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.ReserveByPointC11W6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.CutoffRecordModelRestrictionC11RB
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SmallVol.WideAlignC11V3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SuppliesOfAstraC11A

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def coarsenRecords_C11W7 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {D : ℝ} {m : ℕ} (hD : 0 < D)
    (hDq : D ≤ q.modelRadius) (hm : m ≤ q.modelOrder) (records : CutoffRecords_C11S F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow) :
    CutoffRecords_C11S F (q.withModelWindow_C11RB D m q.modelAccuracy hD q.modelAccuracy_pos) :=
  fun n i => (records n i).restrictModelWindow_C11RB (hwin n i) hD hDq hm le_rfl

theorem coarsenRecords_window_C11W7 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {D : ℝ} {m : ℕ} (hD : 0 < D)
    (hDq : D ≤ q.modelRadius) (hm : m ≤ q.modelOrder) (records : CutoffRecords_C11S F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hcap : StandardCap.transitionEnd < D + 1) :
    ∀ n i b, ((coarsenRecords_C11W7 hD hDq hm records hwin n i).static b).hasCanonicalWindow :=
  fun n i b => (records n i).hasCanonicalWindow_restrictModelWindow_C11RB (hwin n i) hD hDq hm
    le_rfl hcap b

theorem exists_uniform_stageDegreeBound_C11W7 (P : OrientedThreeStage.{u}) :
    ∃ N : ℕ, 0 < N ∧ ∀ {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) (j),
      DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N := by
  obtain ⟨N, hN, hb⟩ := DifferentialGeometry.RicciFlow.Surgery.initial_finite_freeFactor_bound P
  exact ⟨N, hN, fun F n j => DifferentialGeometry.RicciFlow.Surgery.stage_degree_of_freeFactor_ancestry N hb
    (fun q => DifferentialGeometry.RicciFlow.Surgery.retained_history_freeFactor (F.tower.history n) (F.tower.initial n) j
      q)⟩

theorem localKappaWindow_zero_of_narrowTuple_records_ge_C11W7 (D : ℝ)
    (hD : 4 * StandardCap.transitionEnd + 6 ≤ D) (ε C1 C2 : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
      {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {q : CutoffParameters} {A : ℝ}, 0 < A →
      D ≤ q.modelRadius → q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
      ∀ records : CutoffRecords_C11S F q,
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) →
      AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 →
      (∀ n j, DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      LargerBallAccuracySupply_C11S δ α → LocalKappaWideSupply_C11Q F δ α q.neckRadius →
      ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt_P6B F (fun _ => 0) A κ'' := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_narrowTuple_records_C11V3.{u} D hD ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ α q A hA hDq hacc hord records hwin hanti hcanon hdeg hS7 hwide
  have hte := StandardCap.transitionEnd_pos
  have hDpos : 0 < D := by linarith
  have hcap : StandardCap.transitionEnd < D + 1 := by linarith
  exact hE (q := q.withModelWindow_C11RB D 2 q.modelAccuracy hDpos q.modelAccuracy_pos) hA rfl
    hacc le_rfl (coarsenRecords_C11W7 hDpos hDq hord records hwin)
    (coarsenRecords_window_C11W7 hDpos hDq hord records hwin hcap) hanti hcanon hdeg hS7 hwide

theorem rawSurgery_ext_C11W7 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F F' : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (h : F.tower = F'.tower) : F = F' := by
  cases F
  cases F'
  cases h
  rfl

theorem localKappaWindow_of_chain_C11W7 (D : ℝ) (hD : 4 * StandardCap.transitionEnd + 6 ≤ D)
    (C : ClosedBirthConstants) (N : ℕ) (hN : 0 < N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {pBase : CutoffParameters} {P : OrientedThreeStage.{u}} {g : P.Metric}
      (S : PreparedSpatialChain pBase C P g), D ≤ pBase.modelRadius →
      pBase.modelAccuracy ≤ ε₀ → 2 ≤ pBase.modelOrder →
      (∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) (j),
        DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N) →
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = S.tower ∧
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
          q.neckRadius t = (chainDiagonal_C11A S).neckRadius t) ∧
        (LocalKappaWideSupply_C11Q F q.delta (diagonalAccuracy_C11S q.delta) q.neckRadius →
          ∀ A : ℝ, 0 < A → ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt_P6B F (fun _ => 0) A κ'') := by
  obtain ⟨ε₀, hε₀, hE⟩ := localKappaWindow_zero_of_narrowTuple_records_ge_C11W7.{u} D hD
    C.epsilon (max C.C1s C.Cbirth) (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase P g S hDp hacc hord hdeg
  obtain ⟨F, q, κ, records, hTower, ⟨-, hrad, hordq, haccq, -⟩, hκ, hκanti, hδanti, hρanti,
    hpref, -, hcan, hwin, hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  have hconst := canonicalConstantsSupply_of_closedBirthConstants_C11A C
  have hsup := supplies_of_astra_C11A F q κ records C.epsilon (max C.C1s C.Cbirth)
    (max C.C2s (max C.Cbirth (C.Cgrad : ℝ))) hconst hκ hκanti hδanti hρanti hcan hwin hnc hδlim
    hrecent
  refine ⟨F, q, hTower, fun t ht => ?_, fun hwide A hA => ?_⟩
  · have hmem : t ∈ Icc (0 : ℝ) (Nat.ceil t : ℝ) := ⟨ht, Nat.le_ceil t⟩
    exact ⟨(hpref (Nat.ceil t) t hmem).1, (hpref (Nat.ceil t) t hmem).2.1⟩
  · have hDq : D ≤ q.modelRadius := by
      rw [hrad]
      exact hDp
    have haccQ : q.modelAccuracy ≤ ε₀ := by
      rw [haccq]
      exact hacc
    have hordQ : 2 ≤ q.modelOrder := by
      rw [hordq]
      exact hord
    exact hE hA hDq haccQ hordQ records hwin hρanti hcan (hdeg F) hsup.2.2.2.2.2.2.1 hwide

theorem a12_of_astra_byPoint_window_C11W7 (P : OrientedThreeStage.{u}) (g : P.Metric)
    (Dstar : ℝ) (hD : 4 * StandardCap.transitionEnd + 6 ≤ Dstar) (cMax : ℝ) (hcMax : 0 < cMax)
    (εK : ClosedBirthConstants → ℝ) (hεK : ∀ C, 0 < εK C)
    (hK : ∀ {pBase : CutoffParameters} {C : ClosedBirthConstants}
      (S : PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (q : CutoffParameters), F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A S).neckRadius t) →
      pBase.modelAccuracy ≤ εK C → Dstar ≤ pBase.modelRadius → 2 ≤ pBase.modelOrder →
      LocalKappaWideSupply_C11Q F q.delta (diagonalAccuracy_C11S q.delta) q.neckRadius)
    (hclosure : ∀ {pBase : CutoffParameters} {C : ClosedBirthConstants}
      (S : PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      F.tower = S.tower → pBase.modelAccuracy ≤ εK C → Dstar ≤ pBase.modelRadius →
      2 ≤ pBase.modelOrder →
      (∀ A : ℝ, 0 < A → ∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt_P6B F (fun _ => 0) A κ'') →
      LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A S).delta
        (diagonalAccuracy_C11S (chainDiagonal_C11A S).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  have hte := StandardCap.transitionEnd_pos
  have hDstar : 0 < Dstar := by linarith
  obtain ⟨N, hN, hdegN⟩ := exists_uniform_stageDegreeBound_C11W7.{u} P
  have hex := fun C : ClosedBirthConstants => localKappaWindow_of_chain_C11W7.{u} Dstar hD C N hN
  let ε₀ : ClosedBirthConstants → ℝ := fun C => Classical.choose (hex C)
  have hε₀ : ∀ C, 0 < ε₀ C := fun C => (Classical.choose_spec (hex C)).1
  refine a12_of_astra_byPoint_C11W6 P g Dstar hDstar cMax hcMax (fun C => min (εK C) (ε₀ C))
    (fun C => lt_min (hεK C) (hε₀ C)) ?_
  intro Cdist C pBase X₀ hacc hrad hord _ _ _ T _ F hF
  have hacc₁ : pBase.modelAccuracy ≤ εK C := hacc.trans (min_le_left _ _)
  have hacc₂ : pBase.modelAccuracy ≤ ε₀ C := hacc.trans (min_le_right _ _)
  obtain ⟨F₀, q, hF₀, hq, himp⟩ := (Classical.choose_spec (hex C)).2 T.toChain hrad hacc₂ hord
    (fun F' n j => hdegN F' n j)
  have hFF : F = F₀ := rawSurgery_ext_C11W7 (hF.trans hF₀.symm)
  have hwin := himp (hK T.toChain F₀ q hF₀ hq hacc₁ hrad hord)
  rw [← hFF] at hwin
  exact hclosure T.toChain F hF hacc₁ hrad hord hwin

end DifferentialGeometry.RicciFlow.LongTime
