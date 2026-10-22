import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SmallVol.ProfileAlignC11V4

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_stageDegreeBound_uniform_C11V4 (P : OrientedThreeStage.{u}) :
    ∃ N : ℕ, 0 < N ∧ ∀ {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) (j),
      DifferentialGeometry.RicciFlow.Surgery.StageFiniteDegreeBound ((F.tower.history n).toHistory.stage j) N := by
  obtain ⟨N, hN, hb⟩ := DifferentialGeometry.RicciFlow.Surgery.initial_finite_freeFactor_bound P
  exact ⟨N, hN, fun F n j => DifferentialGeometry.RicciFlow.Surgery.stage_degree_of_freeFactor_ancestry N hb
    (fun q => DifferentialGeometry.RicciFlow.Surgery.retained_history_freeFactor (F.tower.history n)
      (F.tower.initial n) j q)⟩

theorem s8_of_smallVol_C11V4 (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {pBase q : CutoffParameters},
      CollarWindowSupply_C11E.{u} pBase → ModelConstraintsSupply_C11E pBase εProf_C11E.{u} →
      q.modelRadius = pBase.modelRadius → q.modelOrder = pBase.modelOrder →
      q.modelAccuracy = pBase.modelAccuracy → pBase.modelAccuracy ≤ ε₀ →
      ∀ records : CutoffRecords_C11S F q, LinkedWindowsSupply_C11E records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 →
      LocalKappaWideSupply_C11Q F q.delta (diagonalAccuracy_C11S q.delta) q.neckRadius →
      LargerBallCanonicalLateSupply_C11E F ε C1 C2 →
      (∀ A : ℝ, 1 < A → (∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt_P6B F (fun _ => 0) A κ'') →
        LargerBallCanonicalLateSupply_C11E F ε C1 C2 →
        LargerBallScalarAt_C11S F q.delta (diagonalAccuracy_C11S q.delta) A) →
      LargerBallScalarLargeSupply_C11S F q.delta (diagonalAccuracy_C11S q.delta) := by
  obtain ⟨N, hN, hdeg⟩ := exists_stageDegreeBound_uniform_C11V4.{u} P
  obtain ⟨ε₀, hε₀, hE⟩ := smallVolWindow_of_hext_C11V4.{u} ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro g F pBase q hP3 hprof hrad hord hacc hacc₀ records hlink hδanti hρanti hcanon hwide hb
    hspine A hA
  exact hspine A hA (hE (zero_lt_one.trans hA) hP3 hprof hrad hord hacc hacc₀ records hlink hδanti
    hρanti hcanon (hdeg F) hwide) hb

end DifferentialGeometry.RicciFlow.LongTime
