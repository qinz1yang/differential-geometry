import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.ProfileAlign
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem s8_of_smallVol (ε C1 C2 : ℝ) (P : OrientedThreeStage.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {pBase q : CutoffParameters},
      CollarWindowSupply.{u} pBase → ModelConstraintsSupply pBase εProf.{u} →
      q.modelRadius = pBase.modelRadius → q.modelOrder = pBase.modelOrder →
      q.modelAccuracy = pBase.modelAccuracy → pBase.modelAccuracy ≤ ε₀ →
      ∀ records : CutoffRecords F q, LinkedWindowsSupply records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      LargerBallCanonicalLateSupply F ε C1 C2 →
      (∀ A : ℝ, 1 < A → (∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') →
        LargerBallCanonicalLateSupply F ε C1 C2 →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A) →
      LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) := by
  obtain ⟨N, hN, hdeg⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_uniform_stageDegreeBound.{u} P
  obtain ⟨ε₀, hε₀, hE⟩ := smallVolWindow_of_hext.{u} ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro g F pBase q hP3 hprof hrad hord hacc hacc₀ records hlink hδanti hρanti hcanon hwide hb
    hspine A hA
  exact hspine A hA (hE (zero_lt_one.trans hA) hP3 hprof hrad hord hacc hacc₀ records hlink hδanti
    hρanti hcanon (hdeg F) hwide) hb

end DifferentialGeometry.RicciFlow.LongTime
