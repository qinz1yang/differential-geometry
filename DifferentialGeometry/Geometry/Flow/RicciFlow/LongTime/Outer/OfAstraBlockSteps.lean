import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepOfAstra
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_blockTower_of_astra (Dstar εReserve : ℝ) (hDstar : 0 < Dstar)
    (hεReserve : 0 < εReserve) (cMax : ℝ) (hcMax : 0 < cMax) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (X₀ : BlockState pBase C P g 0),
      Inv Cdist cMax Dstar εReserve X₀ ∧ X₀.history = RetainedCoreHistory.atZero P g ∧
      X₀.radius ≤ 1 ∧
      ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve,
        T.block 0 = X₀ ∧ T.toChain.state 0 = X₀ := by
  obtain ⟨Cdist, hCdist, C, -, hC⟩ :=
    exists_blockSteps_of_astra.{u} Dstar εReserve hDstar hεReserve cMax hcMax
  refine ⟨Cdist, hCdist, C, fun P g => ?_⟩
  obtain ⟨pBase, prepared, hbase, hdist, hres, hstep⟩ := hC P g
  obtain ⟨X₀, hX₀, hhist, hrad⟩ :=
    exists_inv_base Cdist cMax Dstar εReserve hcMax prepared hbase hdist hres
  exact ⟨pBase, X₀, hX₀, hhist, hrad,
    exists_chain_of_blockSteps hstep X₀ hX₀ hhist hrad⟩

theorem a12_of_astra_blockSteps (P : OrientedThreeStage.{u}) (g : P.Metric)
    (Dstar εReserve : ℝ) (hDstar : 0 < Dstar) (hεReserve : 0 < εReserve)
    (cMax : ℝ) (hcMax : 0 < cMax)
    (hS8 : ∀ (Cdist : ℝ≥0) (C : ClosedBirthConstants) (pBase : CutoffParameters)
      (X₀ : BlockState pBase C P g 0),
      Inv Cdist cMax Dstar εReserve X₀ → X₀.history = RetainedCoreHistory.atZero P g →
      X₀.radius ≤ 1 →
      ∀ T : BlockTower pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ →
        ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
          LargerBallScalarLargeSupply F (chainDiagonal T.toChain).delta
            (diagonalAccuracy (chainDiagonal T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨Cdist, -, C, -, hC⟩ :=
    exists_blockSteps_of_astra.{u} Dstar εReserve hDstar hεReserve cMax hcMax
  obtain ⟨pBase, prepared, hbase, hdist, hres, hstep⟩ := hC P g
  obtain ⟨X₀, hX₀, hhist, hrad⟩ :=
    exists_inv_base Cdist cMax Dstar εReserve hcMax prepared hbase hdist hres
  exact a12_of_blockSteps P g pBase C Cdist cMax Dstar εReserve X₀ hX₀ hhist hrad hstep
    fun T hT => hS8 Cdist C pBase X₀ hX₀ hhist hrad T hT

end DifferentialGeometry.RicciFlow.LongTime
