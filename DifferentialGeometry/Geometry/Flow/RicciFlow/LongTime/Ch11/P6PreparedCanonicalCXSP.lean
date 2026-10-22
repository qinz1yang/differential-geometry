import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongUniformSuppliesC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.HistoryCanonicalSupplyC11RD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilingC11GT6
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem native_canonical_of_prepared_chain_CXSP
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t =
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t) :
    HistoryCanonicalSupply_C11S F q.neckRadius Γ.epsilon
      (max Γ.C1s Γ.Cbirth) (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) := by
  have hcompat := parameter_compat_of_successors_C11RD
    (fun n => (S.observation n).parameters)
    (fun n t ht => (S.observation_successor n).parameters_past t ht)
  have hnative : HistoryCanonicalSupply_C11S F
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius
      Γ.epsilon (max Γ.C1s Γ.Cbirth) (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) := by
    apply historyCanonicalSupply_of_diagonal_C11RD F _ hcompat
    rw [hTower]
    exact S.observation_canonical
  intro n t x hx
  apply hnative n t x
  simpa only [hdiag t t.2.1] using hx

theorem ceiling_canonical_of_prepared_chain_CXSP
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t =
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t)
    (X1 X2 : ClosedBirthConstants → ℝ) :
    HistoryCanonicalSupply_C11S F q.neckRadius Γ.epsilon
      (C1P6_C11GT6.{u} X1 Γ) (C2P6_C11GT6.{u} X2 Γ) :=
  historyCanonicalSupply_mono_C12X
    (native_canonical_of_prepared_chain_CXSP S F hTower q hdiag)
    (oldC1_le_C1P6_C11GT6 X1 Γ) (oldC2_le_C2P6_C11GT6 X2 Γ)

end DifferentialGeometry.RicciFlow.LongTime
