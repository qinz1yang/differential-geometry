import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformSupplies
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryCanonicalSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem native_canonical_of_prepared_chain
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t =
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t) :
    HistoryCanonicalSupply F q.neckRadius Γ.epsilon
      (max Γ.C1s Γ.Cbirth) (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) := by
  have hcompat := parameter_compat_of_successors
    (fun n => (S.observation n).parameters)
    (fun n t ht => (S.observation_successor n).parameters_past t ht)
  have hnative : HistoryCanonicalSupply F
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius
      Γ.epsilon (max Γ.C1s Γ.Cbirth) (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) := by
    apply historyCanonicalSupply_of_diagonal F _ hcompat
    rw [hTower]
    exact S.observation_canonical
  intro n t x hx
  apply hnative n t x
  simpa only [hdiag t t.2.1] using hx

theorem ceiling_canonical_of_prepared_chain
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t =
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).neckRadius t)
    (X1 X2 : ClosedBirthConstants → ℝ) :
    HistoryCanonicalSupply F q.neckRadius Γ.epsilon
      (firstClosedTermCeiling.{u} X1 Γ) (secondClosedTermCeiling.{u} X2 Γ) :=
  historyCanonicalSupply_mono
    (native_canonical_of_prepared_chain S F hTower q hdiag)
    (oldC1_le X1 Γ) (oldC2_le X2 Γ)

end DifferentialGeometry.RicciFlow.LongTime
