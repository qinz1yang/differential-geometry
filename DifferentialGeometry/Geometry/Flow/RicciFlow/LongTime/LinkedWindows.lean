import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepRetention
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hasLinkedCanonicalWindow_iff_linkedCanonicalWindow {P Q : OrientedThreeStage.{u}} {a s : ℝ}
    {E : MetricCutCapEvent P Q a s} {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : E.RetainedBoundaryIndex} {S : E.PresentedStaticCap fixed D m ε b} :
    S.hasLinkedCanonicalWindow ↔ linkedCanonicalWindow S :=
  Iff.rfl

theorem linkedWindowsSupply_of_hlink {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q)
    (hlink : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      ((records n i).static b).hasLinkedCanonicalWindow) :
    LinkedWindowsSupply records :=
  hlink

theorem lateLinkedHlink_of_fineLinked {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
    (W : ∀ n, DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialStepRetention (S.state n) (S.state (n + 1))
      (S.accuracy n) (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n))
    (hfine : ∀ k (i : Fin (S.state (k + 1)).native.eventCount) b,
      (((W k).fineRecords i).static b).hasLinkedCanonicalWindow) :
    ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∀ (i : Fin (S.state (k + 1)).native.eventCount) b,
      linkedCanonicalWindow (((W k).fineRecords i).static b) :=
  ⟨0, fun k _ i b => hfine k i b⟩

end DifferentialGeometry.RicciFlow.LongTime
