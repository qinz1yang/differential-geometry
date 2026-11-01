import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedWindows
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

structure LinkedAndFine {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} (S : PreparedSpatialChain pB Γ P g) : Prop where
  linked_windows_supply : ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q), F.tower = S.tower →
    (q.fixed = pB.fixed ∧ q.modelRadius = pB.modelRadius ∧ q.modelOrder = pB.modelOrder ∧
      q.modelAccuracy = pB.modelAccuracy ∧ q.recenterConstant = pB.recenterConstant) →
    (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) →
    LinkedWindowsSupply records
  eventually_linked_canonical_window : ∀ {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
    (W : ∀ n, PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
      (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n)),
    ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∀ (i : Fin (S.state (k + 1)).native.eventCount) b,
      linkedCanonicalWindow (((W k).fineRecords i).static b)

theorem LinkedAndFine.of_fineLinked {pB : CutoffParameters}
    {Γ : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    {S : PreparedSpatialChain pB Γ P g}
    (hS10 : ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
      (records : CutoffRecords F q), F.tower = S.tower →
      (q.fixed = pB.fixed ∧ q.modelRadius = pB.modelRadius ∧ q.modelOrder = pB.modelOrder ∧
        q.modelAccuracy = pB.modelAccuracy ∧ q.recenterConstant = pB.recenterConstant) →
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
        (j : Fin (S.observation n).history.eventCount), i.val = j.val →
          HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
          HEq (records n i).delta ((S.observation n).records j).delta ∧
          HEq (records n i).order ((S.observation n).records j).order ∧
          HEq (records n i).neck ((S.observation n).records j).neck ∧
          HEq (records n i).static ((S.observation n).records j).static) →
      LinkedWindowsSupply records)
    (hfine : ∀ {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
      (W : ∀ n, PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
        (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n)),
      ∀ k (i : Fin (S.state (k + 1)).native.eventCount) b,
        (((W k).fineRecords i).static b).hasLinkedCanonicalWindow) :
    LinkedAndFine S :=
  ⟨hS10, fun W => lateLinkedHlink_of_fineLinked S W (hfine W)⟩

theorem linkedAndFine_iff {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {S : PreparedSpatialChain pB Γ P g} :
    LinkedAndFine S ↔
      ((∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
        (records : CutoffRecords F q), F.tower = S.tower →
        (q.fixed = pB.fixed ∧ q.modelRadius = pB.modelRadius ∧ q.modelOrder = pB.modelOrder ∧
          q.modelAccuracy = pB.modelAccuracy ∧ q.recenterConstant = pB.recenterConstant) →
        (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
          (j : Fin (S.observation n).history.eventCount), i.val = j.val →
            HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
            HEq (records n i).delta ((S.observation n).records j).delta ∧
            HEq (records n i).order ((S.observation n).records j).order ∧
            HEq (records n i).neck ((S.observation n).records j).neck ∧
            HEq (records n i).static ((S.observation n).records j).static) →
        LinkedWindowsSupply records) ∧
      (∀ {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
        (W : ∀ n, PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
          (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n)),
        ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∀ (i : Fin (S.state (k + 1)).native.eventCount) b,
          linkedCanonicalWindow (((W k).fineRecords i).static b))) :=
  ⟨fun h => ⟨h.linked_windows_supply, h.eventually_linked_canonical_window⟩, fun h => ⟨h.1, h.2⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
