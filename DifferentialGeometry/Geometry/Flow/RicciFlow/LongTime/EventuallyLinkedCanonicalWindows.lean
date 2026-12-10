module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileHypotheses

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def hasEventuallyLinkedCanonicalWindows (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T : ℝ, ∀ n, ∃ p : CutoffParameters,
    p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
    p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
    D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
    ∃ records : ∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory i p,
      ∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)

theorem hasEventuallyLinkedCanonicalWindows.to_hasLateLargeCapWindows {Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ}
    (h : hasEventuallyLinkedCanonicalWindows Hp) : hasLateLargeCapWindows Hp := by
  intro D ζ m hζ
  obtain ⟨T, hT⟩ := h D ζ m hζ
  refine ⟨T, fun n => ?_⟩
  obtain ⟨p, h1, h2, h3, -, h5, h6, h7, records, hlink⟩ := hT n
  exact ⟨p, h1, h2, h3, h5, h6, h7, records,
    fun i hi b => linkedCanonicalWindow_hasCanonicalWindow _ (hlink i hi b)⟩

end DifferentialGeometry.RicciFlow.LongTime
