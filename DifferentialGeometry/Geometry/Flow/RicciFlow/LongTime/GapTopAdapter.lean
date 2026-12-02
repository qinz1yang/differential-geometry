module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse
open scoped ENNReal
open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem largerBallCanonicalLateSupply_of_core {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} (h : CanonicalLateCore F ε C1 C2) :
    LargerBallCanonicalLateSupply F ε C1 C2 :=
  largerBallCanonicalLateSupply_of_history (canonicalLateCore_iff_largerBallCanonicalLateSupply.1 h)

def minAccuracyThreshold (εκ εsp εP6 εfull : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    ℝ :=
  min (min (εκ Γ) (εsp Γ)) (min (εP6 Γ) (εfull Γ))

theorem minAccuracyThreshold_pos {εκ εsp εP6 εfull : ClosedBirthConstants → ℝ}
    (h₁ : ∀ Γ, 0 < εκ Γ) (h₂ : ∀ Γ, 0 < εsp Γ) (h₃ : ∀ Γ, 0 < εP6 Γ) (h₄ : ∀ Γ, 0 < εfull Γ)
    (Γ : ClosedBirthConstants) : 0 < minAccuracyThreshold εκ εsp εP6 εfull Γ :=
  lt_min (lt_min (h₁ Γ) (h₂ Γ)) (lt_min (h₃ Γ) (h₄ Γ))

theorem minAccuracyThreshold_le (εκ εsp εP6 εfull : ClosedBirthConstants → ℝ)
    (Γ : ClosedBirthConstants) {x : ℝ} (hx : x ≤ minAccuracyThreshold εκ εsp εP6 εfull Γ) :
    x ≤ εκ Γ ∧ x ≤ εsp Γ ∧ x ≤ εP6 Γ ∧ x ≤ εfull Γ :=
  ⟨(hx.trans (min_le_left _ _)).trans (min_le_left _ _),
    (hx.trans (min_le_left _ _)).trans (min_le_right _ _),
    (hx.trans (min_le_right _ _)).trans (min_le_left _ _),
    (hx.trans (min_le_right _ _)).trans (min_le_right _ _)⟩

end DifferentialGeometry.RicciFlow.LongTime
