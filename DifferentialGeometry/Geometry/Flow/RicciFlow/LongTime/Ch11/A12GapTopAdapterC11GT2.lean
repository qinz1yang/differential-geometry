import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6LateCoreP6X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.S15.SliceBridgeC11S15
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePortC11P

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Collapse
open scoped ENNReal
open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem largerBallCanonicalLateSupply_of_core_C11GT2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} (h : CanonicalLateCore_P6X F ε C1 C2) :
    LargerBallCanonicalLateSupply_C11E F ε C1 C2 :=
  largerBallCanonicalLateSupply_of_history_C11S15 (canonicalLateCore_iff_P6X.1 h)

def εK_threshold_C11GT2 (εκ εsp εP6 εfull : ClosedBirthConstants → ℝ) (Γ : ClosedBirthConstants) :
    ℝ :=
  min (min (εκ Γ) (εsp Γ)) (min (εP6 Γ) (εfull Γ))

theorem εK_threshold_pos_C11GT2 {εκ εsp εP6 εfull : ClosedBirthConstants → ℝ}
    (h₁ : ∀ Γ, 0 < εκ Γ) (h₂ : ∀ Γ, 0 < εsp Γ) (h₃ : ∀ Γ, 0 < εP6 Γ) (h₄ : ∀ Γ, 0 < εfull Γ)
    (Γ : ClosedBirthConstants) : 0 < εK_threshold_C11GT2 εκ εsp εP6 εfull Γ :=
  lt_min (lt_min (h₁ Γ) (h₂ Γ)) (lt_min (h₃ Γ) (h₄ Γ))

theorem εK_threshold_le_C11GT2 (εκ εsp εP6 εfull : ClosedBirthConstants → ℝ)
    (Γ : ClosedBirthConstants) {x : ℝ} (hx : x ≤ εK_threshold_C11GT2 εκ εsp εP6 εfull Γ) :
    x ≤ εκ Γ ∧ x ≤ εsp Γ ∧ x ≤ εP6 Γ ∧ x ≤ εfull Γ :=
  ⟨(hx.trans (min_le_left _ _)).trans (min_le_left _ _),
    (hx.trans (min_le_left _ _)).trans (min_le_right _ _),
    (hx.trans (min_le_right _ _)).trans (min_le_left _ _),
    (hx.trans (min_le_right _ _)).trans (min_le_right _ _)⟩

end DifferentialGeometry.RicciFlow.LongTime
