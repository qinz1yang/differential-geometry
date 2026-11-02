import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ClosedDiskRadiusBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.RouteWAssembly
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hasAttainedExteriorAreaObstructionAfter_of_analyticAdmissibility
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ) (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier) :
    hasAttainedExteriorAreaObstructionAfter F (L.decomposition j C) := by
  obtain ⟨H⟩ := hadm
  exact hasAttainedExteriorAreaObstructionAfter_of_scalar_radius_bound K hK δ H hdec L j hj C
    fun M => exists_uniform_radius_bound_in_exterior_of_prescribedCuspMeridianTop M

theorem hasExteriorAreaObstructionAfter_of_analyticAdmissibility
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ) (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier) :
    hasExteriorAreaObstructionAfter F (L.decomposition j C) :=
  (hasAttainedExteriorAreaObstructionAfter_of_analyticAdmissibility K hK δ hadm hdec L j hj
    C).toObstruction

end DifferentialGeometry.RicciFlow.LongTime
