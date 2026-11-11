module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.CircleSlimFibrePropertiesSlim
public import DifferentialGeometry.Geometry.Fibration.DihedralTinyCharts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_chain_with_circle_slim_chart_bounds (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        ∃ (hβ : dihedralTinyRowBeta β₂ 2 ≤ 1 / 10000000)
          (hd : (0 : ℝ) + dihedralTinyRowBeta β₂ 2 < 1 / 10) (h5 : 5 ≤ 5),
          type_of% (StageChainWithAdjustmentBound.circle_and_slim_rows C hβ hd h5 dihedralTinyOrientation) := by
  exact (exists_dihedralTiny_zero_sublevel_chain Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C hC => ⟨rfl, rfl, rfl, (dihedralTinyRowBeta_two _).trans_le hC.2.1,
      by rw [zero_add, dihedralTinyRowBeta_two]; linarith [hC.2.1], le_rfl,
      by
        exact C.circle_and_slim_rows ((dihedralTinyRowBeta_two _).trans_le hC.2.1)
          (by rw [zero_add, dihedralTinyRowBeta_two]; linarith [hC.2.1]) le_rfl
          dihedralTinyOrientation⟩

end DifferentialGeometry.Geometry.Collapse
