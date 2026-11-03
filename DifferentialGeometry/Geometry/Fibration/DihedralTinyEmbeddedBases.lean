module

public import DifferentialGeometry.Geometry.Fibration.EmbeddedStratumBases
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_embedded_bases (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).circle.centres = ∅ ∧
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        type_of% (C.toChain.row C.rough C.c_lt_adj) := by
  exact (exists_dihedralTiny_zero_sublevel_chain Kj).imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C _ => ⟨rfl, rfl, rfl, C.toChain.row C.rough C.c_lt_adj⟩

end DifferentialGeometry.Geometry.Collapse
