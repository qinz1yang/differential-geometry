import DifferentialGeometry.Geometry.Fibration.DihedralTinyCharts
import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRow
import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRowInstance
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimFullRow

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

theorem full_row_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        ∃ (hεr : (0 : ℝ) < 1 / 2) (hK : 5 ≤ 5),
          (∃ K₃ D₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
            D₃.carrier = K₃.carrier ∩ C.slimC3 ∧ C.slimPiece K₃.carrier = ∅) ∧
          type_of% (StageChainWithAdjustmentBound.full_row
            (P := dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h) C hεr hK) := by
  have hεr : (0 : ℝ) < 1 / 2 := by norm_num
  have hK : 5 ≤ 5 := le_rfl
  exact (exists_dihedralTiny_zero_sublevel_chain Kj).imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C _ =>
    ⟨rfl, hεr, hK,
      (C.exists_compact_slim_base_and_interior_domain hεr).imp fun K₃ hK₃ => hK₃.imp fun D₃ hD₃ =>
        ⟨hD₃.1, C.slim_piece_empty hεr K₃.carrier rfl⟩,
      StageChainWithAdjustmentBound.full_row (P := dihedralTinyZeroSublevelCharts _ _ _ _ _ _) C hεr hK⟩

end DifferentialGeometry.Geometry.Collapse
