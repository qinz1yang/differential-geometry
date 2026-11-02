import DifferentialGeometry.Geometry.Fibration.DihedralTinyCharts
import DifferentialGeometry.Geometry.Fibration.StageChainSlimEndFace
import DifferentialGeometry.Geometry.Fibration.StageChainSlimEndFaceInstance
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimEndFace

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

theorem free_end_faces_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).slim.centres = ∅ ∧
        ∃ (hεr : (0 : ℝ) < 1 / 2) (hK : 5 ≤ 5),
          type_of% (StageChainWithAdjustmentBound.free_end_faces
            (P := dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h) C hεr hK) := by
  have hεr : (0 : ℝ) < 1 / 2 := by norm_num
  have hK : 5 ≤ 5 := le_rfl
  exact (exists_dihedralTiny_zero_sublevel_chain Kj).imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
    h.imp fun C _ =>
    ⟨rfl, hεr, hK,
      StageChainWithAdjustmentBound.free_end_faces (P := dihedralTinyZeroSublevelCharts _ _ _ _ _ _) C hεr hK⟩

end DifferentialGeometry.Geometry.Collapse
