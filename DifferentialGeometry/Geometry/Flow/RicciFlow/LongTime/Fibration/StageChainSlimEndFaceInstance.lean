module

public import DifferentialGeometry.Geometry.Fibration.DihedralTinyCharts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimEndFace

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
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, _⟩ :=
    exists_dihedralTiny_zero_sublevel_chain Kj
  refine ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ?_, hεr, hK, ?_⟩
  · apply Set.ext
    intro j
    constructor
    · intro hj
      exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le h) (k := 1) (by decide) j
        (((dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h).slim.centres_subset hj).1)
    · intro hj
      exact hj.elim
  · exact StageChainWithAdjustmentBound.free_end_faces
      (P := dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ h) C hεr hK

end DifferentialGeometry.Geometry.Collapse
