module

public import DifferentialGeometry.Geometry.Fibration.DihedralTinyCharts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimFullRow

@[expose] public section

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
    h.imp fun _ h => h.imp fun β₂ h => h.imp fun γc h => h.imp fun Lmax h =>
    h.imp fun σs h => h.imp fun ζ h => h.imp fun hβ h =>
    h.imp fun C _ => by
      have hcentres : (dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ hβ).slim.centres = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        exact dihedralTiny_not_mem_stratum (dihedralTinyRowBeta_le hβ) (k := 1) (by decide) p
          (((dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ hβ).slim.centres_subset hp).1)
      exact ⟨hcentres, hεr, hK,
        (C.exists_compact_slim_base_and_interior_domain hεr).imp fun K₃ hK₃ => hK₃.imp fun D₃ hD₃ =>
          ⟨hD₃.1, C.slim_piece_empty hεr K₃.carrier hcentres⟩,
        StageChainWithAdjustmentBound.full_row
          (P := dihedralTinyZeroSublevelCharts β₂ γc Lmax σs ζ hβ) C hεr hK⟩

end DifferentialGeometry.Geometry.Collapse
