module

public import DifferentialGeometry.Geometry.Fibration.StageChainDihedralInhabitant
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroIsolationRow

@[expose] public section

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

theorem exists_dihedralTiny_zero_block_isolation (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000)),
      (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.centres.Nonempty ∧
      200 * c 2 / (1600 * (1000000 * 1200)) < 1 / 1000 ∧
      ∀ (i : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset)
        (p : dihedralZeroSource),
        ‖C.toChain.E p (.inr (.inr (.inr (.inl i)))) -
            cgpGlobalMap (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
              (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero p (.inr (.inr (.inr (.inl i))))‖ <
          200 * c 2 / (1600 * (1000000 * 1200)) *
            ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.zero i.1
              ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_stageChainWithAdjustmentBound_dihedralTiny Kj (cadj := 1 / 100000) (by norm_num)
  obtain ⟨hδ, hrow⟩ := C.toStageChainWithPlanes.zeroBlock_isolation_row
  obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.mp
    ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.covers_stratum
      (dihedralTiny_mem_stratum_zero (dihedralTinyRowBeta_le h) dihedralTinyBase))
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨i, hi⟩, hδ,
    fun i p => ((hrow i).2 p).1 2⟩

end DifferentialGeometry.Geometry.Collapse
