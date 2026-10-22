import DifferentialGeometry.Geometry.Fibration.ActualStageChainEJAInhabitant
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEZeroIsolationRow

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

attribute [local instance] dihedralTinyMetricSpace_CHI

theorem zsp01_row_dihedralTiny_ZSP35 (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainEJA (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000)),
      (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).zero.centres.Nonempty ∧
      200 * c 2 / (1600 * (1000000 * 1200)) < 1 / 1000 ∧
      ∀ (i : (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset)
        (p : dihedralZeroSource),
        ‖C.toChain.E p (.inr (.inr (.inr (.inl i)))) -
            cgpGlobalMap (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).toLocalChartFamily
              (dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).zero p (.inr (.inr (.inr (.inl i))))‖ <
          200 * c 2 / (1600 * (1000000 * 1200)) *
            ((dihedralTinyRowPackets_CHI β₂ γc Lmax σs ζ h).zero.zero i.1
              ((Set.Finite.mem_toFinset _).mp i.2)).radius := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_gaf02ChainEJA_row_dihedralTiny_CHI Kj (cadj := 1 / 100000) (by norm_num)
  obtain ⟨hδ, hrow⟩ := C.toGaf02ChainE.zsp01_row_ZSP35
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨dihedralTinyBase_CHI, rfl⟩, hδ,
    fun i p => ((hrow i).2 p).1 2⟩

end DifferentialGeometry.Geometry.Collapse
