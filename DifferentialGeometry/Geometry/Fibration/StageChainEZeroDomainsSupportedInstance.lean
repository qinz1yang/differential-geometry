module

public import DifferentialGeometry.Geometry.Fibration.StageChainDihedralInhabitant
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroDomainsSupported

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

theorem supported_isotopy_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000))
      (k : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset)
      (Φ : ℝ → dihedralZeroSource ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ dihedralZeroSource),
      (∀ x, Φ 0 x = x) ∧
      Φ 1 '' {z | ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.zero k.1
          ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero k C.toChain.E := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_stageChainWithAdjustmentBound_dihedralTiny Kj (cadj := 1 / 100000) (by norm_num)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
    ((dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.covers_stratum
      (dihedralTiny_mem_stratum_zero (dihedralTinyRowBeta_le h) dihedralTinyBase))
  obtain ⟨hk, -⟩ := Set.mem_iUnion.mp hk
  have hk' : k ∈
      (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset :=
    (Set.Finite.mem_toFinset _).mpr hk
  obtain ⟨-, Φ, -, -, -, hΦ0, -, -, h1, -⟩ :=
    C.toStageChainWithPlanes.supported_isotopy (by norm_num) ⟨k, hk'⟩
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨k, hk'⟩, Φ, hΦ0, h1⟩

end DifferentialGeometry.Geometry.Collapse
