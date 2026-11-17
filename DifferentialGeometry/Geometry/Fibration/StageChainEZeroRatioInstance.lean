module

public import DifferentialGeometry.Geometry.Fibration.StageChainDihedralInhabitant
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroRatio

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

theorem global_ratio_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000))
      (k : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset)
      (F : dihedralZeroSource → ℝ) (N : Set dihedralZeroSource), IsOpen N ∧
      zspFace (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero k C.toChain.E ⊆ N ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ z ∈ N, F z = ((C.toChain.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.toChain.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) ∧
      {z | F z ≤ 0} = zspDomain
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero k C.toChain.E ∧
      {z | F z = 0} = zspFace
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero k C.toChain.E := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_stageChainWithAdjustmentBound_dihedralTiny Kj (cadj := 1 / 100000) (by norm_num)
  have hp : dihedralTinyBase ∈ scaledSplittingStratum dihedralTinyRho dihedralTinyRho_pos (dihedralTinyRowBeta β₂) 0 :=
    dihedralTiny_mem_stratum_zero (dihedralTinyRowBeta_le h) dihedralTinyBase
  have hcov := (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.covers_stratum hp
  let hcov' := Set.mem_iUnion₂.mp hcov
  let k : (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset :=
    ⟨Classical.choose hcov',
      (Set.Finite.mem_toFinset
        (dihedralTinyBetaFamily β₂ γc Lmax σs ζ h).zero.finite_centres).mpr
        (Classical.choose (Classical.choose_spec hcov'))⟩
  obtain ⟨F, N, hNo, hZN, -, hFs, hFr, hFle, hF0, -⟩ :=
    C.toStageChainWithPlanes.global_ratio (by norm_num) k
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, k, F, N, hNo,
    hZN, hFs, hFr, hFle, hF0⟩

end DifferentialGeometry.Geometry.Collapse
