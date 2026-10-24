import DifferentialGeometry.Geometry.Fibration.StageChainEJAInhabitant
import DifferentialGeometry.Geometry.Fibration.StageChainEZeroRatio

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

theorem global_ratio_dihedralTiny (Kj : ℕ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : Gaf02ChainEJA (dihedralTinyRowPackets β₂ γc Lmax σs ζ h) Kj Ξ Γ S eg c cw
        (1 / 100000))
      (k : (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset)
      (F : dihedralZeroSource → ℝ) (N : Set dihedralZeroSource), IsOpen N ∧
      zspFace (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).zero k C.toChain.E ⊆ N ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ z ∈ N, F z = ((C.toChain.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.toChain.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) ∧
      {z | F z ≤ 0} = zspDomain
          (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).zero k C.toChain.E ∧
      {z | F z = 0} = zspFace
          (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).toLocalChartFamily
          (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).zero k C.toChain.E := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, -, -, -, -, -⟩ :=
    exists_gaf02ChainEJA_row_dihedralTiny Kj (cadj := 1 / 100000) (by norm_num)
  have hk : dihedralTinyBase ∈
      (dihedralTinyRowPackets β₂ γc Lmax σs ζ h).zero.finite_centres.toFinset :=
    (Set.Finite.mem_toFinset _).mpr rfl
  obtain ⟨F, N, hNo, hZN, -, hFs, hFr, hFle, hF0, -⟩ :=
    C.toGaf02ChainE.global_ratio (by norm_num) ⟨dihedralTinyBase, hk⟩
  exact ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, ⟨dihedralTinyBase, hk⟩, F, N, hNo,
    hZN, hFs, hFr, hFle, hF0⟩

end DifferentialGeometry.Geometry.Collapse
