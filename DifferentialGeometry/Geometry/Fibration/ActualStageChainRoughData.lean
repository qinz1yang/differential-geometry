import DifferentialGeometry.Geometry.Fibration.ActualStageChain
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV2BranchOuts
import DifferentialGeometry.Geometry.Collapse.OneSheetBudget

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

def gafGraphOmega_BAS : ℝ := max 1 (max tcpGraphConst (max egpGraphConst sgpGraphBound))

theorem one_le_gafGraphOmega_BAS : 1 ≤ gafGraphOmega_BAS := le_max_left _ _

theorem tcpGraphConst_le_gafGraphOmega_BAS : tcpGraphConst ≤ gafGraphOmega_BAS :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem egpGraphConst_le_gafGraphOmega_BAS : egpGraphConst ≤ gafGraphOmega_BAS :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem sgpGraphBound_le_gafGraphOmega_BAS : sgpGraphBound ≤ gafGraphOmega_BAS :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

structure Gaf02RoughData
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) : Prop where
  circle : Tcp05OutV2 P (eg 0)
  edge : Egp06OutV2 P.toLocalChartPacketsRVZ (eg 1)
  slim : Sgp04OutV2 P.toLocalChartPacketsRVZ (eg 2)
  os : ∀ j, Ξ j < 1 / (1000 * (gafGraphOmega_BAS + 1)) ∧ eg j < S j / 1000 ∧
    2 * eg j < 1 / (48 * gafGraphOmega_BAS)
  one_sheet : ∀ j (Rr rx : ℝ), 0 < Rr → 9 / 20 * S j * Rr ≤ rx →
    (2 * eg j + 25 / 12 * (1 + gafGraphOmega_BAS) * Ξ j * S j) * Rr < S j * Rr / 100 ∧
      S j * Rr / 100 < rx / 4 ∧ Ξ j < 1 / (2 * gafGraphOmega_BAS)
  rank_margin : ∀ j (ν : ℝ), ν ≤ eg j → ν + eg j ≤ 1 / (48 * gafGraphOmega_BAS)
  sigma_le : ∀ j, S j < Ξ j / 10000
  cw_nonneg : ∀ j, 0 ≤ cw j

namespace Gaf02RoughData

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw}

theorem eps_lt_margin_BAS (R : Gaf02RoughData C) (j : Fin 3) :
    Ξ j < 1 / (2 * gafGraphOmega_BAS) ∧ Ξ j / 3 < 1 / (2 * gafGraphOmega_BAS) := by
  have hΩ := one_le_gafGraphOmega_BAS
  obtain ⟨hΞ, -, -⟩ := R.os j
  have hΞpos : 0 < Ξ j := (C.numbers.1 j).1
  have h1 : 1 / (1000 * (gafGraphOmega_BAS + 1)) ≤ 1 / (2 * gafGraphOmega_BAS) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hΞ.trans_le h1, by linarith⟩

theorem normal_add_rough_le_BAS (R : Gaf02RoughData C) (j : Fin 3) {ν : ℝ} (hν : ν ≤ eg j) :
    ν + eg j ≤ 1 / (48 * gafGraphOmega_BAS) := by
  obtain ⟨-, -, h2⟩ := R.os j
  linarith

theorem one_sheet_BAS (R : Gaf02RoughData C) (j : Fin 3) {Rr rx : ℝ} (hR : 0 < Rr)
    (hrx : 9 / 20 * S j * Rr ≤ rx) :
    (2 * eg j + 25 / 12 * (1 + gafGraphOmega_BAS) * Ξ j * S j) * Rr < S j * Rr / 100 ∧
      S j * Rr / 100 < rx / 4 ∧ Ξ j < 1 / (2 * gafGraphOmega_BAS) := by
  obtain ⟨hΞ, he, -⟩ := R.os j
  exact one_sheet_proximity_budget one_le_gafGraphOmega_BAS (C.numbers.1 j).2.1 hR he.le
    (C.numbers.1 j).1.le hΞ.le hrx

end Gaf02RoughData

end DifferentialGeometry.Geometry.Collapse
