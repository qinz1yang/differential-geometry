module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterBranchOuts
public import DifferentialGeometry.Geometry.Fibration.StageChain

@[expose] public section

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

def gafGraphOmega : ℝ := max 1 (max tcpGraphConst (max egpGraphConst sgpGraphBound))

theorem one_le_gafGraphOmega : 1 ≤ gafGraphOmega := le_max_left _ _

theorem tcpGraphConst_le_gafGraphOmega : tcpGraphConst ≤ gafGraphOmega :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem egpGraphConst_le_gafGraphOmega : egpGraphConst ≤ gafGraphOmega :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem sgpGraphBound_le_gafGraphOmega : sgpGraphBound ≤ gafGraphOmega :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

structure RoughStratumCharts
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) : Prop where
  circle : circleGraphApproximation P (eg 0)
  edge : edgeGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (eg 1)
  slim : slimGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (eg 2)
  os : ∀ j, Ξ j < 1 / (1000 * (gafGraphOmega + 1)) ∧ eg j < S j / 1000 ∧
    2 * eg j < 1 / (48 * gafGraphOmega)
  one_sheet : ∀ j (Rr rx : ℝ), 0 < Rr → 9 / 20 * S j * Rr ≤ rx →
    (2 * eg j + 25 / 12 * (1 + gafGraphOmega) * Ξ j * S j) * Rr < S j * Rr / 100 ∧
      S j * Rr / 100 < rx / 4 ∧ Ξ j < 1 / (2 * gafGraphOmega)
  rank_margin : ∀ j (ν : ℝ), ν ≤ eg j → ν + eg j ≤ 1 / (48 * gafGraphOmega)
  sigma_le : ∀ j, S j < Ξ j / 10000
  cw_nonneg : ∀ j, 0 ≤ cw j

namespace RoughStratumCharts

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}

theorem eps_lt_margin (R : RoughStratumCharts C) (j : Fin 3) :
    Ξ j < 1 / (2 * gafGraphOmega) ∧ Ξ j / 3 < 1 / (2 * gafGraphOmega) := by
  have hΩ := one_le_gafGraphOmega
  obtain ⟨hΞ, -, -⟩ := R.os j
  have hΞpos : 0 < Ξ j := (C.numbers.1 j).1
  have h1 : 1 / (1000 * (gafGraphOmega + 1)) ≤ 1 / (2 * gafGraphOmega) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hΞ.trans_le h1, by linarith⟩

theorem normal_add_rough_le (R : RoughStratumCharts C) (j : Fin 3) {ν : ℝ} (hν : ν ≤ eg j) :
    ν + eg j ≤ 1 / (48 * gafGraphOmega) := by
  obtain ⟨-, -, h2⟩ := R.os j
  linarith

theorem one_sheet_budget (R : RoughStratumCharts C) (j : Fin 3) {Rr rx : ℝ} (hR : 0 < Rr)
    (hrx : 9 / 20 * S j * Rr ≤ rx) :
    (2 * eg j + 25 / 12 * (1 + gafGraphOmega) * Ξ j * S j) * Rr < S j * Rr / 100 ∧
      S j * Rr / 100 < rx / 4 ∧ Ξ j < 1 / (2 * gafGraphOmega) := by
  obtain ⟨hΞ, he, -⟩ := R.os j
  exact one_sheet_proximity_budget one_le_gafGraphOmega (C.numbers.1 j).2.1 hR he.le
    (C.numbers.1 j).1.le hΞ.le hrx

end RoughStratumCharts

end DifferentialGeometry.Geometry.Collapse
