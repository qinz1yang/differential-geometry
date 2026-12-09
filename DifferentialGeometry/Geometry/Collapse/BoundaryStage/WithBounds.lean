module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Chain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRoughData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransfer

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

structure BoundaryChainChoiceValidity (Ξ Γ Sg eg c cw : Fin 3 → ℝ) (cadj : ℝ) : Prop where
  quality : ∀ j, 0 < Γ j ∧ Γ j < 1 ∧ Sg j < Γ j / 250 ∧ 0 < eg j ∧ eg j < 1 / 100 ∧
    eg j < Γ j * Sg j / 100
  graph : Sg 0 < Γ 0 ^ 3 / (125 * (tcpGraphConst + 2 * bmConst)) ∧
    Sg 1 < Γ 1 ^ 3 / (125 * (egpGraphConst + 2 * bmConst)) ∧
    Sg 2 < Γ 2 ^ 3 / (125 * (sgpGraphBound + 2 * bmConst))
  os : ∀ j, Ξ j < 1 / (1000 * (gafGraphOmega + 1)) ∧ eg j < Sg j / 1000 ∧
    2 * eg j < 1 / (48 * gafGraphOmega)
  one_sheet : ∀ j (Rr rx : ℝ), 0 < Rr → 9 / 20 * Sg j * Rr ≤ rx →
    (2 * eg j + 25 / 12 * (1 + gafGraphOmega) * Ξ j * Sg j) * Rr < Sg j * Rr / 100 ∧
      Sg j * Rr / 100 < rx / 4 ∧ Ξ j < 1 / (2 * gafGraphOmega)
  rank_margin : ∀ j (ν : ℝ), ν ≤ eg j → ν + eg j ≤ 1 / (48 * gafGraphOmega)
  sigma_le : ∀ j, Sg j < Ξ j / 10000
  cw_nonneg : ∀ j, 0 ≤ cw j
  c_lt_adj : c 2 < cadj
  c_two_lt : c 2 < 1 / 1000
  c_two_lt_one_hundred_thousandth : c 2 < 1 / 100000

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

structure WithBounds
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F)
    {Γ Sg eg : Fin 3 → ℝ}
    (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg)
    (Kj : ℕ) (Ξ c cw : Fin 3 → ℝ) (bcut bder κ cadj : ℝ) : Type where
  toChain : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ
  std : 0 ≤ Λ ∧ 0 < Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 100 * Δ * Λ ≤ 1 / 100 ∧ 0 ≤ V ∧ 0 < β 1 ∧
    0 < b ∧ e ≤ 1 / 10 ∧ 1 ≤ Δ ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
    σs ∈ Icc (0 : ℝ) 1 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1
  validity : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj
  deriv_bound : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
    ‖mvfderiv W.model (Φ.stageMap) p v‖ ≤
      bder * Real.sqrt (g.inner p v v)

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
