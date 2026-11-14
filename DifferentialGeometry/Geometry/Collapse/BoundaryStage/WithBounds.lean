module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Chain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainChoiceValidity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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
