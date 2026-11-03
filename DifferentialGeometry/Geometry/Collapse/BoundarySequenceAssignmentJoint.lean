module

public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyOver
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarLinearCompletion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

structure BoundaryRegisterOverChainScale {Θ : BoundaryStratumThresholds} {θ ν : ℝ}
    {χ : BoundaryChainThresholds} (E : BoundaryEarlyChainScale Θ θ ν χ) (V : ℝ) extends
    BoundaryRegisterOverX E.toBoundaryEarlyOverX V where
  Lmax_ge_σC : Θ.σC⁻¹ ≤ Lmax
  Lmax_ge_σE : (Θ.sigmaEdge E.toBdryParamsScale)⁻¹ ≤ Lmax
  Lmax_ge_σS : (Θ.sigmaSlim E.toBdryParamsScale)⁻¹ ≤ Lmax
  εN_le_θ : εN ≤ θ ^ 2 / 40000000

def BoundaryMemberOutputWithChainScale {Θ : BoundaryStratumThresholds} {θ ν : ℝ}
    {χ : BoundaryChainThresholds} {K : ℕ} {A : ℝ → ℝ}
    {E : BoundaryEarlyChainScale Θ θ ν χ} {V : ℝ}
    (S : BoundaryStandingSequence K A Θ.δStar) (n : ℕ)
    (R : BoundaryRegisterOverChainScale E V) : Prop :=
  BoundaryMemberOutputX S n R.toBoundaryRegisterOverX ∧
    BoundaryCollarLinearCompletion (S.W n) (S.g n) K A (boundaryCounterexampleRatio S.δ₀ (n + 1))
      (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc
      R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz R.βd R.εN θ

section Output

variable {Θ : BoundaryStratumThresholds} {θ ν : ℝ} {χ : BoundaryChainThresholds}
  {K : ℕ} {A : ℝ → ℝ} {E : BoundaryEarlyChainScale Θ θ ν χ} {V : ℝ}
  {S : BoundaryStandingSequence K A Θ.δStar} {n : ℕ} {R : BoundaryRegisterOverChainScale E V}

theorem BoundaryMemberOutputWithChainScale.supply (h : BoundaryMemberOutputWithChainScale S n R)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) ((S.W n).pieceInterior ⊤) 3) :
    Nonempty (BoundarySupply K A E.β R.βd R.εN E.Λ E.w E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε
      E.γc E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz θ (S.W n) (S.g n)
      (boundaryCounterexampleRatio S.δ₀ (n + 1)) (n + 1) (S.B n) oM) :=
  h.2.supply oM

theorem BoundaryMemberOutputWithChainScale.premises (h : BoundaryMemberOutputWithChainScale S n R) :
    BoundaryRegisterPremisesX E.toBoundaryEarlyOverX R.toBoundaryRegisterOverX
      (n + 1) :=
  h.1.premises

end Output

end DifferentialGeometry.Geometry.Collapse
