import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopStageSlim
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07FibreTypes

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle Manifold Filter DifferentialGeometry.MetricGeometry
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loopMS3_FXC2
attribute [local instance] nezero_finrank_euclideanThree_LC87
attribute [local instance] instMetricNC14_FXC2 instChartedNC14_FXC2 instMetricCC14_FXC2

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "C14of" PZ => LocalChartPacketsC14D.toLocalChartPacketsC14
  (LocalChartPacketsC14Z.toLocalChartPacketsC14D PZ)

theorem loopChain_slimStandard_FXC2 {ℓ : LoopLen_FXC2} {R : ℝ} {hR : 0 < R} {Lam : ℝ}
    {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (LoopC_FXC2 ℓ) 3}
    (PZ : LocalChartPacketsC14Z (LoopC_FXC2 ℓ) (loopMetric3_FXC2 ℓ) (loopMS3_hmetric_FXC2 ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      oM)
    {Kj : ℕ} {Ξ' Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : Gaf02ChainEJA (C14of PZ) Kj Ξ' Γ S eg c cw cadj) (hK : 5 ≤ K)
    {j : LoopC_FXC2 ℓ} (hj : j ∈ PZ.slim.centres) {a : ℝ} (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    (∃ f : ClosureSphere.{0} → LoopC_FXC2 ℓ, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY_GAFC PZ.toLocalChartPackets
            ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ ∧
          C.toChain.gaf07SlimCoord_GAFC ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ p = a}) ∨
      (∃ f : Topology.Torus → LoopC_FXC2 ℓ, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY_GAFC PZ.toLocalChartPackets
            ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ ∧
          C.toChain.gaf07SlimCoord_GAFC ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ p = a}) :=
  by
    exact gaf07_slim_level_standard_C14Z_GAFC (P := PZ) C hK
      ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ ha

theorem loopChain_slimStandard_zero_FXC2 {ℓ : LoopLen_FXC2} {R : ℝ} {hR : 0 < R} {Lam : ℝ}
    {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ} {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (LoopC_FXC2 ℓ) 3}
    (PZ : LocalChartPacketsC14Z (LoopC_FXC2 ℓ) (loopMetric3_FXC2 ℓ) (loopMS3_hmetric_FXC2 ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      oM)
    {Kj : ℕ} {Ξ' Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : Gaf02ChainEJA (C14of PZ) Kj Ξ' Γ S eg c cw cadj) (hK : 5 ≤ K) (hΔ : 0 < Δ)
    {j : LoopC_FXC2 ℓ} (hj : j ∈ PZ.slim.centres) :
    (∃ f : ClosureSphere.{0} → LoopC_FXC2 ℓ, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY_GAFC PZ.toLocalChartPackets
            ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ ∧
          C.toChain.gaf07SlimCoord_GAFC ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ p = 0}) ∨
      (∃ f : Topology.Torus → LoopC_FXC2 ℓ, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY_GAFC PZ.toLocalChartPackets
            ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ ∧
          C.toChain.gaf07SlimCoord_GAFC ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ p = 0}) :=
  loopChain_slimStandard_FXC2 PZ C hK hj (by rw [abs_zero]; positivity)

end DifferentialGeometry.Geometry.Collapse
