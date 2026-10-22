import DifferentialGeometry.Geometry.Fibration.ActualCfs25RowCFSB
import DifferentialGeometry.Geometry.Fibration.ActualStageChainE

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

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

namespace Gaf02ChainE

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X]
  [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem cfs22_cfs23_CFSB (C : Gaf02ChainE P Kj Ξ Γ S eg c cw) :
    (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
      gafStageThreeCutoff P.toLocalChartFamily P.zero (C.toChain.g₂ p) = 1) ∧
    ∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
      gafStageTwoCutoff P.toLocalChartFamily P.zero (C.toChain.g₁ p) = 1 :=
  ⟨C.toChain.cfs22_row_CFSB.2.2.2.2.2.2.2.2.2.1, C.toChain.cfs23_row_CFSB.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem cfs25_CFSB (C : Gaf02ChainE P Kj Ξ Γ S eg c cw) :
    (∃ W : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.toChain.g₁ ⊆ W ∧ ContDiffOn ℝ ∞ C.toChain.Ψ₂ W) ∧
    ∃ W : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)), IsOpen W ∧
      range C.toChain.g₂ ⊆ W ∧ ContDiffOn ℝ ∞ C.toChain.Ψ₃ W := by
  obtain ⟨⟨W₂, hW₂, hK₂, -, hs₂⟩, h3, -⟩ := C.toChain.cfs25_smooth_CFSB
  exact ⟨⟨W₂, hW₂, hK₂, hs₂⟩, h3⟩

end Gaf02ChainE

end DifferentialGeometry.Geometry.Collapse
