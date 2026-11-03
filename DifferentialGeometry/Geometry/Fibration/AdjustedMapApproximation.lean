module

public import DifferentialGeometry.Geometry.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem StageChain.map_close_to_original
    {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
    {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (C : StageChain P Kj Ξ Γ S eg c cw) {cadj : ℝ}
    (hc : c 2 < cadj) :
    C.E = C.Ψ₃ ∘ C.Ψ₂ ∘ C.Ψ₁ ∘ cgpGlobalMap P.toLocalChartFamily P.zero ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < cadj * ρ p) ∧
      ∃ Hd : ℝ, Hd < cadj ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
          Hd * Real.sqrt (g.inner p w w) := by
  obtain ⟨Hd, hHd, hD⟩ := C.stage_derivative_lt.2.2
  exact ⟨rfl, C.stage_smooth.2.2, fun p => (C.stage_error_lt.2.2 p).trans_le
    (mul_le_mul_of_nonneg_right hc.le (hρ p).le), Hd, hHd.trans hc, hD⟩

theorem StageChainWithPlanes.adjusted
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    {cadj : ℝ} (hc : c 2 < cadj) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        C.E ∧
      (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < cadj * ρ p) ∧
      ∃ Hd : ℝ, Hd < cadj ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
          Hd * Real.sqrt (g.inner p w w) :=
  (C.toChain.map_close_to_original hc).2

end DifferentialGeometry.Geometry.Collapse
