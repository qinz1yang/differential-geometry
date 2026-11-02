import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreProperties
import DifferentialGeometry.Geometry.Fibration.CircleSlimLocalTriviality

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_isotopy (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ∃ (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) S)
      (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) ∞ S)
      (ι₀ ι₁ : S → X),
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) 𝓘(ℝ, E3) ∞ ι₀ ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) 𝓘(ℝ, E3) ∞ ι₁ ∧
      range ι₀ = {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
        cgpCoord P.toLocalChartFamily P.zero (.inl i) p = (ρ i.1)⁻¹ •
          blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w} ∧
      range ι₁ = (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
  obtain ⟨ha, heq, -, -⟩ := C.circle_whole_fibre hc hβ hd w hW i hm hr
  rw [heq]
  exact C.toChain.circle_level_pair hc hβ hd i ha

theorem slim_isotopy (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 2)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w)
    (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
      4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w) :
    ∃ (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) S)
      (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) ∞ S)
      (ι₀ ι₁ : S → X),
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ∞ ι₀ ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ∞ ι₁ ∧
      range ι₀ = {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
        (P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p =
          EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inr (.inl i)) w)} ∧
      range ι₁ = (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
  obtain ⟨ha, heq, -, -⟩ := C.slim_whole_fibre_axis hc w hW i hm hr
  rw [heq]
  exact C.toChain.slim_level_pair hc i ha

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
