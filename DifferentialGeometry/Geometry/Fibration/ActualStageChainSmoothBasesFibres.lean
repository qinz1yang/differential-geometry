import DifferentialGeometry.Geometry.Fibration.ActualStageChainSmoothBases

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem Gaf02Chain.stageMap_mem_markedBase_R74
    {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5_BAS P.toLocalChartPackets st) :
    C.stageMap_BAS st p ∈ C.markedBase_BAS st := by
  fin_cases st
  · obtain ⟨j, hj, hη⟩ := hp
    exact mem_iUnion.mpr ⟨j, C.circle_mem_patch_of_domain5_BAS j hj hη⟩
  · obtain ⟨j, hj, hη, ht⟩ := hp
    exact mem_iUnion.mpr ⟨j, C.edge_mem_patch_of_domain5_BAS j hj hη ht⟩
  · obtain ⟨j, hj, hη⟩ := hp
    exact mem_iUnion.mpr ⟨j, C.slim_mem_patch_of_domain5_BAS j hj hη⟩

namespace SmoothStageBasesOn74

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw}

theorem final_eq_iff_R74 (A : SmoothStageBasesOn74 C) {st : Fin 3} {p p' : X}
    (hp : p ∈ gafStageDomain5_BAS P.toLocalChartPackets st)
    (hp' : p' ∈ gafStageDomain5_BAS P.toLocalChartPackets st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p') ↔
      C.stageMap_BAS st p = C.stageMap_BAS st p' := by
  rw [A.later.final_factor st p, A.later.final_factor st p']
  exact ⟨fun h => A.later.later_injOn st (C.stageMap_mem_markedBase_R74 st hp)
    (C.stageMap_mem_markedBase_R74 st hp') h, fun h => by rw [h]⟩

theorem fibre_domain5_R74 (A : SmoothStageBasesOn74 C) (st : Fin 3)
    {w₀ : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hw₀ : w₀ ∈ C.markedBase_BAS st) :
    {p | p ∈ gafStageDomain5_BAS P.toLocalChartPackets st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.Θ_BAS st w₀} =
      {p | p ∈ gafStageDomain5_BAS P.toLocalChartPackets st ∧ C.stageMap_BAS st p = w₀} := by
  ext p
  refine ⟨fun ⟨hp, he⟩ => ⟨hp, ?_⟩, fun ⟨hp, hf⟩ => ⟨hp, ?_⟩⟩
  · rw [A.later.final_factor st p] at he
    exact A.later.later_injOn st (C.stageMap_mem_markedBase_R74 st hp) hw₀ he
  · rw [A.later.final_factor st p, hf]

end SmoothStageBasesOn74

end DifferentialGeometry.Geometry.Collapse
