module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageClouds
public import DifferentialGeometry.Geometry.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.BlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

variable [Fintype κ] [∀ i, FiniteDimensional ℝ (V i)]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

open Classical in
def stageTarget (st : Fin 3) : Submodule ℝ (BlockSpace (fun _ : BlockTag L Z => ℝ²)) :=
  (blockRestrict (stageTags L Z st)).range

open Classical in
theorem stage_target_star_projection (st : Fin 3) :
    (stageTarget L Z st).starProjection = blockRestrict (stageTags L Z st) :=
  blockRestrict_eq_starProjection _

open Classical in
theorem stage_target_star_projection_global_map (st : Fin 3) (p : X) :
    (stageTarget L Z st).starProjection (globalBlockMap L Z p) =
      projectedGlobalMap L Z (stageTags L Z st) p := by
  exact congrArg
    (fun f : BlockSpace (fun _ : BlockTag L Z => ℝ²) →L[ℝ]
        BlockSpace (fun _ : BlockTag L Z => ℝ²) => f (globalBlockMap L Z p))
    (stage_target_star_projection L Z st)

variable {L Z} in
open Classical in
theorem mem_global_stage_target_iff {st : Fin 3} {v : BlockSpace (fun _ : BlockTag L Z => ℝ²)} :
    v ∈ stageTarget L Z st ↔ blockRestrict (stageTags L Z st) v = v :=
  mem_range_blockRestrict_iff

end DifferentialGeometry.Geometry.Collapse
