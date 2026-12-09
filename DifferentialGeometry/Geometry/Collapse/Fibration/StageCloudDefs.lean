module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudProjectionScales
public import DifferentialGeometry.Geometry.Collapse.Fibration.FullMarkerContributors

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
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Defs

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

def gafStageTags : Fin 3 → Finset (GlobalBlockIndex L Z) := ![Finset.univ, cgpEdgeProjectionTags L Z, cgpSlimProjectionTags L Z]

def gafStageCore : Fin 3 → Set X := ![circleCloudSet L Z 7, edgeCloudSet L 7, slimCloudSet L 7]

def gafStageEnlargement : Fin 3 → Set X := ![circleCloudSet L Z 8, edgeCloudSet L 8, slimCloudSet L 8]

def gafCloud (st : Fin 3) : Set (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :=
  cgpProjMap L Z (gafStageTags L Z st) '' gafStageCore L Z st

def gafCloudEnlarged (st : Fin 3) : Set (BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :=
  cgpProjMap L Z (gafStageTags L Z st) '' gafStageEnlargement L Z st

theorem gafCloud_subset_enlarged (hΔ : 0 ≤ Δ) (st : Fin 3) :
    gafCloud L Z st ⊆ gafCloudEnlarged L Z st := by
  refine image_mono ?_
  fin_cases st
  · exact circleCloudSet_mono L Z (by norm_num)
  · exact edgeCloudSet_mono L hΔ (by norm_num)
  · exact slimCloudSet_mono L hΔ (by norm_num)


theorem gafCloud_zero : gafCloud L Z 0 = cgpGlobalMap L Z '' circleCloudSet L Z 7 := by
  change cgpProjMap L Z Finset.univ '' circleCloudSet L Z 7 = _
  rw [cgpProjMap_univ]

theorem gafCloudEnlarged_zero :
    gafCloudEnlarged L Z 0 = cgpGlobalMap L Z '' circleCloudSet L Z 8 := by
  change cgpProjMap L Z Finset.univ '' circleCloudSet L Z 8 = _
  rw [cgpProjMap_univ]

end Defs

end DifferentialGeometry.Geometry.Collapse
