module

public import DifferentialGeometry.Geometry.Collapse.BoundaryMarkerCloudRadius
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCloudPlaneCoherence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFullMarkerContributors

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

section Defs

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def stageTags : Fin 3 → Finset (BlockTag L Z) := ![Finset.univ, zeroSlimEdgeTags L Z,
    zeroSlimTags L Z]

def stageCore : Fin 3 → Set X := ![circleCoreSet L Z 7, edgeCoreSet L 7,
    slimCoreSet L 7]

def stageEnlargement : Fin 3 → Set X := ![circleCoreSet L Z 8, edgeCoreSet L 8,
    slimCoreSet L 8]

def stageCloud (st : Fin 3) : Set (BlockSpace (fun _ : BlockTag L Z => ℝ²)) :=
  projectedGlobalMap L Z (stageTags L Z st) '' stageCore L Z st

def stageCloudEnlarged (st : Fin 3) : Set (BlockSpace (fun _ : BlockTag L Z => ℝ²)) :=
  projectedGlobalMap L Z (stageTags L Z st) '' stageEnlargement L Z st

theorem cloud_subset_enlarged (hΔ : 0 ≤ Δ) (st : Fin 3) :
    stageCloud L Z st ⊆ stageCloudEnlarged L Z st := by
  refine image_mono ?_
  fin_cases st
  · exact circleCoreSet_mono L Z (by norm_num)
  · exact edgeCoreSet_mono L hΔ (by norm_num)
  · exact slimCoreSet_mono L hΔ (by norm_num)

end Defs

theorem stage_cloud_metric_comparability
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3)
    (sel : BlockSpace (fun _ : BlockTag L Z => ℝ²) → X)
    (hsel : ∀ x ∈ stageCloudEnlarged L Z st, projectedGlobalMap L Z (stageTags L Z st)
        (sel x) = x)
    {sg L' : ℝ} (hsg : 0 ≤ sg) (hL' : 0 ≤ L') (hLsg : L' * sg ≤ 1 / 5) :
    ∀ x ∈ stageCloudEnlarged L Z st, ∀ y ∈ stageCloudEnlarged L Z st,
      dist y x ≤ L' * max (sg * ρ (sel y)) (sg * ρ (sel x)) →
      sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel y) ∧ sg * ρ (sel y) ≤ (5 / 3) * (sg * ρ (sel x)) := by
  fin_cases st
  · intro x hx y hy hd
    have huniv := projectedGlobalMap_univ L Z
    have hx' : globalBlockMap L Z (sel x) = x :=
      (congrFun huniv (sel x)).symm.trans (hsel x hx)
    have hy' : globalBlockMap L Z (sel y) = y :=
      (congrFun huniv (sel y)).symm.trans (hsel y hy)
    obtain ⟨hr, -, hmc⟩ := first_cloud_scale_control L Z hsg hLsg
    have hrx : scaleRadius (scaleBlockTag L Z) sg x = sg * ρ (sel x) :=
      (congrArg (scaleRadius (scaleBlockTag L Z) sg) hx').symm.trans (hr (sel x))
    have hry : scaleRadius (scaleBlockTag L Z) sg y = sg * ρ (sel y) :=
      (congrArg (scaleRadius (scaleBlockTag L Z) sg) hy').symm.trans (hr (sel y))
    have h := hmc x ⟨sel x, hx'⟩ y ⟨sel y, hy'⟩ (by rw [hrx, hry]; exact hd)
    rwa [hrx, hry] at h
  · exact edge_cloud_selected_radius_control L Z hΔ hΛ hsmall sel hsel hsg hL' hLsg
  · exact slim_cloud_selected_radius_control L Z hΔ hΛ hsmall sel hsel hsg hL' hLsg

variable {Lmax τ γ : ℝ}

local instance instMetricNSC_GAF2_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNSC_GAF2_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCSC_GAF2_BAUGP
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

end DifferentialGeometry.Geometry.Collapse
