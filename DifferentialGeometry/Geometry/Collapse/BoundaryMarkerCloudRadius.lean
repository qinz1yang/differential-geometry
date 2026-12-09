module

public import DifferentialGeometry.Geometry.Collapse.BoundaryMarkerCloud
public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudScaleBounds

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem edge_cloud_selected_radius_control
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (select : BlockSpace (fun _ : BlockTag L Z => ℝ²) → X)
    (hselect : ∀ x ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) '' edgeCoreSet L 8,
      projectedGlobalMap L Z (zeroSlimEdgeTags L Z) (select x) = x)
    {sg L' : ℝ} (hsg : 0 ≤ sg) (hL' : 0 ≤ L') (hLsg : L' * sg ≤ 1 / 5) :
    ∀ x ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) '' edgeCoreSet L 8,
      ∀ y ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) '' edgeCoreSet L 8,
        dist y x ≤ L' * max (sg * ρ (select y)) (sg * ρ (select x)) →
        sg * ρ (select x) / (5 / 3) ≤ sg * ρ (select y) ∧
          sg * ρ (select y) ≤ (5 / 3) * (sg * ρ (select x)) := by
  intro x hx y hy hd
  have hx' := hselect x hx
  have hy' := hselect y hy
  refine selected_radius_ratio hsg ((edge_marker_scale_on_projected_cloud L Z hΔ hΛ hsmall).2.2.2 sg L'
    hsg hL' hLsg (select x) (select y) (by rw [hx']; exact hx) (by rw [hy']; exact hy) ?_)
  rw [hx', hy']
  exact hd

theorem slim_cloud_selected_radius_control
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (select : BlockSpace (fun _ : BlockTag L Z => ℝ²) → X)
    (hselect : ∀ x ∈ projectedGlobalMap L Z (zeroSlimTags L Z) '' slimCoreSet L 8,
      projectedGlobalMap L Z (zeroSlimTags L Z) (select x) = x)
    {sg L' : ℝ} (hsg : 0 ≤ sg) (hL' : 0 ≤ L') (hLsg : L' * sg ≤ 1 / 5) :
    ∀ x ∈ projectedGlobalMap L Z (zeroSlimTags L Z) '' slimCoreSet L 8,
      ∀ y ∈ projectedGlobalMap L Z (zeroSlimTags L Z) '' slimCoreSet L 8,
        dist y x ≤ L' * max (sg * ρ (select y)) (sg * ρ (select x)) →
        sg * ρ (select x) / (5 / 3) ≤ sg * ρ (select y) ∧
          sg * ρ (select y) ≤ (5 / 3) * (sg * ρ (select x)) := by
  intro x hx y hy hd
  have hx' := hselect x hx
  have hy' := hselect y hy
  refine selected_radius_ratio hsg ((slim_marker_scale_on_projected_cloud L Z hΔ hΛ hsmall).2.2.2 sg L'
    hsg hL' hLsg (select x) (select y) (by rw [hx']; exact hx) (by rw [hy']; exact hy) ?_)
  rw [hx', hy']
  exact hd

local instance LocalChartFamilyWithEdgeFamilyOn.instMetricSpaceNBoundaryMarkerCloudRadius
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance LocalChartFamilyWithEdgeFamilyOn.instChartedSpaceNBoundaryMarkerCloudRadius
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance LocalChartFamilyWithEdgeFamilyOn.instMetricSpaceCBoundaryMarkerCloudRadius
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

end DifferentialGeometry.Geometry.Collapse
