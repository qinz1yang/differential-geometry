module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageClouds
public import DifferentialGeometry.Geometry.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedStageData
public import DifferentialGeometry.Geometry.Metric.LipschitzScale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

variable [Fintype κ] [DecidableEq κ] [∀ i, FiniteDimensional ℝ (V i)]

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

theorem ratio_bounds_of_cutoff_ne_zero (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (a : MarkerIndex L) (p : X)
    (hp : markerCutoff L a p ≠ 0) :
    3 * ρ (markerCentre L a) / 4 ≤ ρ p ∧ ρ p ≤ 5 * ρ (markerCentre L a) / 4 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hball := mem_marker_ball_of_markerCutoff_ne_zero L hΔ0 a p hp
  rw [mem_ball] at hball
  have hD : markerDomain L a ≤ 1000000 * Δ := by
    rcases a with j | j | j
    · change (200 : ℝ) ≤ 1000000 * Δ
      linarith only [hΔ]
    · exact le_rfl
    · change 100 * Δ ≤ 1000000 * Δ
      exact mul_le_mul_of_nonneg_right (by norm_num) hΔ0.le
  have hc0 := hρ (markerCentre L a)
  have hd : dist p (markerCentre L a) ≤
      1000000 * Δ * ρ (markerCentre L a) :=
    hball.le.trans (mul_le_mul_of_nonneg_right hD hc0.le)
  have hD0 : 0 ≤ 1000000 * Δ := mul_nonneg (by norm_num) hΔ0.le
  have hΛD : ((Real.toNNReal Λ : NNReal) : ℝ) * (1000000 * Δ) ≤ 1 / 4 := by
    rw [Real.coe_toNNReal _ hΛ]
    exact hsmall
  have h := DifferentialGeometry.Geometry.Metric.ratio_bounds_of_lipschitz_of_dist_le
    hρ L.lipschitz_scale hD0 hΛD (c := markerCentre L a) (x := p) hd
  constructor
  · simpa only [div_mul_eq_mul_div] using h.1
  · simpa only [div_mul_eq_mul_div] using h.2

theorem cloud_preimage_ratio (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (st : Fin 3)
    (sel : BlockSpace (fun _ : BlockTag L Z => ℝ²) → X)
    (hsel : ∀ x ∈ stageCloudEnlarged L Z st, projectedGlobalMap L Z (stageTags L Z st)
        (sel x) = x) :
    ∀ x ∈ stageCloud L Z st, ∀ q, (stageTarget L Z st).starProjection (globalBlockMap L
        Z q) = x →
      3 / 5 * ρ q ≤ ρ (sel x) := by
  have hΔ0 : 0 ≤ Δ := zero_le_one.trans hΔ
  intro x hx q hq
  rw [stage_target_star_projection_global_map] at hq
  have hxe := cloud_subset_enlarged L Z hΔ0 st hx
  have hsx := hsel x hxe
  fin_cases st
  · have huniv := projectedGlobalMap_univ L Z
    have hq' : globalBlockMap L Z q = x := by
      rw [← huniv]
      exact hq
    have hs' : globalBlockMap L Z (sel x) = x := by
      rw [← huniv]
      exact hsx
    have hr := (first_cloud_scale_control L Z (L' := 0) (sg := 1) zero_le_one
      (by norm_num only)).1
    have h1 := hr q
    have h2 := hr (sel x)
    rw [hq'] at h1
    rw [hs'] at h2
    have heq : ρ q = ρ (sel x) := by
      simpa only [one_mul] using h1.symm.trans h2
    rw [← heq]
    linarith only [hρ q]
  · have hx8 : x ∈ projectedGlobalMap L Z (zeroSlimEdgeTags L Z) '' edgeCoreSet L 8 := hxe
    have hmc := (edge_marker_scale_on_projected_cloud L Z hΔ hΛ hsmall).2.2.2 0 0 le_rfl le_rfl
      (by norm_num only)
      q (sel x) (by rw [show projectedGlobalMap L Z (zeroSlimEdgeTags L Z) q = x from hq]; exact hx8)
      (by rw [show projectedGlobalMap L Z (zeroSlimEdgeTags L Z) (sel x) = x from hsx]; exact hx8)
      (by
        rw [show projectedGlobalMap L Z (zeroSlimEdgeTags L Z) q = x from hq,
          show projectedGlobalMap L Z (zeroSlimEdgeTags L Z) (sel x) = x from hsx, dist_self,
          zero_mul])
    exact hmc.1
  · have hx8 : x ∈ projectedGlobalMap L Z (zeroSlimTags L Z) '' slimCoreSet L 8 := hxe
    have hmc := (slim_marker_scale_on_projected_cloud L Z hΔ hΛ hsmall).2.2.2 0 0 le_rfl le_rfl
      (by norm_num only)
      q (sel x) (by rw [show projectedGlobalMap L Z (zeroSlimTags L Z) q = x from hq]; exact hx8)
      (by rw [show projectedGlobalMap L Z (zeroSlimTags L Z) (sel x) = x from hsx]; exact hx8)
      (by
        rw [show projectedGlobalMap L Z (zeroSlimTags L Z) q = x from hq,
          show projectedGlobalMap L Z (zeroSlimTags L Z) (sel x) = x from hsx, dist_self,
          zero_mul])
    exact hmc.1

end DifferentialGeometry.Geometry.Collapse
