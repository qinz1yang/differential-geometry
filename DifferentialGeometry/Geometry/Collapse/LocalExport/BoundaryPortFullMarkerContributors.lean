import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCloudPackets
import DifferentialGeometry.Geometry.Metric.FullMarkerContributors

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

section FD

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem dist_lt_of_fullMarker_and_meet (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    {I : Type*} (ι : I → CGPMarkerIndex_BAUGP L) (t : Finset (BlockTag L Z))
    (ht : ∀ i, cgpMarkerTag_BAUGP L Z (ι i) ∈ t) (core : I → Set X)
    (hcore : ∀ i, core i ⊆ ball (cgpMarkerCentre_BAUGP L (ι i))
      (cgpMarkerDomain_BAUGP L (ι i) * ρ (cgpMarkerCentre_BAUGP L (ι i))))
    (hplateau : ∀ i p, p ∈ core i → cgpMarkerCutoff_BAUGP L (ι i) p = 1) (cloud : Set X)
    (hcover : ∀ p ∈ cloud, ∃ i, p ∈ core i) {εc σ : ℝ} (hε : 0 < εc) (hσ : 0 ≤ σ)
    (hσε : σ ≤ εc / 10000) {px pu : X} (hpx : px ∈ cloud) (hpu : pu ∈ cloud) (i : I)
    (hfullx : cgpMarker_BAUGP L Z (ι i) (projectedGlobalMap L Z t px) = ρ (cgpMarkerCentre_BAUGP L (ι
        i)))
    (hmeet : (closedBall (projectedGlobalMap L Z t pu) (80 * εc⁻¹ * (σ * ρ pu)) ∩
      ball (projectedGlobalMap L Z t px) (8 * εc⁻¹ * (σ * ρ px))).Nonempty) :
    dist (projectedGlobalMap L Z t pu) (projectedGlobalMap L Z t px) < ρ (cgpMarkerCentre_BAUGP L (ι
        i)) / 50 := by
  obtain ⟨hs, hfull, -, -⟩ :=
    marker_scale_on_projected_cloud L Z hΔ hΛ hsmall ι t ht core hcore hplateau cloud hcover
  exact contributor_dist_lt_fiftieth_of_full_marker (P := cloud)
    (fun z => projectedGlobalMap L Z t z.1) (fun z => ρ z.1) (fun i => cgpMarker_BAUGP L Z (ι i))
    (fun i => ρ (cgpMarkerCentre_BAUGP L (ι i))) (fun _ => hρ _)
    (fun i => lipschitzWith_cgpMarker_BAUGP L Z (ι i)) (fun z => hfull _ ⟨z.1, z.2, rfl⟩)
    (fun i z hz => hs i z.1 hz) hε hσ hσε ⟨px, hpx⟩ ⟨pu, hpu⟩ i hfullx hmeet

theorem cgpProjMap_univ_GAF_BAUGP : projectedGlobalMap L Z Finset.univ = globalBlockMap L Z := by
  funext p
  refine PiLp.ext fun a => ?_
  simp only [projectedGlobalMap, blockRestrict_apply, Finset.mem_univ, ite_true]

theorem dist_block_le_dist_blockRestrict {t : Finset (BlockTag L Z)} {a : BlockTag L Z} (ha
    : a ∈ t)
    (p q : X) :
    dist (globalBlockMap L Z p a) (globalBlockMap L Z q a) ≤
      dist (projectedGlobalMap L Z t p) (projectedGlobalMap L Z t q) := by
  rw [← projectedGlobalMap_apply_of_mem L Z ha p, ← projectedGlobalMap_apply_of_mem L Z ha q]
  exact PiLp.dist_apply_le _ _ a

end FD

section Stages

theorem cutoff_eq_one_of_coord_le
    (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (j : L.circle.finite_centres.toFinset) {p : X} (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖blockCoord L Z (.inl j) p‖ ≤ 8) : L.circle.cutoff j.1 p = 1 := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have h := L.circle_cutoff_apply hj p
  simp only [mem_ball.mp hp, ↓reduceIte] at h
  rw [h]
  refine circleCutoffBump.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right]
  exact hη

end Stages

end DifferentialGeometry.Geometry.Collapse
