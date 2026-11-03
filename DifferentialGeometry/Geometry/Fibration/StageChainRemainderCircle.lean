module

public import DifferentialGeometry.Geometry.Fibration.StageChainCircleCover
public import DifferentialGeometry.Geometry.Fibration.ZeroBallExclusion

@[expose] public section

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

theorem not_mem_zero_stratum_of_mem_remainder
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) {q : X}
    (hq : q ∈ (interior (⋃ k : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ) :
    q ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0 := by
  intro h0
  obtain ⟨⟨-, -, -, -, -, -, he, -⟩, -, -, -, -, -, -, -, -⟩ := Ĉ.toChain
  have hcov := P.zero.covers_stratum h0
  simp only [mem_iUnion] at hcov
  obtain ⟨z, hz, hqz⟩ := hcov
  have hqz' : dist q z < (P.zero.zero z hz).radius / 10 := hqz
  have hfar := Ĉ.zero_far_of_mem hεr hq z hz
  have hR := (P.zero.zero z hz).radius_pos
  have h1 : (P.zero.zero z hz).radius / 10 ≤ (381 / 1000 - e) * (P.zero.zero z hz).radius := by
    have : (1 : ℝ) / 10 ≤ 381 / 1000 - e := by linarith
    nlinarith
  linarith

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

theorem remainder_subset_X₁ {cadj : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 3 / 4) {M₂ A : Set X}
    (hzero : ∀ x ∈ M₂, x ∉ scaledSplittingStratum.{0, 0} ρ hρ β 0)
    (hS : ∀ x ∈ M₂, ∀ k (hk : k ∈ P.slim.centres), dist x k < 9 * Δ * ρ k →
      10 * Δ ≤ |(P.slim.centre k hk).coord x|)
    (hA : M₂ ∩ ({x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily
        P.zero (C.toChain.E x)) / C.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartFamily.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl k))) (C.toChain.E x)‖ < 4 * Δ * ρ k.1}) ⊆ A) :
    M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) ⊆
      {x | (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x) ∈
        C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} := by
  obtain ⟨-, hΔ1, -, -, -, -, -, -, hσs0, hσs1, -⟩ := C.toChain.std
  rintro x ⟨hxM, hxA⟩
  rcases C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior hσc x with h0 | ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩ | hint
  · exact absurd h0 (hzero x hxM)
  · exact C.circle_ball_mem_X₁ hγ hγ1 ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ hx
  · exfalso
    have hrj := hρ j
    have hd : dist x j < 2 * (Δ * ρ j) := mem_ball.mp hx
    have hlip := (P.slim.centre j hj).abs_coord_sub_le hσs0 x j
    rw [(P.slim.centre j hj).coord_self, sub_zero] at hlip
    have h2 : (ρ j)⁻¹ * dist x j < 2 * Δ := by
      rw [inv_mul_lt_iff₀ hrj]
      linarith
    have h3 : (1 + σs) * (ρ j)⁻¹ * dist x j < 10 * Δ := by
      have h4 : (1 + σs) * ((ρ j)⁻¹ * dist x j) ≤ (1 + σs) * (2 * Δ) :=
        mul_le_mul_of_nonneg_left h2.le (by linarith)
      nlinarith
    have hfar := hS x hxM j hj (by nlinarith)
    linarith
  · exfalso
    apply hxA
    rw [DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff]
    refine ⟨hxM, _, isOpen_interior, hint, ?_⟩
    rintro y ⟨hy, hyM⟩
    exact hA ⟨hyM, interior_subset hy⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
