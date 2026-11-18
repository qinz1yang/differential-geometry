module

public import DifferentialGeometry.Geometry.Fibration.StageChainWithAdjustmentBound
public import DifferentialGeometry.Geometry.Fibration.CircleSlimRatioSets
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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem cutoff_and_coordinate_bounds_of_ratio_on_segment (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (i : RetainedMarkerIndex P.toLocalChartFamily) :
    ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      9 / 10 * ρ (cgpMarkerCentre P.toLocalChartFamily i) <
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p)‖ ≤
        4 * ℓ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero i)
          ((1 - t) • cgpGlobalMap P.toLocalChartFamily P.zero p + t • C.toChain.E p) →
      0 < cgpMarkerCutoff P.toLocalChartFamily i p ∧
        p ∈ ball (cgpMarkerCentre P.toLocalChartFamily i)
          (cgpMarkerDomain P.toLocalChartFamily i * ρ (cgpMarkerCentre P.toLocalChartFamily i)) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (cgpMarkerTag P.toLocalChartFamily P.zero i) p‖ <
          401 / 100 * ℓ :=
  C.toChain.coordinate_lt_of_ratio_on_segment C.c_two_lt hℓ i

theorem circle_interface (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ p, (∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
        p ∈ ball i.1 (200 * ρ i.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2) →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈ W →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        W ∩ circleRatio P.toLocalChartAtlas) ∧
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        W ∩ circleRatio P.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100 ∧
        P.circle.cutoff i.1 p = 1) ∧
    IsProperMap ((W ∩ circleRatio P.toLocalChartAtlas).restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))) :=
  C.toChain.circle_interface C.c_two_lt W

theorem slim_interface (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (W : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ p, (∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
          7 / 2 * (10 ^ 5 * Δ)) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈ W →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
        W ∩ slimRatio P.toLocalChartAtlas) ∧
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
        W ∩ slimRatio P.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
          401 / 100 * (10 ^ 5 * Δ) ∧
        P.slim.cutoff i.1 p = 1) ∧
    IsProperMap ((W ∩ slimRatio P.toLocalChartAtlas).restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))) :=
  C.toChain.slim_interface C.c_two_lt W

end StageChainWithAdjustmentBound

theorem family {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (p : X) :
    (∀ j : P.circle.finite_centres.toFinset,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl j) (C.toChain.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          (C.toChain.E p)‖ ≤
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)
          (C.toChain.E p) →
      P.circle.cutoff j.1 p = 1) ∧
    (∀ j : P.slim.finite_centres.toFinset,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl j)) (C.toChain.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl j))
          (C.toChain.E p)‖ ≤
        4 * (10 ^ 5 * Δ) * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl j)) (C.toChain.E p) →
      P.slim.cutoff j.1 p = 1) ∧
    ∀ j : P.edge.finite_centres.toFinset,
      9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.toChain.E p) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.toChain.E p)‖ ≤
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inr (.inl j))) (C.toChain.E p) →
      |P.edge.coord j.1 p| < 401 / 100 * Δ :=
  circle_slim_edge_pointwise_bounds (P := P) C.toChain C.c_two_lt p

theorem family_interface {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (W₁ W₃ : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        W₁ ∩ circleRatio P.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 5 ∧ P.circle.cutoff i.1 p = 1) ∧
    (∀ p, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
        W₃ ∩ slimRatio P.toLocalChartAtlas →
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 5 * (10 ^ 5 * Δ) ∧
        P.slim.cutoff i.1 p = 1) ∧
    (∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) p,
      p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2 →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈ W₁ →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        W₁ ∩ circleRatio P.toLocalChartAtlas) ∧
    ∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset) p,
      p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 / 2 * (10 ^ 5 * Δ) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈ W₃ →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
        W₃ ∩ slimRatio P.toLocalChartAtlas :=
  circle_and_slim_ratio_membership (P := P) C.toChain C.c_two_lt W₁ W₃

end DifferentialGeometry.Geometry.Collapse
