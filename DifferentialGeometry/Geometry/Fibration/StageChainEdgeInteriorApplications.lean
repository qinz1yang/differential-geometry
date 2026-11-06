module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeInterior
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeMarkerConvention
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainIsotopy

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem interior_edgeBase_eq
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    interior ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) =
    {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
        P.toLocalChartAtlas.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
          4 * Δ * ρ k.1} :=
  Ĉ.interior_edgeBase_eq hΔ hc hϑ hε0 hε hγc hγc1 hβc1

theorem edgeBase_ge_eq
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) :
    {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) =
    {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) :=
  Ĉ.edgeBase_ge_eq hΔ

theorem smaller_set_interior
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (k : P.toLocalChartAtlas.edge.finite_centres.toFinset) {x : X}
    (hball : x ∈ ball k.1 (100 * Δ * ρ k.1)) (hη : |P.edge.coord k.1 x| ≤ 35 / 10 * Δ)
    (ht : P.edge.smoothing x / ρ x ≤ 35 / 10 * Δ) :
    x ∈ interior ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) :=
  Ĉ.smallerSet_subset_interior_edgeBase k hball hη ht

omit [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] in
private theorem mem_relInterior_iff_of_interior_eq_fdc03
    {A B C : Set X} {x : X} (hx : x ∈ interior A) (hBC : interior B = C) :
    (x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (A ∩ B) : Set A) ↔ x ∈ C) := by
  exact (mem_relInterior_iff_of_mem_interior hx).trans
    (Iff.of_eq (congrArg (fun U : Set X => x ∈ U) hBC))

theorem relative_removal
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    {Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw}
    (hΔ : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (Sl : Set X) {x : X}
    (hx : x ∈ interior ((interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Sl : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ : Set X)))) :
    (x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (((interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Sl : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ : Set X))) ∩
        ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})))
        : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Sl : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ : Set X)) : Set X)) ↔
      x ∈ {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero (Ĉ.toChain.E x)) /
          Ĉ.toChain.scale x < 4 * Δ} ∩
        {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
            4 * Δ * ρ k.1}) := by
  exact mem_relInterior_iff_of_interior_eq_fdc03 hx
    (interior_edgeBase_eq (P := P) Ĉ hΔ hc hϑ hε0 hε hγc hγc1 hβc1)

end DifferentialGeometry.Geometry.Collapse
