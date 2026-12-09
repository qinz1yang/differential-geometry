module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSaturationOnDomains
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRimStructure
public import DifferentialGeometry.Topology.Compactness.RelativeFrontier
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimLocalTriviality
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCircleBundleBase

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

section
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

theorem remainder_saturated {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A4 : SmoothStageBasis Ĉ.toChain) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (hεr : εr < 1 / 2) (hσc : σc ≤ 1 / 2) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 3 / 4) (hΔ2 : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain Ĉ.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ Ĉ.slimC3)
    (hKs : Ĉ.toChain.slimSlabImage ∪ Ĉ.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
      Ĉ.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimC3 : Set Ĉ.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs) ∩
          Ĉ.slimFacePoints)) :
    ∀ (Z M₁ M₂ A M₃ : Set X),
      Z = ⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E → M₁ = (interior Z)ᶜ →
      M₂ = M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimPiece K₃.carrier :
        Set M₁) →
      A = M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪
        {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
            (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
        {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
            ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
            4 * Δ * ρ k.1} →
      M₃ = M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) →
      M₃ = (fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x)) ⁻¹'
        ((fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x)) '' M₃) ∩
        {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x) ∈
          Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas} ∧
      (fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 0).starProjection (Ĉ.toChain.E x)) '' M₃ ⊆
        Ĉ.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas := by
  intro Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃
  have hM₂c : M₂ = Ĉ.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier := by
    rw [hM₂, hM₁, hZ]
    rfl
  refine Ĉ.saturation_given A4 hεr hσc hγ hγ1 hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 K₃ D₃ hD
    hKs hKF hDreg hdD Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃ ?_
  intro p hp hpX p' hp'
  subst hM₂c
  have hpd : p ∈ Ĉ.circleDomain := Ĉ.mem_circleDomain_of_projection_mem_base_and_circleRatio hpX.1 hpX.2
  have hp'd : p' ∈ Ĉ.circleDomain :=
    Ĉ.mem_circleDomain_of_projection_mem_base_and_circleRatio (by rw [hp']; exact hpX.1) (by rw [hp']; exact hpX.2)
  exact Ĉ.circle_fibre_saturation hβ hd hεr K₃ D₃ hD hKs hKF hDreg hdD ⟨p, hpd⟩ ⟨p', hp'd⟩
    (Subtype.ext (Subtype.ext hp')) hp

theorem remainder_compact_given {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2)
    (K₃ D₃ : SmoothCompactOneDomain Ĉ.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ Ĉ.slimC3)
    (hKs : Ĉ.toChain.slimSlabImage ∪ Ĉ.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set Ĉ.slimBs))
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set Ĉ.slimBs))) :
    ∀ (Z M₁ M₂ A M₃ : Set X),
        Z = ⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E → M₁ = (interior Z)ᶜ →
        M₂ = M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Ĉ.slimPiece K₃.carrier :
          Set M₁) →
        A = M₂ ∩ ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪
          {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
            P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
              (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
          {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
              ρ k.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
              4 * Δ * ρ k.1} →
        M₃ = M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) →
        IsCompact M₂ ∧ IsCompact M₃ ∧
          (IsCompact A → M₂ = A ∪ M₃ ∧
            A ∩ M₃ = Subtype.val '' frontier (Subtype.val ⁻¹' A : Set M₂)) := by
  obtain ⟨-, -, -, -, -, -, h05⟩ := Ĉ.slimPiece_spec hεr K₃.isCompact_carrier
    K₃.subset_base (subset_union_right.trans hKs) (by rw [← hD]; exact hDreg)
  intro Z M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃
  have hc₂ : IsCompact M₂ := by
    subst hZ hM₁ hM₂
    exact h05.1
  have hc₃ : IsCompact M₃ := by
    rw [hM₃]
    exact DifferentialGeometry.Topology.is_compact_diff_image_interior hc₂
  refine ⟨hc₂, hc₃, fun hAc => ?_⟩
  have hAM : A ⊆ M₂ := by
    rw [hA]
    exact fun x hx => hx.1.1
  obtain ⟨-, hUnion, hFrontier⟩ :=
    DifferentialGeometry.Topology.is_compact_diff_rel_interior hc₂
      (hAc.isClosed.preimage continuous_subtype_val) hAM
  refine ⟨?_, ?_⟩
  · rwa [hM₃]
  · rwa [hM₃]

end StageChainWithAdjustmentBound
end

section
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_isotopy (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    ∃ (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) S)
      (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) ∞ S)
      (ι₀ ι₁ : S → X),
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) 𝓘(ℝ, E3) ∞ ι₀ ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ²) → ℝ) 𝓘(ℝ, E3) ∞ ι₁ ∧
      range ι₀ = {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
        cgpCoord P.toLocalChartFamily P.zero (.inl i) p = (ρ i.1)⁻¹ •
          blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w} ∧
      range ι₁ = (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
  obtain ⟨ha, heq, -, -⟩ := C.circle_whole_fibre hc hβ hd w hW i hm hr
  rw [heq]
  exact C.toChain.circle_level_pair hc hβ hd i ha

theorem slim_isotopy (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 2)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w)
    (hr : ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
      4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w) :
    ∃ (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) S)
      (_ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) ∞ S)
      (ι₀ ι₁ : S → X),
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ∞ ι₀ ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ∞ ι₁ ∧
      range ι₀ = {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
        (P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p =
          EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inr (.inl i)) w)} ∧
      range ι₁ = (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (C.toChain.E p)) ⁻¹' {w} := by
  obtain ⟨ha, heq, -, -⟩ := C.slim_whole_fibre_axis hc w hW i hm hr
  rw [heq]
  exact C.toChain.slim_level_pair hc i ha

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

end StageChainWithAdjustmentBound
end

section
local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithAdjustmentBound

theorem circle_bundle {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    let A : SmoothStageBasis C.toChain := C.toStageChainWithPlanes.bases.toSmoothStageBasis
    type_of% (C.circleProj_contMDiff A) ∧
      type_of% (C.circleProj_mfderiv_surjective A hβ hd) ∧
      IsProperMap C.circleProj ∧ Surjective C.circleProj ∧
      type_of% (C.circleProj_trivial A hβ hd) := by
  intro A
  exact ⟨C.circleProj_contMDiff A, C.circleProj_mfderiv_surjective A hβ hd,
    C.circleProj_isProper, C.circleProj_surjective, C.circleProj_trivial A hβ hd⟩

end StageChainWithAdjustmentBound
end


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

theorem circle_remainder_row {cadj : ℝ}
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (C.edgeCarrier K₃ ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    type_of% (C.circle_row hβ hd) ∧
    type_of% (StageChainWithAdjustmentBound.circle_bundle P C hβ hd) ∧
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      type_of% (C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_chart_map C.c_two_lt hβ hd i) ∧
      type_of% (C.toChain.circle_local_trivial C.c_two_lt hβ hd i)) ∧
    (∀ w (hW : w ∈ C.toChain.finalBase 0)
      (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
      (hm : 9 / 10 * ρ i.1 < blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w)
      (hr : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w),
      type_of% (C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr)) ∧
    (type_of% C.toStageChainWithPlanes.isOpen_edgeCandidate ∧
      type_of% (C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior
        (hσc.trans (by norm_num))) ∧
      ∀ p p' (h : C.toChain.E p = C.toChain.E p'), type_of% (C.toChain.fibre_constancy h)) ∧
    type_of% (C.remainder_saturated A hβ hd hεr (hσc.trans (by norm_num)) hγ hγ1 hΔ2 hc hϑ
      hε0 hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD) ∧
    type_of% (C.remainder_compact_given hεr K₃ D₃ hD hKs hDreg) ∧
    type_of% (C.rim_at_height_eq_whole_circle_fibre hβ hd) ∧
    type_of% (C.edge_rim_and_corner_properties A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD
      hKs hKF hDreg hdD hcpt) :=
  ⟨C.circle_row hβ hd, StageChainWithAdjustmentBound.circle_bundle P C hβ hd,
    fun i => ⟨C.toStageChainWithPlanes.circle_piece C.c_two_lt hβ hd i,
      C.toChain.circle_chart_map C.c_two_lt hβ hd i,
      C.toChain.circle_local_trivial C.c_two_lt hβ hd i⟩,
    fun w hW i hm hr => C.toStageChainWithPlanes.circle_isotopy C.c_two_lt hβ hd w hW i hm hr,
    ⟨C.toStageChainWithPlanes.isOpen_edgeCandidate,
      C.toStageChainWithPlanes.coverage_by_zero_circle_slim_or_interior (hσc.trans (by norm_num)),
      fun _ _ h => C.toChain.fibre_constancy h⟩,
    C.remainder_saturated A hβ hd hεr (hσc.trans (by norm_num)) hγ hγ1 hΔ2 hc hϑ hε0 hε
      hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD,
    C.remainder_compact_given hεr K₃ D₃ hD hKs hDreg,
    C.rim_at_height_eq_whole_circle_fibre hβ hd,
    C.edge_rim_and_corner_properties A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 K₃ D₃ hD hKs hKF
      hDreg hdD hcpt⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
