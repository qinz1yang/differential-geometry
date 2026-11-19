module

public import DifferentialGeometry.Geometry.Fibration.StageChainFourPieceCover
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRatio
public import DifferentialGeometry.Geometry.Fibration.ZeroBallExclusion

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem eventually_edge_compact_domain_of_zero_excluded {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000) (hΛ₀ : 0 < Λ₀) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧ ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (Y : ℕ → Type) [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E3 (Y i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (Y i)] [∀ i, CompactSpace (Y i)]
        (gY : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (Y i))
        (hmY : ∀ i a b, riemannianEDistOf (gY i) a b = ENNReal.ofReal (dist a b)),
      ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
      (∀ i (p : Y i), ENNReal.ofReal (α i * firstVolumeScale (gY i) p (α i)⁻¹) ≤
        curvatureRadius (gY i) p) →
      ∀ᶠ i in atTop, ∀ (ρY : Y i → ℝ) (hρY : ∀ y, 0 < ρY y),
        (∀ p, firstVolumeScale (gY i) p w / 2 ≤ ρY p ∧
          ρY p ≤ 2 * firstVolumeScale (gY i) p (w / (2 * (1 + 2 * Λ₀⁻¹) ^ 3))) →
        ∀ (Λ : ℝ) (βY : ℕ → ℝ) (σs : ℝ) (K : ℕ)
          (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
          (oM : ManifoldOrientation 𝓘(ℝ, E3) (Y i) 3),
        βY 3 ≤ threeSplittingExclusionThreshold.{0, 0} → βY 2 < 1 / 1000000 →
        b < 1 / 1000000 → b ≤ η₀ → s < 1 / 1000000 → βY 1 ≤ η₀ → Lc ≤ Lmax →
        μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 10 ^ 12 → μ * Δ < 1 / 10 ^ 4 →
        εr < 1 / 2 → e ≤ 1 / 1000 →
        ∀ P : LocalChartFamilyWithZeroSublevelTypes (Y i) (gY i) (hmY i) ρY hρY Λ βY Δ σs K σc μ b s b' s' ε γc
          βc Lmax τ γ δ εr e T V vs ζ Λz oM,
        ∀ (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ)
          (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
          (Z Sl M₁ M₂ : Set (Y i)),
          Z = ⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E →
          M₁ = (interior Z)ᶜ → M₂ = M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Sl : Set M₁) →
          (∀ q ∈ M₂, ∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρY k →
            10 * Δ ≤ |(P.slim.centre k hk).coord q|) →
          M₂ ∩ ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
                Ĉ.toChain.finalBase 1 ∧
              ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
                9 / 10 * ρY k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
                    P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                    (.inr (.inr (.inl k)))
                    ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
                      P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
                ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                    P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
                    ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
                      P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
                  4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
                    P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                    (.inr (.inr (.inl k)))
                    ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
                      P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
            ({p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪
              {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
                P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) =
            M₂ ∩ ({p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪
              {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
                P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
            {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
                ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
                4 * Δ * ρY k.1} ∧
          IsCompact (M₂ ∩ ({p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪
            {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
            {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
                ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
                4 * Δ * ρY k.1}) ∧
          IsCompact ((fun x => (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ''
            (M₂ ∩ ({p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪
            {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
            {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
                ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
                4 * Δ * ρY k.1})) := by
  have hΔ2 : 2 ≤ Δ := (by norm_num : (2 : ℝ) ≤ 100).trans hΔ
  obtain ⟨Lc, η₀, hLc, hη₀, w₁, hw₁, ht1⟩ := eventually_replacementEdgeMarker hΔ hβ₂ hβ₂1 hΛ₀
  obtain ⟨Lc', η₀', hLc', hη₀', w₂, hw₂, ht2⟩ := eventually_replacementRegion_compact hΔ hβ₂ hβ₂1 hΛ₀
  refine ⟨max Lc Lc', min η₀ η₀', lt_max_of_lt_left hLc, lt_min hη₀ hη₀', min w₁ w₂,
    lt_min hw₁ hw₂, ?_⟩
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  refine ((ht1 w hw (lt_of_lt_of_le hww (min_le_left _ _)) hwc Y gY hmY α hα hstand).and
    (ht2 w hw (lt_of_lt_of_le hww (min_le_right _ _)) hwc Y gY hmY α hα hstand)).mono ?_
  rintro n ⟨hn1, hn2⟩
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ hεr he P Kj Ξ Γ S eg c cw Ĉ Z Sl M₁ M₂ hZ hM₁ hM₂ hS
  obtain ⟨hM₂c, hZ'⟩ := Ĉ.relative_removal_zero_far (Z := Z) (Sl := Sl) (M₁ := M₁) (M₂ := M₂)
    hεr he hZ hM₁ hM₂
  have hK := hn2 ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3
    hβ2 hb (le_trans hbη (min_le_right _ _)) hs (le_trans hβ1 (min_le_right _ _))
    (le_trans (le_max_right _ _) hLmax) hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw Ĉ M₂ hM₂c hZ' hS
  refine ⟨Ĉ.toChain.edgePiece_eq_witnessed hΔ2 M₂ (fun x hxM hxV i hxi hηx htx => ?_), hK,
    hK.image ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
      1).starProjection.continuous.comp Ĉ.toChain.stage_smooth.2.2.continuous)⟩
  obtain ⟨k, -, -, -, hvk, -, h4, -⟩ := hn1 ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz oM hβ3 hβ2 hb (le_trans hbη (min_le_left _ _)) hs
    (le_trans hβ1 (min_le_left _ _)) (le_trans (le_max_left _ _) hLmax) hμ hτ hσc hμΔ P Kj Ξ Γ S
    eg c cw Ĉ i.1 ((Set.Finite.mem_toFinset _).mp i.2) x hxi hηx htx (hZ' x hxM) (hS x hxM)
  exact ⟨k, hvk, hvk ▸ h4⟩

theorem eventually_four_piece_cover_of_zero_domain_union {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000) (hΛ₀ : 0 < Λ₀) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧ ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (Y : ℕ → Type) [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E3 (Y i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (Y i)] [∀ i, CompactSpace (Y i)]
        (gY : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (Y i))
        (hmY : ∀ i a b, riemannianEDistOf (gY i) a b = ENNReal.ofReal (dist a b)),
      ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
      (∀ i (p : Y i), ENNReal.ofReal (α i * firstVolumeScale (gY i) p (α i)⁻¹) ≤
        curvatureRadius (gY i) p) →
      ∀ᶠ i in atTop, ∀ (ρY : Y i → ℝ) (hρY : ∀ y, 0 < ρY y),
        (∀ p, firstVolumeScale (gY i) p w / 2 ≤ ρY p ∧
          ρY p ≤ 2 * firstVolumeScale (gY i) p (w / (2 * (1 + 2 * Λ₀⁻¹) ^ 3))) →
        ∀ (Λ : ℝ) (βY : ℕ → ℝ) (σs : ℝ) (K : ℕ)
          (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
          (oM : ManifoldOrientation 𝓘(ℝ, E3) (Y i) 3),
        βY 3 ≤ threeSplittingExclusionThreshold.{0, 0} → βY 2 < 1 / 1000000 →
        b < 1 / 1000000 → b ≤ η₀ → s < 1 / 1000000 → βY 1 ≤ η₀ → Lc ≤ Lmax →
        μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 10 ^ 12 → μ * Δ < 1 / 10 ^ 4 →
        εr < 1 / 2 → e ≤ 1 / 1000 →
        ∀ P : LocalChartFamilyWithZeroSublevelTypes (Y i) (gY i) (hmY i) ρY hρY Λ βY Δ σs K σc μ b s b' s' ε γc
          βc Lmax τ γ δ εr e T V vs ζ Λz oM,
        ∀ (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ)
          (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
          (Z Sl M₁ M₂ A M₃ : Set (Y i)),
          Z = ⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E → M₁ = (interior Z)ᶜ →
          M₂ = M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' Sl : Set M₁) →
          A = M₂ ∩ ({p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪
            {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
            {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
                ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
                4 * Δ * ρY k.1} →
          M₃ = M₂ \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) →
          Sl ⊆ (interior Z)ᶜ → closure (interior Sl) = Sl →
          Sl ∩ frontier (interior Z)ᶜ ⊆
            Subtype.val '' interior (Subtype.val ⁻¹' Sl : Set ↥(interior Z)ᶜ) →
          (∀ q ∈ M₂, ∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρY k →
            10 * Δ ≤ |(P.slim.centre k hk).coord q|) →
          IsCompact A ∧ IsCompact M₃ ∧ M₂ = A ∪ M₃ ∧
            A ∩ M₃ = A \ Subtype.val '' interior (Subtype.val ⁻¹' A : Set M₂) ∧
            Z ∪ Sl ∪ A ∪ M₃ = univ ∧
            Disjoint (interior Z) (interior Sl) ∧ Disjoint (interior Z) (interior A) ∧
            Disjoint (interior Z) (interior M₃) ∧ Disjoint (interior Sl) (interior A) ∧
            Disjoint (interior Sl) (interior M₃) ∧ Disjoint (interior A) (interior M₃) := by
  obtain ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, htail⟩ := eventually_four_piece_cover hΔ hβ₂ hβ₂1 hΛ₀
  refine ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  refine (htail w hw hww hwc Y gY hmY α hα hstand).mono ?_
  intro n hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb hbη hs hβ1
    hLmax hμ hτ hσc hμΔ hεr he P Kj Ξ Γ S eg c cw Ĉ Z Sl M₁ M₂ A M₃ hZ hM₁ hM₂ hA hM₃ hSM hreg hcollar hS
  exact hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw Ĉ Z Sl M₁ M₂ A M₃ hM₁ hM₂ hA hM₃ hSM hreg
    hcollar (Ĉ.relative_removal_zero_far hεr he hZ hM₁ hM₂).2 hS

end DifferentialGeometry.Geometry.Collapse
