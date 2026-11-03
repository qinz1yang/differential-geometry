module

public import DifferentialGeometry.Geometry.Fibration.StageChainEReplacementApplications
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBase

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem eventually_edgePoint_mem_scaledSplittingStratum_and_not_slim {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000) (hΛ₀ : 0 < Λ₀) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧ ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (Y : ℕ → Type) [mY : ∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E3 (Y i)]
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
        ∀ P : LocalChartFamilyWithZeroSublevelTypes (Y i) (gY i) (hmY i) ρY hρY Λ βY Δ σs K σc μ b s b' s' ε γc
          βc Lmax τ γ δ εr e T V vs ζ Λz oM,
        ∀ (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ)
          (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw),
        ∀ j ∈ P.edge.centres, ∀ q : Y i, q ∈ ball j (100 * Δ * ρY j) →
          |P.edge.coord j q| ≤ 401 / 100 * Δ → P.edge.smoothing q / ρY q ≤ 401 / 100 * Δ →
          (∀ z (hz : z ∈ P.zero.centres), 38 / 100 * (P.zero.zero z hz).radius ≤ dist q z) →
          (∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρY k →
            10 * Δ ≤ |(P.slim.centre k hk).coord q|) →
          j ∈ scaledSplittingStratum.{0, 0} ρY hρY βY 1 ∧
          ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
            Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
            Nonempty (@KleinerLottApprox (Y i) (WithLp 2 (ℝ × Z))
              ((mY i).rescale (ρY j)⁻¹ (inv_pos.mpr (hρY j))) _ j (WithLp.toLp 2 ((0 : ℝ), z))
                (βY 1))) ∧
          ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            k.1 ∈ egpEdgeList P.toLocalChartFamily j ∧
            |P.edge.coord k.1 q| < 2 * Δ ∧ P.edge.cutoff k.1 q = 1 ∧
            blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
                ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  1).starProjection (Ĉ.toChain.E q)) = ρY k.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
                ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  1).starProjection (Ĉ.toChain.E q))‖ / ρY k.1 < 3 * Δ ∧
            (gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                1).starProjection (Ĉ.toChain.E q) ∈ Ĉ.toChain.finalBase 1 ∧
            9 / 10 * ρY k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
                P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                (.inr (.inr (.inl k)))
                ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  1).starProjection (Ĉ.toChain.E q)) ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
                ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  1).starProjection (Ĉ.toChain.E q))‖ <
              4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
                ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                  1).starProjection (Ĉ.toChain.E q)) := by
  have hbase := eventually_edge_centre_mem_stratum_and_not_slim hΔ hβ₂ hβ₂1 hΛ₀
  obtain ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, htail⟩ := hbase
  refine ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc Y mY _ _ _ gY hmY α hα hstand
  filter_upwards [htail w hw hww hwc Y gY hmY α hα hstand] with n hn
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw Ĉ j hj q hq hηq htq hZ hS
  have hstd := by
    cases Ĉ.toChain with
    | mk hstd _ _ _ _ _ _ _ _ => exact hstd
  have hΛ : 0 ≤ Λ := hstd.1
  have hLΛ : 1000000 * Δ * Λ < 1 / 100000 := hstd.2.2.2.2.1
  have hT : 1600 * (1000000 * Δ) ≤ T := hstd.2.2.2.2.2.2.2.1
  have hσs : 0 ≤ σs := hstd.2.2.2.2.2.2.2.2.1
  have hσs1 : σs ≤ 1 / 100 := hstd.2.2.2.2.2.2.2.2.2.1
  have hT' : 1000 * Δ ≤ T := by linarith only [hT, hΔ]
  have H := hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb hbη hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hT' hσs hσs1
    P j hj q hq hηq htq hZ hS
  refine ⟨H.1, H.2.1, ?_⟩
  have H2 := H.2.2
  clear H hn hstand hwin
  obtain ⟨k, hk, hlist, hqk, hηk, hζ⟩ := H2
  let kk : P.toLocalChartAtlas.edge.finite_centres.toFinset := ⟨k, (Set.Finite.mem_toFinset _).mpr hk⟩
  exact ⟨kk, hlist, hηk, hζ, Ĉ.base_clauses hΔ kk hζ hqk hηk htq⟩

private theorem fdc02_compact_pointwise_image {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {A : Set X} {f : X → Z} {Q : X → Prop}
    (hA : IsCompact A) (hf : Continuous f) (hQ : ∀ x ∈ A, Q x) :
    IsCompact A ∧ (∀ x ∈ A, Q x) ∧ IsCompact (f '' A) :=
  ⟨hA, hQ, hA.image hf⟩

theorem eventually_edgePiece_compact_and_projection_image_compact {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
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
        ∀ P : LocalChartFamilyWithZeroSublevelTypes (Y i) (gY i) (hmY i) ρY hρY Λ βY Δ σs K σc μ b s b' s' ε γc
          βc Lmax τ γ δ εr e T V vs ζ Λz oM,
        ∀ (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ)
          (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
          (M₂ : Set (Y i)), IsClosed M₂ →
          (∀ q ∈ M₂, ∀ z (hz : z ∈ P.zero.centres), 38 / 100 * (P.zero.zero z hz).radius ≤
            dist q z) →
          (∀ q ∈ M₂, ∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρY k →
            10 * Δ ≤ |(P.slim.centre k hk).coord q|) →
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
          (∀ x ∈ M₂ ∩ ({p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪
            {p | 0 < Ĉ.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∩
            {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) =
                ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
                4 * Δ * ρY k.1},
            (gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                1).starProjection (Ĉ.toChain.E x) ∈ Ĉ.toChain.finalBase 1 ∧
            ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              9 / 10 * ρY k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
                  P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                  (.inr (.inr (.inl k)))
                  ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                    1).starProjection (Ĉ.toChain.E x)) ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
                  ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                    1).starProjection (Ĉ.toChain.E x))‖ <
                4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
                  P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                  (.inr (.inr (.inl k)))
                  ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
                    1).starProjection (Ĉ.toChain.E x))) ∧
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
  have hbase := eventually_replacementRegion_compact hΔ hβ₂ hβ₂1 hΛ₀
  obtain ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, htail⟩ := hbase
  refine ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  refine (htail w hw hww hwc Y gY hmY α hα hstand).mono ?_
  intro n hn
  clear htail hstand hα
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw Ĉ M₂ hM₂ hZ hS
  specialize hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2
    hb hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw Ĉ M₂ hM₂ hZ hS
  clear hwin hM₂ hZ hS hβ3 hβ2 hb hbη hs hβ1 hLmax hμ hτ hσc hμΔ
    hΔ hβ₂ hβ₂1 hΛ₀ hLc hη₀ hw₀ hw hww hwc
  clear Lc η₀ w₀ w α β₂ Λ₀
  refine fdc02_compact_pointwise_image hn
    ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero
      1).starProjection.continuous.comp Ĉ.toChain.stage_smooth.2.2.continuous) ?_
  clear hn
  exact fun x hx => hx.2.elim fun k hk =>
    let hbase := Ĉ.toChain.stageTwo_mem_base k hk.1 hk.2 hx.1.2
    ⟨hbase.1, k, hbase.2⟩

end DifferentialGeometry.Geometry.Collapse
