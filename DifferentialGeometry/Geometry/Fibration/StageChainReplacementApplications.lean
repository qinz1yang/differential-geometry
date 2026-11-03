module

public import DifferentialGeometry.Geometry.Fibration.ReplacementCentreDecisionApplications
public import DifferentialGeometry.Geometry.Fibration.StageChainReplacement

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

theorem eventually_exists_edge_replacement {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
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
          (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw),
        ∀ j ∈ P.edge.centres, ∀ q : Y i, q ∈ ball j (100 * Δ * ρY j) →
          |P.edge.coord j q| ≤ 401 / 100 * Δ → P.edge.smoothing q / ρY q ≤ 401 / 100 * Δ →
          (∀ z (hz : z ∈ P.zero.centres), 38 / 100 * (P.zero.zero z hz).radius ≤ dist q z) →
          (∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρY k →
            10 * Δ ≤ |(P.slim.centre k hk).coord q|) →
          ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            k.1 ∈ egpEdgeList P.toLocalChartFamily j ∧
            |P.edge.coord k.1 q| < 2 * Δ ∧ P.edge.cutoff k.1 q = 1 ∧
            |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q) - ρY k.1| <
              5 / 4 * c 2 * ρY k.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q)‖ <
              3 * Δ * ρY k.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q)‖ <
              4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q) := by
  obtain ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, htail⟩ := eventually_edge_centre_mem_stratum_and_not_slim hΔ hβ₂ hβ₂1 hΛ₀
  refine ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  filter_upwards [htail w hw hww hwc Y gY hmY α hα hstand] with n hn
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw C j hj q hq hηq htq hZ hS
  obtain ⟨hΛ, -, -, -, hLΛ, -, -, hT, hσs, hσs1, -⟩ := C.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.2
  have hT' : 1000 * Δ ≤ T := by nlinarith
  have h1 := hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3
    hβ2 hb hbη hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hT' hσs hσs1 P j hj q hq hηq htq hZ hS
  obtain ⟨-, -, k, hk, hlist, hqk, hηk, hζ⟩ := h1
  let kk : P.toLocalChartAtlas.edge.finite_centres.toFinset :=
    ⟨k, (Set.Finite.mem_toFinset _).mpr hk⟩
  obtain ⟨hmk, hvec⟩ := C.edge_block_window kk hζ hqk
  obtain ⟨-, h3, h4⟩ := window_numbers hΔ (hρY k) hc2 hηk hmk hvec
  exact ⟨kk, hlist, hηk, hζ, hmk, h3, h4⟩

end DifferentialGeometry.Geometry.Collapse
