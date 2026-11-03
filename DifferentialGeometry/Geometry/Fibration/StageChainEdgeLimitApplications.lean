module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeLimit
public import DifferentialGeometry.Geometry.Fibration.StageChainReplacementApplications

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem eventually_limit_witness_replacement {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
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
        ∀ (qs : ℕ → Y i) (q : Y i), Tendsto qs atTop (𝓝 q) →
        ∀ wt : ℕ → P.toLocalChartAtlas.edge.finite_centres.toFinset,
          (∀ n, blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl (wt n)))) (C.E (qs n)) =
            ρY (wt n).1) →
          (∀ n, ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl (wt n)))) (C.E (qs n))‖ <
            4 * Δ * ρY (wt n).1) →
          (∀ n, qs n ∈ {p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
            EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero (C.E p)) /
                C.scale p ≤ 4 * Δ}) →
          (∀ z (hz : z ∈ P.zero.centres), 38 / 100 * (P.zero.zero z hz).radius ≤ dist q z) →
          (∀ k (hk : k ∈ P.slim.centres), dist q k < 9 * Δ * ρY k →
            10 * Δ ≤ |(P.slim.centre k hk).coord q|) →
          ∃ j : P.toLocalChartAtlas.edge.finite_centres.toFinset,
            blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl j))) (C.E q) = ρY j.1 ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl j))) (C.E q)‖ ≤
              4 * Δ * ρY j.1 ∧
            q ∈ {p | P.edge.smoothing p / ρY p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧
              EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
                P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero (C.E p)) /
                  C.scale p ≤ 4 * Δ} ∧
            ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
              k.1 ∈ egpEdgeList P.toLocalChartFamily j.1 ∧
              |P.edge.coord k.1 q| < 2 * Δ ∧ P.edge.cutoff k.1 q = 1 ∧
              |blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q) - ρY k.1| <
                5 / 4 * c 2 * ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q)‖ <
                3 * Δ * ρY k.1 ∧
              ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
                  P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.E q)‖ <
                4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
                  P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
                  (.inr (.inr (.inl k))) (C.E q) := by
  obtain ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, htail⟩ := eventually_exists_edge_replacement hΔ hβ₂
    hβ₂1 hΛ₀
  refine ⟨Lc, η₀, hLc, hη₀, w₀, hw₀, ?_⟩
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  filter_upwards [htail w hw hww hwc Y gY hmY α hα hstand] with n hn
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw C qs q hq wt hv hu hV hZ hS
  obtain ⟨j, hvj, huj, hVq, hball, hη, ht, -⟩ := C.limit_witness hq wt hv hu hV
  obtain ⟨k, hk⟩ := hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM
    hβ3 hβ2 hb hbη hs hβ1 hLmax hμ hτ hσc hμΔ P Kj Ξ Γ S eg c cw C j.1
    ((Set.Finite.mem_toFinset _).mp j.2) q hball hη.le ht.le hZ hS
  exact ⟨j, hvj, huj, hVq, k, hk⟩

end DifferentialGeometry.Geometry.Collapse
