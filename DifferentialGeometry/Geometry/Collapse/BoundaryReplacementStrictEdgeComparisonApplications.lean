module

public import DifferentialGeometry.Geometry.Collapse.BoundaryReplacementStrictApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrictEdgeComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement_of_trivial_chain {β₂ Δ : ℝ} (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 100) (hΔβ : 100 / β₂ < Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier)
      (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤)),
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) →
    ∀ (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ},
      (∀ p, 0 < distanceToBoundary W g p →
        n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
          (distanceToBoundary W g p).toReal / ρ p) →
    ∀ {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ},
      0 ≤ Λ → Λ < s' / (100000000 * Δ ^ 2) → s' < 1 / (1000000 * Δ) →
      μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 → μ * Δ < 1 / 10000 →
    ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3),
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      (i : W.pieceInterior ⊤), i ∈ F.edgeB.centres →
      ∀ q : W.pieceInterior ⊤, dist q i < 100 * Δ * ρ i →
        |F.edgeB.coord i q| ≤ 401 / 100 * Δ →
        F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) →
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord q|) →
        ∃ j ∈ F.edgeB.centres, |F.edgeB.coord j q| < 2 * Δ ∧
          F.edgeB.cutoff j q = 1 ∧ ρ j * F.edgeB.cutoff j q = ρ j ∧
          |ρ j * (F.edgeB.coord j q * F.edgeB.cutoff j q)| / ρ j < 3 * Δ := by
  have hΔ : 2 ≤ Δ := register_delta hβ₂ hβ₂1 hΔβ
  obtain ⟨σ, hσ, hσ1, η, hη, hR⟩ := Collapse.BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro W _ g ĝ hle ρ hρ n hbcp Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    hΛ hΛs hs' hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hμΔ oM
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F i hi q hq hηq htq hq35 hZ hS
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hΔ
  have hLΛ := register_lipschitz
    (le_trans (by norm_num : (1 : ℝ) ≤ 2) hΔ) hΛ hΛs hs'
  obtain ⟨hERR, hFM⟩ := F.toLocalChartFamilyWithEdgeFamilyOn.trivialChain_err_fm hΔ0
    (by norm_num : (0 : ℝ) < 1)
  have hc₃ : (1 : ℝ) ≤ Δ / 2 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa only [one_mul] using hΔ)
  exact hR W g ĝ hle ρ hρ hbcp (c₃ := 1) hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hc₃
    hσL hbη h3b hbH hLΛ hμΔ oM F
    (fun (x j : W.pieceInterior ⊤) => (ρ j * (F.edgeB.coord j x * F.edgeB.cutoff j x),
      ρ j * F.edgeB.cutoff j x)) id
    (fun (j : W.pieceInterior ⊤) (y : W.pieceInterior ⊤ → ℝ × ℝ) => (y j).1)
    (fun (j : W.pieceInterior ⊤) (y : W.pieceInterior ⊤ → ℝ × ℝ) => (y j).2) hERR hFM i hi q hq
    hηq htq hq35 hZ hS

end DifferentialGeometry.Geometry.Collapse
