module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBValue
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrict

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

theorem register_lipschitz {Δ Λ s' : ℝ} (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΛs : Λ < s' / (100000000 * Δ ^ 2)) (hs' : s' < 1 / (1000000 * Δ)) :
    1000000 * Δ * Λ < 1 / 100000 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have h1 : Λ * (100000000 * Δ ^ 2) < s' := (lt_div_iff₀ (by positivity)).mp hΛs
  have h2 : s' * (1000000 * Δ) < 1 := (lt_div_iff₀ (by positivity)).mp hs'
  have h3 : Λ * (100000000 * Δ ^ 2) * (1000000 * Δ) < 1 := by
    exact lt_trans
      (mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 1000000 * Δ)) h2
  have h4 : Δ * Λ ≤ Δ ^ 3 * Λ := by
    have hΔsq : 1 ≤ Δ ^ 2 := by nlinarith only [hΔ, sq_nonneg (Δ - 1)]
    have hΔ3 : Δ ≤ Δ ^ 3 := by
      calc
        Δ = Δ * 1 := (mul_one Δ).symm
        _ ≤ Δ * Δ ^ 2 := mul_le_mul_of_nonneg_left hΔsq hΔ0.le
        _ = Δ ^ 3 := by ring
    exact mul_le_mul_of_nonneg_right hΔ3 hΛ
  nlinarith only [h3, h4]

theorem ec_value_edgeB {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∃ η : ℝ, 0 < η ∧
    ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
      [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
        T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM),
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 → b < 1 / 1000000 →
      s < 1 / 1000000 → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
      μ * Δ < 1 / 10000 →
      ∀ i ∈ F.edgeB.centres, ∀ j ∈ F.edgeB.centres, ∀ q' ∈ ball i (20 * Δ * ρ i),
        F.edgeB.cutoff j q' = 1 →
        ∃ a c : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ ball i (20 * Δ * ρ i),
          |ρ j / ρ i * F.edgeB.coord j x - (a * F.edgeB.coord i x + c)| < 1 / 100 := by
  obtain ⟨σ, hσ, hσ1, η, hη, hEC⟩ :=
    edgeB_value_of_localChartsWithZeroCores (θ := 1 / 100) (ν := 1 / 10 ^ 7) (by norm_num) (by norm_num)
      (by norm_num) hΔ
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    U₁ U₂ Ue₁ Ue₂ oM F hσL hbη h3b hbH hb hs hΛ hLΛ hμ hτ hμΔ i hi j hj q' hq'D hζq'
  have hsupp : (tsupport (F.edgeB.cutoff j) ∩ ball i (20 * Δ * ρ i)).Nonempty := by
    refine ⟨q', subset_tsupport _ ?_, hq'D⟩
    rw [Function.mem_support, hζq']
    norm_num
  obtain ⟨a, ha, hlin⟩ := hEC F hσL hbη h3b hbH hb hs hΛ hLΛ hμ hτ
    (by linarith only [hμΔ]) i hi j hj hsupp
  refine ⟨a, ρ j / ρ i * F.edgeB.coordOfMem j hj i, ha, fun x hx => ?_⟩
  rw [F.edgeB.coord_eq_coordOfMem_of_mem hj, F.edgeB.coord_eq_coordOfMem_of_mem hi]
  exact hlin x hx

section Carrier

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.strict_replacement {Δ : ℝ} (hΔ : 2 ≤ Δ) :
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
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz c₃ : ℝ},
      0 ≤ Λ → μ ≤ 1 / 10 ^ 8 → τ ≤ 1 / 10 ^ 8 → σc ≤ 1 / 1000 → 1140 * Δ ≤ 35 * n →
      1000 * Δ ≤ T → 0 ≤ σs → σs ≤ 1 / 100 → b < 1 / 1000000 → s < 1 / 1000000 →
      β 2 < 1 / 1000000 → c₃ ≤ Δ / 2 →
      σ⁻¹ ≤ Lmax → b ≤ η → 3 * b ≤ σ → b * (2 * (20 * Δ + 1)) ≤ 1 →
      1000000 * Δ * Λ < 1 / 100000 → μ * Δ < 1 / 10000 →
    ∀ (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3),
    letI := inducedMetricSpace ĝ
    ∀ [CompleteSpace (W.pieceInterior ⊤)]
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
        (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
        {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
        {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM)
      {Y : Type} (E : W.pieceInterior ⊤ → Y) (π₂ : Y → Y) (u v : W.pieceInterior ⊤ → Y → ℝ),
      (∀ j ∈ F.edgeB.centres, ∀ x, |u j (π₂ (E x)) -
        ρ j * (F.edgeB.coord j x * F.edgeB.cutoff j x)| < c₃ * ρ x) →
      (∀ j ∈ F.edgeB.centres, ∀ x, dist x j < 100 * Δ * ρ j →
        |F.edgeB.coord j x| < 6 * Δ → F.edgeB.smoothing x / ρ x < 6 * Δ →
          v j (π₂ (E x)) = ρ j) →
      ∀ i : W.pieceInterior ⊤, i ∈ F.edgeB.centres →
      ∀ q : W.pieceInterior ⊤, dist q i < 100 * Δ * ρ i →
        |F.edgeB.coord i q| ≤ 401 / 100 * Δ →
        F.edgeB.smoothing q / ρ q ≤ 401 / 100 * Δ →
        ENNReal.ofReal 35 ≤ distanceToBoundary W g q →
        (letI := F.instMetricN; letI := F.instChartedN; letI := F.instMetricC
          ∀ z (hz : z ∈ F.zero.centres), 38 / 100 * (F.zero.zero z hz).radius ≤ dist q z) →
        (∀ k (hk : k ∈ F.slim.centres), dist q k < 9 * Δ * ρ k →
          10 * Δ ≤ |(F.slim.centre k hk).coord q|) →
        ∃ j ∈ F.edgeB.centres, |F.edgeB.coord j q| < 2 * Δ ∧
          F.edgeB.cutoff j q = 1 ∧ v j (π₂ (E q)) = ρ j ∧
          |u j (π₂ (E q))| / ρ j < 3 * Δ := by
  obtain ⟨σ, hσ, hσ1, η, hη, hEC⟩ :=
    ec_value_edgeB (by linarith only [hΔ] : (1 : ℝ) ≤ Δ)
  refine ⟨σ, hσ, hσ1, η, hη, ?_⟩
  intro W _ g ĝ hle ρ hρ n hbcp Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz c₃
    hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hc₃ hσL hbη h3b hbH hLΛ hμΔ oM
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F Y E π₂ u v hERR hFM i hi q hq hηq htq hq35 hZ hS
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by nlinarith only [hLΛ]
  obtain ⟨j, hj, q', hζq', hq'D, hrep⟩ :=
    F.strict_replacement_of_comparison W g ĝ hle ρ hρ hbcp hΔ hΛ hμ hτ hlam hσc hn
      hT hσs hσs1 hb hs hβ2 hc₃ oM E π₂ u v hERR hFM i hi q hq hηq htq hq35 hZ hS
  obtain ⟨a, c, ha, hlin⟩ := hEC F hσL hbη h3b hbH hb hs hΛ hLΛ
    (by linarith only [hμ]) (by linarith only [hτ]) hμΔ i hi j hj q' hq'D hζq'
  exact ⟨j, hj, hrep a (1 / 100) c ha le_rfl hlin⟩

end Carrier

end DifferentialGeometry.Geometry.Collapse
