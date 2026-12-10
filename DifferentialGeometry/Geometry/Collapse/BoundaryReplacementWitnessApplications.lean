module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementCentre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementWitness

public section

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem BoundaryLocalChartFamilyWithZeroSublevelTypes.steps_one_three (W : CompactCarrier.{0})
    [ConnectedSpace W.Carrier] (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n : ℝ}
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hn : 1140 * Δ ≤ 35 * n) (hT : 1000 * Δ ≤ T)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hb : b < 1 / 1000000) (hs : s < 1 / 1000000)
    (hβ2 : β 2 < 1 / 1000000)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) :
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
        i ∈ SplittingRankStrata.scaledSplittingStratum.{0, 0} (fun x : W.pieceInterior ⊤ => ρ x) (fun x => hρ x) β 1 ∧
        ¬ (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
          Nonempty (@KleinerLottApproximation.KleinerLottApprox (W.pieceInterior ⊤) (WithLp 2 (ℝ × Z))
            ((inducedMetricSpace ĝ).rescale (ρ i)⁻¹ (inv_pos.mpr (hρ i))) _ i
            (WithLp.toLp 2 ((0 : ℝ), z)) (β 1))) ∧
        ∃ q' a : W.pieceInterior ⊤, @isEdgePoint.{0, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ q')⁻¹ (inv_pos.mpr (hρ q'))) q' Δ b' s' ∧
          dist q' i < 41 / 10 * Δ * ρ i ∧ dist q q' < 42 / 10 * Δ * ρ i ∧
          |F.edgeB.coord i q' - F.edgeB.coord i q| < Δ / 100 ∧
          F.edgeB.smoothing q' / ρ q' < Δ / 100 ∧
          @isEdgePoint.{0, 0} (W.pieceInterior ⊤)
            ((inducedMetricSpace ĝ).rescale (ρ a)⁻¹ (inv_pos.mpr (hρ a))) a Δ b s ∧
          dist q' a < ρ a ∧ ENNReal.ofReal (70 / 3) < distanceToBoundary W g a ∧
          ∃ j ∈ F.edgeB.centres, dist a j < Δ * ρ j := by
  let _ : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro _ F i hi q hq hηq htq hq35 hZ hS
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hlam' : 100 * Δ * Λ ≤ 1 / 100 := hlam.trans (by norm_num)
  have hqi : dist q i < 6 * Δ * ρ i :=
    (F.toLocalChartFamilyWithEdgeFamilyOn.edgeB_enclosure hΔ0 hμ hτ hlam hi (by norm_num) (by norm_num)
      (mem_ball.mpr hq) hηq htq).2 (by norm_num)
  obtain ⟨h1, hns⟩ := F.toLocalChartFamilyWithRankBoundOn.centre_decision hΔ0 hΛ hlam' hT hσs
    hσs1 hb hs hβ2 hi hqi hZ hS
  exact ⟨h1, hns, F.strong_witness W g ĝ hle ρ hρ hbcp hΔ hΛ hμ hτ hlam hn oM i hi
    h1 hns q hq hηq htq hq35⟩

end DifferentialGeometry.Geometry.Collapse
