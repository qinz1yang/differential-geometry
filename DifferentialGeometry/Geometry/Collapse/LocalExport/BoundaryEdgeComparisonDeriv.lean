module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeAffineComparison

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Pair

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X]
  [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
  {Δ σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem edgeB_deriv_pair
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e
      T V vs U₁ U₂ Ue₁ Ue₂)
    {θ E a : ℝ} (hΔ : 1 ≤ Δ) (hθ : 0 < θ) (hθ1 : θ < 1) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμ1 : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hbθ : b ≤ θ ^ 2 / 10 ^ 8) (hbL : b ≤ 1 / (1000 * (1000000 * Δ)))
    (hE : E ≤ θ ^ 2 / 10 ^ 8) (hσc : σc ≤ θ ^ 2 / 10 ^ 8) (hμ : μ * Δ < θ / 100)
    {i j : X} (hi : i ∈ L.edgeB.centres) (hj : j ∈ edgeComparisonList L i)
    (ha : a = 1 ∨ a = -1)
    (hER : ∀ x ∈ ball i (600 * Δ * ρ i),
      |ρ j / ρ i * edgeGraphCoordinate L.edgeB j x - a * edgeGraphCoordinate L.edgeB i x -
        ρ j / ρ i * edgeGraphCoordinate L.edgeB j i| < E) :
    ∀ x ∈ ball i (20 * Δ * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
        |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord j) x w -
          a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ := by
  intro x hx w hw
  exact (edge_affine_comparison_pair L hΔ hθ hθ1 hΛ hLΛ hμ1 hτ hbθ hbL hE hσc hμ
    hi hj ha hER x hx).2 w hw

end Pair

theorem edgeB_derivative_region {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {X : Type} [_mX : MetricSpace X] [ChartedSpace E3 X]
        [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X]
        {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
        {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
        {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
        {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {U₁ U₂ Ue₁ Ue₂ : Set X} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
        (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
          Lmax τ γ δ
          εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM),
        let L := F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ θ ^ 2 / 10 ^ 8 → μ * Δ < θ / 100 →
        ∀ i, i ∈ L.edgeB.centres → ∀ j, j ∈ edgeComparisonList L i →
          ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (20 * Δ * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord j) x w -
                  a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ :=
    edge hΔ hβ₂ hβ₂1 hθ hθ1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X mX instC instM hXc instS g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM F
  dsimp only
  intro hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ i hi j hj
  let L := F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn
  obtain ⟨a, ha, hEC⟩ := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ
    γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂ L hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ
    i hi j hj
  exact ⟨a, ha, fun x hx w hw => (hEC x hx).2 w hw⟩

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

theorem edgeB_derivative {Δ β₂ θ : ℝ} (hΔ : 1 ≤ Δ)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (ρ : W.pieceInterior ⊤ → ℝ) (hρ : ∀ p, 0 < ρ p)
        {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
        {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        (U₂ Ue₁ Ue₂ : Set (W.pieceInterior ⊤))
        (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3)
        (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)),
        letI := inducedMetricSpace ĝ
        ∀ (_ : CompleteSpace (W.pieceInterior ⊤))
          (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ)
            (fun x => ρ x) (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc
            Lmax τ γ δ εr e
            T V vs ζ Λz
            {x | ENNReal.ofReal 10 < distanceToBoundary W g x} U₂ Ue₁ Ue₂ oM),
          let L := F.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn
          b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
          1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
          σc ≤ θ ^ 2 / 10 ^ 8 → μ * Δ < θ / 100 →
          ∀ i, i ∈ L.edgeB.centres → ∀ j, j ∈ edgeComparisonList L i →
            ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
              ∀ x ∈ ball i (20 * Δ * ρ i), ∀ w : TangentSpace 𝓘(ℝ, E3) x,
                (ρ i)⁻¹ ^ 2 * ĝ.inner x w w = 1 →
                  |ρ j / ρ i * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord j) x w -
                    a * mvfderiv 𝓘(ℝ, E3) (L.edgeB.coord i) x w| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hregion⟩ :=
    edgeB_derivative_region hΔ hβ₂ hβ₂1 hθ hθ1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro W hconn g ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    U₂ Ue₁ Ue₂ oM ĝ hMc F
  let hSigma : SigmaCompactSpace (W.pieceInterior ⊤) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen W.model (W.pieceInterior ⊤).isOpen)
  exact @hregion (W.pieceInterior ⊤) (inducedMetricSpace ĝ)
    (DifferentialGeometry.Geometry.Boundary.interiorCharted W) (DifferentialGeometry.Geometry.Boundary.interiorManifold W) hMc hSigma
    ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x) (fun x => hρ x) Λ β σs K σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    {x | ENNReal.ofReal 10 < distanceToBoundary W g x} U₂ Ue₁ Ue₂ oM F

end DifferentialGeometry.Geometry.Collapse
