module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Fibration.AdjustedScaleInputs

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

local instance instMetricNC14AS_GAFS
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14AS_GAFS
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14AS_GAFS
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem exists_circle_centre_scale_approx_of_mem_markerLocalitySourceCutoff
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    {εc σ : ℝ} (hε : 0 < εc) (hσ : 0 ≤ σ) (hσε : σ ≤ εc / 10000) :
    ∀ p ∈ tsupport (fun p => markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
        (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
        (cgpGlobalMap P.toLocalChartFamily P.zero p)),
      ∃ i : P.circle.finite_centres.toFinset,
        (∀ q ∈ circleCloudSet P.toLocalChartFamily P.zero 8,
          (closedBall (cgpGlobalMap P.toLocalChartFamily P.zero q) (80 * εc⁻¹ * (σ * ρ q)) ∩
            ball (cgpGlobalMap P.toLocalChartFamily P.zero p) (8 * εc⁻¹ * (σ * ρ p))).Nonempty →
          |ρ q - ρ i.1| ≤ 10 * Λ * ρ i.1) ∧
        |ρ p - ρ i.1| ≤ 10 * Λ * ρ i.1 ∧
        ∀ (ι : Type) (J : Finset ι) (q : ι → X),
          (∀ y ∈ J, q y ∈ circleCloudSet P.toLocalChartFamily P.zero 8 ∧
            (closedBall (cgpGlobalMap P.toLocalChartFamily P.zero (q y))
                (80 * εc⁻¹ * (σ * ρ (q y))) ∩
              ball (cgpGlobalMap P.toLocalChartFamily P.zero p) (8 * εc⁻¹ * (σ * ρ p))).Nonempty) →
          ∀ w : ι → ℝ, (∀ y ∈ J, 0 ≤ w y) → ∑ y ∈ J, w y = 1 →
            |∑ y ∈ J, w y * ρ (q y) - ρ p| ≤ 80 / 3 * Λ * ρ p := by
  intro p hp
  obtain ⟨-, -, -, hsupp, -⟩ := source_cutoff_derivative_bound P.toLocalChartAtlas hΛ hΔ hμ hτ hLΛ hLmax he hT
    hσs hσs1 hσc hγc hεr
  obtain ⟨i, hpi, hηi⟩ := hsupp p hp
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hη7 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 := by linarith
  refine ⟨i, fun q hq hmeet => ?_, ?_, fun ι J q hq w hw0 hw1 => ?_⟩
  · exact (contributor_scale P.toLocalChartAtlasWithResidual hΔ hΛ hsmall hε hσ hσε i hpi hη7 hq
      hmeet).1
  · exact abs_scale_sub_le_of_coord P.toLocalChartAtlasWithResidual hΛ i hpi (by linarith)
  · exact mean_value P.toLocalChartAtlasWithResidual hΔ hΛ hsmall hε hσ hσε i hpi hη7 J q hq w
      hw0 hw1

end DifferentialGeometry.Geometry.Collapse
