module

public import DifferentialGeometry.Geometry.Fibration.AdjustedScaleStageOne
public import DifferentialGeometry.Geometry.Fibration.StagePackage
public import DifferentialGeometry.Geometry.Metric.CloudManifold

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

local instance instMetricN_C15a
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_C15a
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_C15a
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem stageQ_starProjection_properties
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (st : Fin 3)
    (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
        (sel x) = x)
    {sg Ξ : ℝ} (hsg : 0 < sg) (hmo : 128 * Ξ⁻¹ * sg ≤ 1 / 5)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
      plane x ≤ gafStageQ P.toLocalChartFamily P.zero st)
    (hpp : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    {k Kj : ℕ} {cw : ℝ} {Tc : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (O : CloudManifold k Kj Ξ cw (gafCloud P.toLocalChartFamily P.zero st) Tc
      (fun x => sg * ρ (sel x)) plane) :
    ((∀ z, (gafStageQ P.toLocalChartFamily P.zero st).starProjection (O.ambient z) ∈
        gafStageQ P.toLocalChartFamily P.zero st) ∧
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
        ContDiffAt ℝ ∞ (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (O.ambient y)) z) ∧
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
        ‖(gafStageQ P.toLocalChartFamily P.zero st).starProjection (O.ambient z) -
            (x + (plane x).starProjection (z - x))‖ ≤ Ξ * (sg * ρ (sel x))) ∧
      (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
        DifferentiableAt ℝ (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (O.ambient y)) z ∧
        ‖fderiv ℝ (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (O.ambient y)) z - (plane x).starProjection‖ ≤ Ξ) ∧
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)), ∀ q,
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
        ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
          ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
          blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
            ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (O.ambient z)) = 0) ∧
      ∀ z (hz : z ∈ cloudDomain (gafCloud P.toLocalChartFamily P.zero st)
          (fun x => sg * ρ (sel x))),
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (O.ambient z) = O.p ⟨z, hz⟩ :=by
  refine ⟨gafStage_package P hΔ hΛ hLΛ st sel hsel hsg O.eps_pos hmo plane hplaneQ hpp
    O.ambient O.ambient_contDiffOn ?_, fun z hz => ?_⟩
  · intro x hx z hz
    have hvd := O.ambient_value_deriv hx hz
    exact ⟨hvd.1, hvd.2.1, hvd.2.2,
      fun Kk c hc => (O.locality_of_cloud hx Kk c hc).2.2 z hz⟩
  · exact O.projected_nearest_eq_native _ (fun x hx => gafCloud_subset_gafStageQ _ _ st hx)
      hplaneQ z hz

local instance instMetricNC14_C15a
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_C15a
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_C15a
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem ambient_scale_marker_mdifferentiable_close_and_deriv_bound
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    {εc sg cw : ℝ} (hsg : 0 < sg) (hsgε : sg ≤ εc / 10000) (hcw : 0 ≤ cw)
    (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel x) = x)
    (plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hscale : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane x ≤ LinearMap.ker ((blockMarkerCLM (cgpScaleTag P.toLocalChartFamily P.zero) :
        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    {k Kj : ℕ} {Tc : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (O : CloudManifold k Kj εc cw (gafCloud P.toLocalChartFamily P.zero 0) Tc
      (fun x => sg * ρ (sel x)) plane) :
    let χ : X → ℝ := fun p => markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
      (gafCircleVector P.toLocalChartAtlas) (gafCircleMarker P.toLocalChartAtlas)
      (cgpGlobalMap P.toLocalChartFamily P.zero p)
    let zρ : X → ℝ := fun p =>
      blockMarkerCLM (cgpScaleTag P.toLocalChartFamily P.zero)
        (O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero p))
    ∀ p ∈ tsupport χ, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) zρ p ∧
      |zρ p - ρ p| ≤ 80 / 3 * Λ * ρ p ∧
      ∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) zρ p v| ≤
        80 * cw * gafDerivativeBound / (3 * sg) * Λ * Real.sqrt (g.inner p v v) :=
  stage_one_zrho_step P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr O.eps_pos
    hsg hsgε hcw sel hsel plane hscale O.ambient
    (fun _ hx _ hz => (O.ambient_value_deriv hx hz).2.1)
    (fun _ hx z hz ℓ hpl R₀ β hβ => O.scalar_mean_value_estimate_of_cloud hx ℓ hpl R₀ β hβ z hz)

end DifferentialGeometry.Geometry.Collapse
