module

public import DifferentialGeometry.Geometry.Fibration.StageTwoThreeStep
public import DifferentialGeometry.Geometry.Fibration.StageZeroMarker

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricN_GAF7t2
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_GAF7t2
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_GAF7t2
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem stageTwo_zeroMarker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (sel₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    (P₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₀ : ∀ z, P₀ z ∈ gafStageQ P.toLocalChartFamily P.zero 0)
    {sg₀ : ℝ} (hsg₀ : 0 < sg₀)
    (hnear₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₀ z) = 0)
    (sel₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    (P₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₁ : ∀ z, P₁ z ∈ gafStageQ P.toLocalChartFamily P.zero 1)
    {sg₁ : ℝ} (hsg₁ : 0 < sg₁)
    (hnear₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₁ z) = 0)
    {c₀ c₁ : ℝ} (hc₀0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1 / 512) (hc₀κ : c₀ ≤ 4 * gafKappa / 5)
    (hc₀s : c₀ ≤ 3 * sg₁ / 10) (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ ≤ 1 / 512)
    (hcum₁ : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
        cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₀ * ρ q)
    (hcum₂ : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)) -
        cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₁ * ρ q) :
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q))) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p))),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have hdat := gafMarker_data P hΛ hΔ hLΛ hσs hσs1
  have hin₀ := gafStage_marker_inputs P hΔ hΛ hLΛ 0 sel₀ hsel₀
  have hin₁ := gafStage_marker_inputs P hΔ hΛ hLΛ 1 sel₁ hsel₁
  have hloc0 := stageOne_loc P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
  have hzero := stageOne_zeroMarker P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₀ hsel₀ P₀ hP₀
    hsg₀ hnear₀ hc₀0 hc₀ hcum₁
  have hZM : ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p))| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 :=
    fun a p hp => hzero.2 a p hp _ (right_mem_segment ℝ _ _)
  have hzm := edge_slim_marker_bound_of_cutoff_eq_zero P _ hZM
  have hpert : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q := fun q =>
    (hcum₁ q).trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le)
  have hloc1 := fun q =>
    (stageTwo_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _ hpert hzm.1 q).1
  have key := stage_markers_two
    (fun a => blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a))
    (fun _ => norm_blockMarkerCLM_le _) (fun a => ρ (cgpMarkerCentre P.toLocalChartFamily a))
    (fun _ => hρ _) ρ (cgpMarkerCutoff P.toLocalChartFamily) hdat.1
    (cgpGlobalMap P.toLocalChartFamily P.zero) hdat.2.1 hdat.2.2
    (gafStageQ P.toLocalChartFamily P.zero 0) (gafStageQ P.toLocalChartFamily P.zero 1) P₀ P₁
    hP₀ hP₁
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P))
    (gafStageTwoCutoff P.toLocalChartFamily P.zero)
    hin₀.1 hin₁.1 (gafCloud P.toLocalChartFamily P.zero 0)
    (gafCloud P.toLocalChartFamily P.zero 1)
    sel₀ sel₁ hin₀.2.1 hin₁.2.1 hin₀.2.2.1 hin₁.2.2.1 hin₀.2.2.2 hin₁.2.2.2 hsg₀ hsg₁ hc₀s
    (fun q hq => hloc0 q (subset_tsupport _
      (Function.mem_support.mpr (by convert hq using 2))))
    (fun q hq => hloc1 q (subset_tsupport _
      (Function.mem_support.mpr (by convert hq using 2))))
    (fun q => by convert hcum₁ q using 1) hnear₀ hnear₁ hc₁0 hc₁
    (fun q => by convert hcum₂ q using 1)
  exact key

theorem stageThree_zeroMarker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (sel₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    (P₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₀ : ∀ z, P₀ z ∈ gafStageQ P.toLocalChartFamily P.zero 0)
    {sg₀ : ℝ} (hsg₀ : 0 < sg₀)
    (hnear₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₀ z) = 0)
    (sel₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    (P₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₁ : ∀ z, P₁ z ∈ gafStageQ P.toLocalChartFamily P.zero 1)
    {sg₁ : ℝ} (hsg₁ : 0 < sg₁)
    (hnear₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₁ z) = 0)
    (sel₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₂ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel₂ x) = x)
    (P₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₂ : ∀ z, P₂ z ∈ gafStageQ P.toLocalChartFamily P.zero 2)
    {sg₂ : ℝ} (hsg₂ : 0 < sg₂)
    (hnear₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∀ z ∈ ball x (sg₂ * ρ (sel₂ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₂ z) = 0)
    {c₀ c₁ c₂ : ℝ} (hc₀0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1 / 512) (hc₀κ : c₀ ≤ 4 * gafKappa / 5)
    (hc₀s : c₀ ≤ 3 * sg₁ / 10) (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ ≤ 1 / 512) (hc₁κ : c₁ ≤ 4 * gafKappa / 5)
    (hc₁s : c₁ ≤ 3 * sg₂ / 10) (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ ≤ 1 / 512)
    (hcum₁ : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
        cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₀ * ρ q)
    (hcum₂ : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)) -
        cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₁ * ρ q)
    (hcum₃ : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) P₂
        (gafStageThreeCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
         (gafStageTwoCutoff P.toLocalChartFamily P.zero)
         (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q))) -
        cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₂ * ρ q) :
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q))) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) P₂
        (gafStageThreeCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
         (gafStageTwoCutoff P.toLocalChartFamily P.zero)
         (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)))) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) P₂
        (gafStageThreeCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
         (gafStageTwoCutoff P.toLocalChartFamily P.zero)
         (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)))),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have hdat := gafMarker_data P hΛ hΔ hLΛ hσs hσs1
  have hin₀ := gafStage_marker_inputs P hΔ hΛ hLΛ 0 sel₀ hsel₀
  have hin₁ := gafStage_marker_inputs P hΔ hΛ hLΛ 1 sel₁ hsel₁
  have hin₂ := gafStage_marker_inputs P hΔ hΛ hLΛ 2 sel₂ hsel₂
  have hloc0 := stageOne_loc P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
  have hzero := stageOne_zeroMarker P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₀ hsel₀ P₀ hP₀
    hsg₀ hnear₀ hc₀0 hc₀ hcum₁
  have hZM : ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p))| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 :=
    fun a p hp => hzero.2 a p hp _ (right_mem_segment ℝ _ _)
  have hzm := edge_slim_marker_bound_of_cutoff_eq_zero P _ hZM
  have hpert : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q := fun q =>
    (hcum₁ q).trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le)
  have hloc1 := fun q =>
    (stageTwo_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _ hpert hzm.1 q).1
  have h2 := stageTwo_zeroMarker P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₀ hsel₀ P₀ hP₀
    hsg₀ hnear₀ sel₁ hsel₁ P₁ hP₁ hsg₁ hnear₁ hc₀0 hc₀ hc₀κ hc₀s hc₁0 hc₁ hcum₁ hcum₂
  have hZM2 : ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)))| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 :=
    fun a p hp => h2.2.2 a p hp _ (right_mem_segment ℝ _ _)
  have hfam := edge_slim_marker_bound_of_cutoff_eq_zero P _ hZM2
  have hpert2 : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) P₁
        (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) P₀
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)) -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q := fun q =>
    (hcum₂ q).trans (mul_le_mul_of_nonneg_right hc₁κ (hρ q).le)
  have hloc2 := fun q =>
    (stageThree_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _ hpert2 hfam.2 q).1
  have key := stage_markers_three
    (fun a => blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a))
    (fun _ => norm_blockMarkerCLM_le _) (fun a => ρ (cgpMarkerCentre P.toLocalChartFamily a))
    (fun _ => hρ _) ρ (cgpMarkerCutoff P.toLocalChartFamily) hdat.1
    (cgpGlobalMap P.toLocalChartFamily P.zero) hdat.2.1 hdat.2.2
    (gafStageQ P.toLocalChartFamily P.zero 0) (gafStageQ P.toLocalChartFamily P.zero 1)
    (gafStageQ P.toLocalChartFamily P.zero 2) P₀ P₁ P₂ hP₀ hP₁ hP₂
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P))
    (gafStageTwoCutoff P.toLocalChartFamily P.zero)
    (gafStageThreeCutoff P.toLocalChartFamily P.zero)
    hin₀.1 hin₁.1 hin₂.1 (gafCloud P.toLocalChartFamily P.zero 0)
    (gafCloud P.toLocalChartFamily P.zero 1) (gafCloud P.toLocalChartFamily P.zero 2)
    sel₀ sel₁ sel₂ hin₀.2.1 hin₁.2.1 hin₂.2.1 hin₀.2.2.1 hin₁.2.2.1 hin₂.2.2.1 hin₀.2.2.2
    hin₁.2.2.2 hin₂.2.2.2 hsg₀ hsg₁ hsg₂ hc₀s hc₁s
    (fun q hq => hloc0 q (subset_tsupport _
      (Function.mem_support.mpr (by convert hq using 2))))
    (fun q hq => hloc1 q (subset_tsupport _
      (Function.mem_support.mpr (by convert hq using 2))))
    (fun q hq => hloc2 q (subset_tsupport _
      (Function.mem_support.mpr (by convert hq using 2))))
    (fun q => by convert hcum₁ q using 1) (fun q => by convert hcum₂ q using 1)
    hnear₀ hnear₁ hnear₂ hc₂0 hc₂ (fun q => by convert hcum₃ q using 1)
  exact key

end DifferentialGeometry.Geometry.Collapse
