module

public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePackage
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageSmooth
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageOneStep
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTwoThreeStep
public import DifferentialGeometry.Geometry.Metric.StageMarkersUnrolled
public import DifferentialGeometry.Geometry.Metric.CloudManifold

@[expose] public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

section

set_option autoImplicit false

theorem gafStage_marker_inputs
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (st : Fin 3)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
        (sel x) = x) :
    (∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ ≤
        gafStageQ P.toLocalChartFamily P.zero st ∨
      (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ ≤
        (gafStageQ P.toLocalChartFamily P.zero st)ᗮ) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) q,
      0 < blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q)) →
      3 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4 ≤ ρ q ∧
        ρ q ≤ 5 * ρ (cgpMarkerCentre P.toLocalChartFamily a) / 4) ∧
    (∀ q, (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero q) ∈ gafCloud P.toLocalChartFamily P.zero st →
      ∃ a : RetainedMarkerIndex P.toLocalChartFamily,
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
          ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero q)) =
          ρ (cgpMarkerCentre P.toLocalChartFamily a)) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero (sel x)) = x := by
  classical
  have hΔ0 : 0 ≤ Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith
  exact ⟨fun a => blockMarker_retained _ _,
    fun a q hq => gafStage_support P.toLocalChartFamily P.zero hΔ hΛ hsmall st a q hq,
    gafStage_fullS P hΔ hΛ hLΛ st,
    gafStage_select P.toLocalChartFamily P.zero hΔ0 st sel hsel⟩

theorem gafMarker_data
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) :
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p, 0 ≤ cgpMarkerCutoff P.toLocalChartFamily a p) ∧
      (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a)
          (cgpGlobalMap P.toLocalChartFamily P.zero p) =
          ρ (cgpMarkerCentre P.toLocalChartFamily a) * cgpMarkerCutoff P.toLocalChartFamily a p) ∧
      ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p, 0 < cgpMarkerCutoff P.toLocalChartFamily a p →
        3 / 4 * ρ (cgpMarkerCentre P.toLocalChartFamily a) ≤ ρ p ∧
          ρ p ≤ 5 / 4 * ρ (cgpMarkerCentre P.toLocalChartFamily a) := by
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith
  refine ⟨fun a p => (cgpMarkerCutoff_mem_Icc P.toLocalChartFamilyQ hΔ0 a p).1,
    fun a p => (cgpGlobalMap_markerBlock P.toLocalChartFamily P.zero a p).2, ?_⟩
  intro a p hp
  have h := cgpMarkerCutoff_scale P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ hsmall a p hp
  constructor <;> linarith [h.1, h.2]

theorem stageOne_zeroMarker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel x) = x)
    (Pst : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hPstQ : ∀ z, Pst z ∈ gafStageQ P.toLocalChartFamily P.zero 0) {sg : ℝ} (hsg : 0 < sg)
    (hnear : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg * ρ (sel x)), ∀ q,
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (Pst z) = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 512)
    (hcum : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) Pst
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
        cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c * ρ q) :
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) Pst
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q)) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0) Pst
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have hdat := gafMarker_data P hΛ hΔ hLΛ hσs hσs1
  have hin := gafStage_marker_inputs P hΔ hΛ hLΛ 0 sel hsel
  have hloc0 := stageOne_loc P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
  have key := DifferentialGeometry.Geometry.Metric.stage_markers_one
    (fun a => blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a))
    (fun _ => norm_blockMarkerCLM_le _) (fun a => ρ (cgpMarkerCentre P.toLocalChartFamily a))
    (fun _ => hρ _) ρ (cgpMarkerCutoff P.toLocalChartFamily) hdat.1
    (cgpGlobalMap P.toLocalChartFamily P.zero) hdat.2.1 hdat.2.2
    (gafStageQ P.toLocalChartFamily P.zero 0) Pst hPstQ
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P)) hin.1 (gafCloud P.toLocalChartFamily P.zero 0) sel hin.2.1
    hin.2.2.1 hin.2.2.2 hsg (fun q hq => hloc0 q (subset_tsupport _
      (Function.mem_support.mpr (by convert hq using 2)))) hnear hc0 hc
    (fun q => by convert hcum q using 1)
  refine ⟨fun q a ha => ?_, fun a p hp z hz => ?_⟩
  · convert key.1 q a ha using 2
  · convert key.2 a p hp z hz using 2

theorem edge_slim_marker_bound_of_cutoff_eq_zero
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hZM : ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (f p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) :
    (∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) ∧
    ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32 :=
  ⟨fun j p h => hZM (.inr (.inr j)) p h, fun j p h => hZM (.inr (.inl j)) p h⟩

local instance instMetricSpaceNStageChain
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNStageChain
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCStageChain
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem stageTwo_zeroMarker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    (P₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₀ : ∀ z, P₀ z ∈ gafStageQ P.toLocalChartFamily P.zero 0)
    {sg₀ : ℝ} (hsg₀ : 0 < sg₀)
    (hnear₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₀ z) = 0)
    (sel₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    (P₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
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
  have key := DifferentialGeometry.Geometry.Metric.stage_markers_two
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
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    (P₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₀ : ∀ z, P₀ z ∈ gafStageQ P.toLocalChartFamily P.zero 0)
    {sg₀ : ℝ} (hsg₀ : 0 < sg₀)
    (hnear₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₀ z) = 0)
    (sel₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    (P₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hP₁ : ∀ z, P₁ z ∈ gafStageQ P.toLocalChartFamily P.zero 1)
    {sg₁ : ℝ} (hsg₁ : 0 < sg₁)
    (hnear₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)), ∀ q, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero q) = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
        blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (P₁ z) = 0)
    (sel₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₂ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel₂ x) = x)
    (P₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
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
  have key := DifferentialGeometry.Geometry.Metric.stage_markers_three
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

theorem core_stageOne
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane₀ x ≤ gafStageQ P.toLocalChartFamily P.zero 0)
    (hpp₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₀ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    {c₀ : ℝ} (hv₁ : 5 / 3 * Ξ₀ * sg₀ < c₀) (hc₀ : c₀ ≤ 1 / 512) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) ∧
    (∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c₀ * ρ p) ∧
    (∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        (5 / 3 * Ξ₀ * sg₀ * gafCutoffConstant * gafDerivativeBound +
        Ξ₀ * gafDerivativeBound + eg₀) *
          Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) q) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have hpk := gafStage_package P hΔ hΛ hLΛ 0 sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ plane₀ hplaneQ₀ hpp₀ a₀
    hsm₀ hab₀
  have hstep := stageOne_step P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ plane₀
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
    hΞ₀.le hsg₀ heg₀ hpk.2.2.1 hpk.2.2.2.1 hrank₀
  have hval := fun p => (hstep p).1
  have hderiv := fun p w => (hstep p).2.2 w
  have hsmooth : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) := by
    have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
      rw [mul_comm Λ (1000000 * Δ)]
      exact hLΛ.le.trans (by norm_num)
    have hcut := stageOne_sourceCutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1
    have hder := derivative_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT
      ⟨hσs, by linarith only [hσs1]⟩ hσc hγc hεr
    have hratio := gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ hsmall 0
      sel₀ hsel₀
    have hE : (0 : ℝ) ≤ 3 * sg₀ / 10 := by positivity
    refine contMDiff_comp_of_contDiffAt hder.1 fun p => ?_
    exact stage_step_contDiffAt_point (gafStageQ P.toLocalChartFamily P.zero 0)
      (gafCloud P.toLocalChartFamily P.zero 0) sel₀ ρ
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y)) _ hsg₀ hE
      hpk.2.1 (cgpGlobalMap P.toLocalChartFamily P.zero)
      (cgpGlobalMap P.toLocalChartFamily P.zero) (hρ p)
      (stageOne_loc P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 p) hratio (by simp)
      (fun _ => hcut.1.contDiffAt)
  have hpos : 0 < 5 / 3 * Ξ₀ * sg₀ := by positivity
  have hcum : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₀ * ρ q := fun q =>
    (hval q).trans (mul_le_mul_of_nonneg_right hv₁.le (hρ q).le)
  have hzm := stageOne_zeroMarker P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₀ hsel₀
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
    hpk.1 hsg₀ hpk.2.2.2.2
    (hpos.trans hv₁).le hc₀ hcum
  exact ⟨hsmooth, fun p => (hval p).trans_lt (mul_lt_mul_of_pos_right hv₁ (hρ p)), hderiv,
    hzm.1, hzm.2⟩

theorem stageTwo_smooth
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel x) = x)
    (Pst : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {sg E : ℝ} (hsg : 0 < sg) (hE : E ≤ 3 * sg / 10) (hEκ : E ≤ 4 * gafKappa / 5)
    (hPsm : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg * ρ (sel x)),
      ContDiffAt ℝ ∞ Pst z)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ f)
    (hprior : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hZM : ∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) Pst
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘ f) := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith
  have hpert : ∀ q, ‖f q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤
      4 * gafKappa / 5 * ρ q := fun q =>
    (hprior q).trans (mul_le_mul_of_nonneg_right hEκ (hρ q).le)
  have hcut := stageTwo_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM
  have hratio := gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ hsmall 1 sel
    hsel
  have hopen : IsOpen {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} :=
    isOpen_lt continuous_const (gafScaleMarker P.toLocalChartFamily P.zero).continuous
  refine contMDiff_comp_of_contDiffAt hf fun p => ?_
  have hseg := hcut.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • f p = f p := by
    simp
  rw [h1] at hseg
  exact stage_step_contDiffAt_point (gafStageQ P.toLocalChartFamily P.zero 1)
    (gafCloud P.toLocalChartFamily P.zero 1) sel ρ Pst _ hsg hE hPsm
    (cgpGlobalMap P.toLocalChartFamily P.zero) f (hρ p)
    (stageTwo_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM p).1
    hratio (hprior p) (fun _ => hcut.1.contDiffAt (hopen.mem_nhds hseg.1))


theorem core_stageTwo
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane₀ x ≤ gafStageQ P.toLocalChartFamily P.zero 0)
    (hpp₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₀ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (sel₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    {Ξ₁ sg₁ eg₁ : ℝ} (hsg₁ : 0 < sg₁) (hΞ₁ : 0 < Ξ₁) (hmo₁ : 128 * Ξ₁⁻¹ * sg₁ ≤ 1 / 5)
    (heg₁ : 0 ≤ eg₁)
    (plane₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      plane₁ x ≤ gafStageQ P.toLocalChartFamily P.zero 1)
    (hpp₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₁ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane₁ x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg₁)
    (a₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₁ : ContDiffOn ℝ ∞ a₁ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ball x (sg₁ * ρ (sel₁ x))))
    (hab₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)),
      ‖a₁ z - (x + (plane₁ x).starProjection (z - x))‖ ≤ Ξ₁ * (sg₁ * ρ (sel₁ x)) ∧
      DifferentiableAt ℝ a₁ z ∧ ‖fderiv ℝ a₁ z - (plane₁ x).starProjection‖ ≤ Ξ₁ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 1,
          (closedBall i (80 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ i))) ∩
            ball x (8 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₁ i ≤ Kkᗮ) →
        Kk.starProjection (a₁ z) = c)
    {c₀ : ℝ} (hv₁ : 5 / 3 * Ξ₀ * sg₀ < c₀) (hc₀ : c₀ ≤ 1 / 512)
    (hd₁ : (5 / 3 * Ξ₀ * sg₀ * gafCutoffConstant * gafDerivativeBound +
        Ξ₀ * gafDerivativeBound + eg₀) < c₀)
    (hc₀κ : c₀ ≤ 4 * gafKappa / 5) (hc₀s : c₀ ≤ 3 * sg₁ / 10) {c₁ : ℝ}
    (hv₂ : (c₀ + (5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀)) < c₁) (hc₁ : c₁ ≤ 1 / 512) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) ∧
    (∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c₁ * ρ p) ∧
    (∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        ((5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀) * gafCutoffConstant * (gafDerivativeBound + c₀) +
        Ξ₁ * (gafDerivativeBound + c₀) + eg₁ + 2 * c₀) *
          Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) q) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have h1 := core_stageOne P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀ hv₁ hc₀
  have hpk₀ := gafStage_package P hΔ hΛ hLΛ 0 sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ plane₀
    hplaneQ₀ hpp₀ a₀ hsm₀ hab₀
  have hpk₁ := gafStage_package P hΔ hΛ hLΛ 1 sel₁ hsel₁ hsg₁ hΞ₁ hmo₁ plane₁
    hplaneQ₁ hpp₁ a₁ hsm₁ hab₁
  have hpos : 0 < 5 / 3 * Ξ₀ * sg₀ := by positivity
  have hc₀0 : 0 ≤ c₀ := (hpos.trans hv₁).le
  have hc₁0 : 0 ≤ c₁ := le_of_lt (lt_of_le_of_lt (by positivity) hv₂)
  have hprior : ∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ c₀ * ρ p := fun p => (h1.2.1 p).le
  have hpriorD : ∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        c₀ * Real.sqrt (g.inner p w w) := fun p w =>
    (h1.2.2.1 p w).trans (mul_le_mul_of_nonneg_right hd₁.le (Real.sqrt_nonneg _))
  have hZM : ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 :=
    fun a p hp => h1.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _)
  have hfam := edge_slim_marker_bound_of_cutoff_eq_zero P _ hZM
  have hstep := stageTwo_step P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₁ hsel₁ plane₁
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
    hΞ₁.le hsg₁ heg₁ hc₀0 hc₀s hc₀κ hc₀0 hpk₁.2.2.1 hpk₁.2.2.2.1 hrank₁ _
    (fun p => (h1.1 p).mdifferentiableAt (by simp)) hprior hpriorD hfam.1
  have hval := fun p => (hstep p).1
  have hderiv := fun p w => (hstep p).2.2 w
  have hsm := stageTwo_smooth P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₁ hsel₁
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
    hsg₁ hc₀s hc₀κ hpk₁.2.1 _ h1.1 hprior hfam.1
  have hcum₂ : ∀ q, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
         (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
         (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
           (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) q -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₁ * ρ q := fun q =>
    (hval q).trans (mul_le_mul_of_nonneg_right hv₂.le (hρ q).le)
  have hz := stageTwo_zeroMarker P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₀ hsel₀
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
    hpk₀.1 hsg₀ hpk₀.2.2.2.2 sel₁ hsel₁
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
    hpk₁.1 hsg₁ hpk₁.2.2.2.2 hc₀0 hc₀ hc₀κ hc₀s hc₁0 hc₁
    (fun q => by simpa only [Function.comp_apply] using hprior q)
    (fun q => by simpa only [Function.comp_apply] using hcum₂ q)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hsm
  · exact fun p => (hval p).trans_lt (mul_lt_mul_of_pos_right hv₂ (hρ p))
  · exact hderiv
  · simpa only [Function.comp_apply] using hz.2.1
  · simpa only [Function.comp_apply] using hz.2.2

theorem stageThree_smooth
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel x) = x)
    (Pst : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {sg E : ℝ} (hsg : 0 < sg) (hE : E ≤ 3 * sg / 10) (hEκ : E ≤ 4 * gafKappa / 5)
    (hPsm : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg * ρ (sel x)),
      ContDiffAt ℝ ∞ Pst z)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ f)
    (hprior : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hZM : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) Pst
        (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘ f) := by
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith
  have hpert : ∀ q, ‖f q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤
      4 * gafKappa / 5 * ρ q := fun q =>
    (hprior q).trans (mul_le_mul_of_nonneg_right hEκ (hρ q).le)
  have hcut := stageThree_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM
  have hratio := gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ hsmall 2 sel
    hsel
  refine contMDiff_comp_of_contDiffAt hf fun p => ?_
  exact stage_step_contDiffAt_point (gafStageQ P.toLocalChartFamily P.zero 2)
    (gafCloud P.toLocalChartFamily P.zero 2) sel ρ Pst _ hsg hE hPsm
    (cgpGlobalMap P.toLocalChartFamily P.zero) f (hρ p)
    (stageThree_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM p).1
    hratio (hprior p) (fun _ => hcut.1.contDiffAt)


theorem core_stageThree
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane₀ x ≤ gafStageQ P.toLocalChartFamily P.zero 0)
    (hpp₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₀ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (sel₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    {Ξ₁ sg₁ eg₁ : ℝ} (hsg₁ : 0 < sg₁) (hΞ₁ : 0 < Ξ₁) (hmo₁ : 128 * Ξ₁⁻¹ * sg₁ ≤ 1 / 5)
    (heg₁ : 0 ≤ eg₁)
    (plane₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      plane₁ x ≤ gafStageQ P.toLocalChartFamily P.zero 1)
    (hpp₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₁ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane₁ x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg₁)
    (a₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₁ : ContDiffOn ℝ ∞ a₁ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ball x (sg₁ * ρ (sel₁ x))))
    (hab₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)),
      ‖a₁ z - (x + (plane₁ x).starProjection (z - x))‖ ≤ Ξ₁ * (sg₁ * ρ (sel₁ x)) ∧
      DifferentiableAt ℝ a₁ z ∧ ‖fderiv ℝ a₁ z - (plane₁ x).starProjection‖ ≤ Ξ₁ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 1,
          (closedBall i (80 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ i))) ∩
            ball x (8 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₁ i ≤ Kkᗮ) →
        Kk.starProjection (a₁ z) = c)
    (sel₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₂ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel₂ x) = x)
    {Ξ₂ sg₂ eg₂ : ℝ} (hsg₂ : 0 < sg₂) (hΞ₂ : 0 < Ξ₂) (hmo₂ : 128 * Ξ₂⁻¹ * sg₂ ≤ 1 / 5)
    (heg₂ : 0 ≤ eg₂)
    (plane₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      plane₂ x ≤ gafStageQ P.toLocalChartFamily P.zero 2)
    (hpp₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₂ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v -
            ((plane₂ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero))
                q) v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₂ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₂ : ContDiffOn ℝ ∞ a₂ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ball x (sg₂ * ρ (sel₂ x))))
    (hab₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg₂ * ρ (sel₂ x)),
      ‖a₂ z - (x + (plane₂ x).starProjection (z - x))‖ ≤ Ξ₂ * (sg₂ * ρ (sel₂ x)) ∧
      DifferentiableAt ℝ a₂ z ∧ ‖fderiv ℝ a₂ z - (plane₂ x).starProjection‖ ≤ Ξ₂ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 2,
          (closedBall i (80 * Ξ₂⁻¹ * (sg₂ * ρ (sel₂ i))) ∩
            ball x (8 * Ξ₂⁻¹ * (sg₂ * ρ (sel₂ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₂ i ≤ Kkᗮ) →
        Kk.starProjection (a₂ z) = c)
    {c₀ : ℝ} (hv₁ : 5 / 3 * Ξ₀ * sg₀ < c₀) (hc₀ : c₀ ≤ 1 / 512)
    (hd₁ : (5 / 3 * Ξ₀ * sg₀ * gafCutoffConstant * gafDerivativeBound +
        Ξ₀ * gafDerivativeBound + eg₀) < c₀)
    (hc₀κ : c₀ ≤ 4 * gafKappa / 5) (hc₀s : c₀ ≤ 3 * sg₁ / 10) {c₁ : ℝ}
    (hv₂ : (c₀ + (5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀)) < c₁) (hc₁ : c₁ ≤ 1 / 512)
    (hd₂ : ((5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀) * gafCutoffConstant * (gafDerivativeBound + c₀) +
        Ξ₁ * (gafDerivativeBound + c₀) + eg₁ + 2 * c₀) < c₁)
    (hc₁κ : c₁ ≤ 4 * gafKappa / 5) (hc₁s : c₁ ≤ 3 * sg₂ / 10) {c₂ : ℝ}
    (hv₃ : (c₁ + (5 / 3 * Ξ₂ * sg₂ + (1 + Ξ₂) * c₁)) < c₂) (hc₂ : c₂ ≤ 1 / 512) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) ∧
    (∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c₂ * ρ p) ∧
    (∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        ((5 / 3 * Ξ₂ * sg₂ + (1 + Ξ₂) * c₁) * gafCutoffConstant * (gafDerivativeBound + c₁) +
        Ξ₂ * (gafDerivativeBound + c₁) + eg₂ + 2 * c₁) *
          Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) q) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have h1 := core_stageOne P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀ hv₁ hc₀
  have h2 := core_stageTwo P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀
    sel₁ hsel₁ hsg₁ hΞ₁ hmo₁ heg₁ plane₁ hplaneQ₁ hpp₁ hrank₁ a₁ hsm₁ hab₁
    hv₁ hc₀ hd₁ hc₀κ hc₀s hv₂ hc₁
  have hpk₀ := gafStage_package P hΔ hΛ hLΛ 0 sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ plane₀
    hplaneQ₀ hpp₀ a₀ hsm₀ hab₀
  have hpk₁ := gafStage_package P hΔ hΛ hLΛ 1 sel₁ hsel₁ hsg₁ hΞ₁ hmo₁ plane₁
    hplaneQ₁ hpp₁ a₁ hsm₁ hab₁
  have hpk₂ := gafStage_package P hΔ hΛ hLΛ 2 sel₂ hsel₂ hsg₂ hΞ₂ hmo₂ plane₂
    hplaneQ₂ hpp₂ a₂ hsm₂ hab₂
  have hpos : 0 < 5 / 3 * Ξ₀ * sg₀ := by positivity
  have hc₀0 : 0 ≤ c₀ := (hpos.trans hv₁).le
  have hc₁0 : 0 ≤ c₁ := le_of_lt (lt_of_le_of_lt (by positivity) hv₂)
  have hc₂0 : 0 ≤ c₂ := le_of_lt (lt_of_le_of_lt (by positivity) hv₃)
  have hprior : ∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ c₁ * ρ p := fun p => (h2.2.1 p).le
  have hpriorD : ∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        c₁ * Real.sqrt (g.inner p w w) := fun p w =>
    (h2.2.2.1 p w).trans (mul_le_mul_of_nonneg_right hd₂.le (Real.sqrt_nonneg _))
  have hZM : ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 :=
    fun a p hp => h2.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _)
  have hfam := edge_slim_marker_bound_of_cutoff_eq_zero P _ hZM
  have hstep := stageThree_step P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₂ hsel₂ plane₂
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
    hΞ₂.le hsg₂ heg₂ hc₁0 hc₁s hc₁κ hc₁0 hpk₂.2.2.1 hpk₂.2.2.2.1 hrank₂ _
    (fun p => (h2.1 p).mdifferentiableAt (by simp)) hprior hpriorD hfam.2
  have hval := fun p => (hstep p).1
  have hderiv := fun p w => (hstep p).2.2 w
  have hsm := stageThree_smooth P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₂ hsel₂
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
    hsg₂ hc₁s hc₁κ hpk₂.2.1 _ h2.1 hprior hfam.2
  have hcum₁ : ∀ q, ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero q) -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₀ * ρ q := fun q => (h1.2.1 q).le
  have hcum₃ : ∀ q, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) q -
      cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ c₂ * ρ q := fun q =>
    (hval q).trans (mul_le_mul_of_nonneg_right hv₃.le (hρ q).le)
  have hz := stageThree_zeroMarker P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 sel₀ hsel₀
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
    hpk₀.1 hsg₀ hpk₀.2.2.2.2 sel₁ hsel₁
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
    hpk₁.1 hsg₁ hpk₁.2.2.2.2 sel₂ hsel₂
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
    hpk₂.1 hsg₂ hpk₂.2.2.2.2 hc₀0 hc₀ hc₀κ hc₀s hc₁0 hc₁ hc₁κ hc₁s hc₂0 hc₂ hcum₁
    (fun q => by simpa only [Function.comp_apply] using hprior q)
    (fun q => by simpa only [Function.comp_apply] using hcum₃ q)
  refine ⟨hsm, fun p => (hval p).trans_lt (mul_lt_mul_of_pos_right hv₃ (hρ p)), hderiv,
    fun q a ha => ?_, fun a p hp z hz' => hz.2.2.2 a p hp z ?_⟩
  · simpa only [Function.comp_apply] using hz.2.2.1 q a ha
  · simpa only [Function.comp_apply] using hz'

theorem core_kernel
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane₀ x ≤ gafStageQ P.toLocalChartFamily P.zero 0)
    (hpp₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₀ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (sel₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    {Ξ₁ sg₁ eg₁ : ℝ} (hsg₁ : 0 < sg₁) (hΞ₁ : 0 < Ξ₁) (hmo₁ : 128 * Ξ₁⁻¹ * sg₁ ≤ 1 / 5)
    (heg₁ : 0 ≤ eg₁)
    (plane₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      plane₁ x ≤ gafStageQ P.toLocalChartFamily P.zero 1)
    (hpp₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₁ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane₁ x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg₁)
    (a₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₁ : ContDiffOn ℝ ∞ a₁ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ball x (sg₁ * ρ (sel₁ x))))
    (hab₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)),
      ‖a₁ z - (x + (plane₁ x).starProjection (z - x))‖ ≤ Ξ₁ * (sg₁ * ρ (sel₁ x)) ∧
      DifferentiableAt ℝ a₁ z ∧ ‖fderiv ℝ a₁ z - (plane₁ x).starProjection‖ ≤ Ξ₁ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 1,
          (closedBall i (80 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ i))) ∩
            ball x (8 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₁ i ≤ Kkᗮ) →
        Kk.starProjection (a₁ z) = c)
    (sel₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₂ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel₂ x) = x)
    {Ξ₂ sg₂ eg₂ : ℝ} (hsg₂ : 0 < sg₂) (hΞ₂ : 0 < Ξ₂) (hmo₂ : 128 * Ξ₂⁻¹ * sg₂ ≤ 1 / 5)
    (heg₂ : 0 ≤ eg₂)
    (plane₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      plane₂ x ≤ gafStageQ P.toLocalChartFamily P.zero 2)
    (hpp₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₂ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v -
            ((plane₂ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero))
                q) v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₂ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₂ : ContDiffOn ℝ ∞ a₂ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ball x (sg₂ * ρ (sel₂ x))))
    (hab₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg₂ * ρ (sel₂ x)),
      ‖a₂ z - (x + (plane₂ x).starProjection (z - x))‖ ≤ Ξ₂ * (sg₂ * ρ (sel₂ x)) ∧
      DifferentiableAt ℝ a₂ z ∧ ‖fderiv ℝ a₂ z - (plane₂ x).starProjection‖ ≤ Ξ₂ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 2,
          (closedBall i (80 * Ξ₂⁻¹ * (sg₂ * ρ (sel₂ i))) ∩
            ball x (8 * Ξ₂⁻¹ * (sg₂ * ρ (sel₂ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₂ i ≤ Kkᗮ) →
        Kk.starProjection (a₂ z) = c)
    {c₀ : ℝ} (hv₁ : 5 / 3 * Ξ₀ * sg₀ < c₀) (hc₀ : c₀ ≤ 1 / 512)
    (hd₁ : (5 / 3 * Ξ₀ * sg₀ * gafCutoffConstant * gafDerivativeBound +
        Ξ₀ * gafDerivativeBound + eg₀) < c₀)
    (hc₀κ : c₀ ≤ 4 * gafKappa / 5) (hc₀s : c₀ ≤ 3 * sg₁ / 10) {c₁ : ℝ}
    (hv₂ : (c₀ + (5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀)) < c₁) (hc₁ : c₁ ≤ 1 / 512)
    (hd₂ : ((5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀) * gafCutoffConstant * (gafDerivativeBound + c₀) +
        Ξ₁ * (gafDerivativeBound + c₀) + eg₁ + 2 * c₀) < c₁)
    (hc₁κ : c₁ ≤ 4 * gafKappa / 5) (hc₁s : c₁ ≤ 3 * sg₂ / 10) {c₂ : ℝ}
    (hv₃ : (c₁ + (5 / 3 * Ξ₂ * sg₂ + (1 + Ξ₂) * c₁)) < c₂) (hc₂ : c₂ ≤ 1 / 512)
    (hd₃ : ((5 / 3 * Ξ₂ * sg₂ + (1 + Ξ₂) * c₁) * gafCutoffConstant * (gafDerivativeBound + c₁) +
        Ξ₂ * (gafDerivativeBound + c₁) + eg₂ + 2 * c₁) < c₂) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) ∧
    (∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c₀ * ρ p) ∧
    (∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c₁ * ρ p) ∧
    (∀ p, ‖(adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c₂ * ρ p) ∧
    (∃ Hd : ℝ, Hd < c₀ ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        Hd * Real.sqrt (g.inner p w w)) ∧
    (∃ Hd : ℝ, Hd < c₁ ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        Hd * Real.sqrt (g.inner p w w)) ∧
    (∃ Hd : ℝ, Hd < c₂ ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        Hd * Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) q) = 0) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  have h1 := core_stageOne P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀ hv₁ hc₀
  have h2 := core_stageTwo P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀
    sel₁ hsel₁ hsg₁ hΞ₁ hmo₁ heg₁ plane₁ hplaneQ₁ hpp₁ hrank₁ a₁ hsm₁ hab₁
    hv₁ hc₀ hd₁ hc₀κ hc₀s hv₂ hc₁
  have h3 := core_stageThree P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀
    sel₁ hsel₁ hsg₁ hΞ₁ hmo₁ heg₁ plane₁ hplaneQ₁ hpp₁ hrank₁ a₁ hsm₁ hab₁
    sel₂ hsel₂ hsg₂ hΞ₂ hmo₂ heg₂ plane₂ hplaneQ₂ hpp₂ hrank₂ a₂ hsm₂ hab₂
    hv₁ hc₀ hd₁ hc₀κ hc₀s hv₂ hc₁ hd₂ hc₁κ hc₁s hv₃ hc₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h1.1
  · exact h2.1
  · exact h3.1
  · exact h1.2.1
  · exact h2.2.1
  · exact h3.2.1
  · exact ⟨5 / 3 * Ξ₀ * sg₀ * gafCutoffConstant * gafDerivativeBound +
      Ξ₀ * gafDerivativeBound + eg₀, hd₁, h1.2.2.1⟩
  · exact ⟨(5 / 3 * Ξ₁ * sg₁ + (1 + Ξ₁) * c₀) * gafCutoffConstant *
      (gafDerivativeBound + c₀) + Ξ₁ * (gafDerivativeBound + c₀) + eg₁ + 2 * c₀,
      hd₂, h2.2.2.1⟩
  · exact ⟨(5 / 3 * Ξ₂ * sg₂ + (1 + Ξ₂) * c₁) * gafCutoffConstant *
      (gafDerivativeBound + c₁) + Ξ₂ * (gafDerivativeBound + c₁) + eg₂ + 2 * c₁,
      hd₃, h3.2.2.1⟩
  · exact h1.2.2.2.1
  · exact h2.2.2.2.1
  · exact h3.2.2.2.1
  · exact fun a p hp => h1.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _)
  · exact fun a p hp => h2.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _)
  · exact fun a p hp => h3.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _)
  · exact h3.2.2.2.2

section Actual

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a}
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

open Classical in
theorem gafStageQ_apply_eq_zero {st : Fin 3}
    {y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)} (hy : y ∈ gafStageQ L Z st)
    {t : GlobalBlockIndex L Z} (ht : t ∉ gafStageTags L Z st) : y t = 0 := by
  obtain ⟨w, rfl⟩ := hy
  change DifferentialGeometry.Geometry.Metric.blockRestrict (gafStageTags L Z st) w t = 0
  rw [DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  simp [ht]

theorem gafStage_adjust_kept (st : Fin 3)
    (a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (ψ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    {t : GlobalBlockIndex L Z} (ht : t ∉ gafStageTags L Z st) :
    adjustmentMap (gafStageQ L Z st) (fun y => (gafStageQ L Z st).starProjection (a y)) ψ z t =
      z t := by
  have h := gafStageQ_apply_eq_zero L Z (adjustmentMap_starProjection_sub_mem _ a ψ z) ht
  rwa [PiLp.sub_apply, sub_eq_zero] at h

theorem gafStage_kept_tags :
    cgpScaleTag L Z ∉ gafStageTags L Z 1 ∧ cgpScaleTag L Z ∉ gafStageTags L Z 2 ∧
    cgpEdgeTag L Z ∉ gafStageTags L Z 1 ∧ cgpEdgeTag L Z ∉ gafStageTags L Z 2 ∧
    (∀ j : L.circle.finite_centres.toFinset, (.inl j : GlobalBlockIndex L Z) ∉ gafStageTags L Z 1 ∧
      (.inl j : GlobalBlockIndex L Z) ∉ gafStageTags L Z 2) ∧
    (∀ j : L.edge.finite_centres.toFinset,
      (.inr (.inr (.inl j)) : GlobalBlockIndex L Z) ∉ gafStageTags L Z 2) ∧
    ∀ t, t ∉ gafStageTags L Z 1 → t ∉ gafStageTags L Z 2 := by
  have h2 : ∀ t, t ∈ gafStageTags L Z 1 ↔ cgpInEdgeProjectionTags L Z t = true := fun t => by
    change t ∈ cgpEdgeProjectionTags L Z ↔ _
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have h3 : ∀ t, t ∈ gafStageTags L Z 2 ↔ cgpInSlimProjectionTags L Z t = true := fun t => by
    change t ∈ cgpSlimProjectionTags L Z ↔ _
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun j => ⟨fun h => ?_, fun h => ?_⟩,
    fun j h => ?_, fun t ht h => ht ?_⟩
  · exact absurd ((h2 _).mp h) (by simp [cgpInEdgeProjectionTags])
  · exact absurd ((h3 _).mp h) (by simp [cgpInSlimProjectionTags])
  · exact absurd ((h2 _).mp h) (by simp [cgpInEdgeProjectionTags])
  · exact absurd ((h3 _).mp h) (by simp [cgpInSlimProjectionTags])
  · exact absurd ((h2 _).mp h) (by simp [cgpInEdgeProjectionTags])
  · exact absurd ((h3 _).mp h) (by simp [cgpInSlimProjectionTags])
  · exact absurd ((h3 _).mp h) (by simp [cgpInSlimProjectionTags])
  · rw [h2]
    have h' := (h3 _).mp h
    rcases t with t | t | t | t | t <;> simp_all [cgpInEdgeProjectionTags, cgpInSlimProjectionTags]

theorem gafScale_exit {c₀ : ℝ} (hc₀ : c₀ ≤ 1)
    (g₁ E : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hg₁ : ∀ p, ‖g₁ p - cgpGlobalMap L Z p‖ < c₀ * ρ p)
    (hkeep : ∀ p, E p (cgpScaleTag L Z) = g₁ p (cgpScaleTag L Z)) (p : X) :
    gafScaleMarker L Z (E p) = gafScaleMarker L Z (g₁ p) ∧
      |gafScaleMarker L Z (E p) - ρ p| < c₀ * ρ p ∧ 0 < gafScaleMarker L Z (E p) := by
  have hEq : gafScaleMarker L Z (E p) = gafScaleMarker L Z (g₁ p) := by
    change (E p (cgpScaleTag L Z)).snd = (g₁ p (cgpScaleTag L Z)).snd
    rw [hkeep p]
  have hF : gafScaleMarker L Z (cgpGlobalMap L Z p) = ρ p := cgpGlobalMap_scale L Z p
  have hlin : |gafScaleMarker L Z (g₁ p) - ρ p| < c₀ * ρ p := by
    have hsub : gafScaleMarker L Z (g₁ p) - ρ p =
        gafScaleMarker L Z (g₁ p - cgpGlobalMap L Z p) := by rw [map_sub, hF]
    rw [hsub]
    refine lt_of_le_of_lt ?_ (hg₁ p)
    have h1 := (gafScaleMarker L Z).le_opNorm (g₁ p - cgpGlobalMap L Z p)
    have h2 : ‖gafScaleMarker L Z‖ ≤ 1 := norm_blockMarkerCLM_le _
    rw [Real.norm_eq_abs] at h1
    nlinarith [norm_nonneg (g₁ p - cgpGlobalMap L Z p)]
  refine ⟨hEq, hEq ▸ hlin, ?_⟩
  rw [hEq]
  have := (abs_lt.mp hlin).1
  nlinarith [hρ p]

open Classical in
theorem gafStageOne_scale_blend
    (a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (ψ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → ℝ) (p : X) :
    gafScaleMarker L Z (adjustmentMap (gafStageQ L Z 0)
        (fun y => (gafStageQ L Z 0).starProjection (a y)) ψ (cgpGlobalMap L Z p)) =
      (1 - ψ (cgpGlobalMap L Z p)) * ρ p +
        ψ (cgpGlobalMap L Z p) * gafScaleMarker L Z (a (cgpGlobalMap L Z p)) := by
  have hid : ∀ y, (gafStageQ L Z 0).starProjection y = y := fun y => by
    rw [gafStageQ_starProjection]
    change DifferentialGeometry.Geometry.Metric.blockRestrict Finset.univ y = y
    rw [DifferentialGeometry.Geometry.Metric.blockRestrict_univ]
    rfl
  rw [adjustmentMap_apply, hid, hid, map_add, map_smul, map_sub, smul_eq_mul]
  have hF : gafScaleMarker L Z (cgpGlobalMap L Z p) = ρ p := cgpGlobalMap_scale L Z p
  rw [hF]
  ring

end Actual

theorem gafStage_cutoff_empty
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V) :
    (P.circle.centres = ∅ → ∀ z,
      markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P) z = 0) ∧
    (P.edge.centres = ∅ → ∀ z, gafStageTwoCutoff P.toLocalChartFamily P.zero z = 0) ∧
    (P.slim.centres = ∅ → ∀ z, gafStageThreeCutoff P.toLocalChartFamily P.zero z = 0) := by
  refine ⟨fun h z => ?_, fun h z => ?_, fun h z => ?_⟩
  · have : IsEmpty P.circle.finite_centres.toFinset :=
      ⟨fun j => by simpa [h] using (Set.Finite.mem_toFinset _).mp j.2⟩
    rw [markerLocalitySourceCutoff, Finset.univ_eq_empty, Finset.sum_empty]
    exact cfsRamp_eq_zero (fun t ht => edgeTransition_eq_zero ht) (by norm_num) (by norm_num)
  · have : IsEmpty P.edge.finite_centres.toFinset :=
      ⟨fun j => by simpa [h] using (Set.Finite.mem_toFinset _).mp j.2⟩
    rw [gafStageTwoCutoff, cfsBufferedEdgeCutoff, Finset.univ_eq_empty, Finset.sum_empty]
    exact cfsRamp_eq_zero (fun t ht => edgeTransition_eq_zero ht) (by norm_num) (by norm_num)
  · have : IsEmpty P.slim.finite_centres.toFinset :=
      ⟨fun j => by simpa [h] using (Set.Finite.mem_toFinset _).mp j.2⟩
    rw [gafStageThreeCutoff, cfsUniformAxisCutoff, Finset.univ_eq_empty, Finset.sum_empty]
    exact cfsRamp_eq_zero (fun t ht => edgeTransition_eq_zero ht) (by norm_num) (by norm_num)

theorem core_scale_exit
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (hplaneQ₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane₀ x ≤ gafStageQ P.toLocalChartFamily P.zero 0)
    (hpp₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane₀ x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (a₁ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (a₂ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {c₀ : ℝ} (hv₁ : 5 / 3 * Ξ₀ * sg₀ < c₀) (hc₀ : c₀ ≤ 1 / 512)
    (p : X) :
    gafScaleMarker P.toLocalChartFamily P.zero
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
          (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
          (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
            (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
            (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
            (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
              (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
              (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
                (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p) =
      gafScaleMarker P.toLocalChartFamily P.zero
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p) ∧
    |gafScaleMarker P.toLocalChartFamily P.zero
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
          (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
          (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
            (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
            (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
            (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
              (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
              (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
                (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p) - ρ p| <
      c₀ * ρ p ∧
    0 < gafScaleMarker P.toLocalChartFamily P.zero
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
          (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
          (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
            (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
            (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
            (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
              (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
              (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
                (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) p) ∧
    gafScaleMarker P.toLocalChartFamily P.zero
        ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) p) =
      (1 - (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P))
          (cgpGlobalMap P.toLocalChartFamily P.zero p)) * ρ p +
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P))
          (cgpGlobalMap P.toLocalChartFamily P.zero p) *
          gafScaleMarker P.toLocalChartFamily P.zero
            (a₀ (cgpGlobalMap P.toLocalChartFamily P.zero p)) := by
  have k := core_stageOne P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    sel₀ hsel₀ hsg₀ hΞ₀ hmo₀ heg₀ plane₀ hplaneQ₀ hpp₀ hrank₀ a₀ hsm₀ hab₀ hv₁ hc₀
  have ht := gafStage_kept_tags P.toLocalChartFamily P.zero
  have hkeep : ∀ q, ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
            (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (a₂ y))
            (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
            (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
              (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
              (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
              (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
                (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
                (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
                  (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero))) q)
        (cgpScaleTag P.toLocalChartFamily P.zero) =
      ((adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
            (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
            (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
              (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) q)
        (cgpScaleTag P.toLocalChartFamily P.zero) := fun q =>
    (gafStage_adjust_kept _ _ 2 _ _ _ ht.2.1).trans
      (gafStage_adjust_kept _ _ 1 _ _ _ ht.1)
  have hex := gafScale_exit P.toLocalChartFamily P.zero (hc₀.trans (by norm_num)) _ _
    k.2.1 hkeep p
  exact ⟨hex.1, hex.2.1, hex.2.2, gafStageOne_scale_blend _ _ _ _ p⟩

end

def gafStageCentres (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V) :
    Fin 3 → Set X :=
  ![P.circle.centres, P.edge.centres, P.slim.centres]

theorem gafCloud_eq_empty (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V)
    {st : Fin 3} (h : gafStageCentres P st = ∅) : gafCloud P.toLocalChartFamily P.zero st = ∅ := by
  have hcore : gafStageCore P.toLocalChartFamily P.zero st = ∅ := by
    fin_cases st
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨j, -⟩ := hp
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      simp only [gafStageCentres] at h
      simp_all
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨j, -⟩ := hp
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      simp only [gafStageCentres] at h
      simp_all
    · refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨j, -⟩ := hp
      have hj := (Set.Finite.mem_toFinset _).mp j.2
      simp only [gafStageCentres] at h
      simp_all
  simp [gafCloud, hcore]

inductive StageSlot (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V)
    (st : Fin 3) (Kj : ℕ) (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (Ξ sg cw : ℝ) : Type
  | active (O : DifferentialGeometry.Geometry.Metric.CloudManifold (gafStageDim st) Kj Ξ cw (gafCloud P.toLocalChartFamily P.zero st)
        (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => sg * ρ (sel x)) plane) :
      Collapse.StageSlot P st Kj sel plane Ξ sg cw
  | inactive (hempty : gafStageCentres P st = ∅) : Collapse.StageSlot P st Kj sel plane Ξ sg cw

namespace StageSlot

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {st : Fin 3} {Kj : ℕ} {sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X}
  {plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
    Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
  {Ξ sg cw : ℝ}

def map : StageSlot P st Kj sel plane Ξ sg cw → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex
    P.toLocalChartFamily P.zero => ℝ²) →
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
  | .active O => O.ambient
  | .inactive _ => fun y => y

theorem smooth (σ : StageSlot P st Kj sel plane Ξ sg cw) :
    ContDiffOn ℝ ∞ σ.map (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (sg * ρ (sel x)))
        := by
  cases σ with
  | active O => exact O.ambient_contDiffOn
  | inactive h =>
    rw [gafCloud_eq_empty P h]
    simp

theorem bounds (σ : StageSlot P st Kj sel plane Ξ sg cw) :
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
      ‖σ.map z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * (sg * ρ (sel x)) ∧
      DifferentiableAt ℝ σ.map z ∧ ‖fderiv ℝ σ.map z - (plane x).starProjection‖ ≤ Ξ ∧
      ∀ (Kk : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
          (closedBall i (80 * Ξ⁻¹ * (sg * ρ (sel i))) ∩
            ball x (8 * Ξ⁻¹ * (sg * ρ (sel x)))).Nonempty →
          Kk.starProjection i = c ∧ plane i ≤ Kkᗮ) →
        Kk.starProjection (σ.map z) = c := by
  cases σ with
  | active O =>
    intro x hx z hz
    have hvd := O.ambient_value_deriv hx hz
    exact ⟨hvd.1, hvd.2.1, hvd.2.2, fun Kk c hc => (O.locality_of_cloud hx Kk c hc).2.2 z hz⟩
  | inactive h =>
    intro x hx
    rw [gafCloud_eq_empty P h] at hx
    exact absurd hx (Set.notMem_empty x)

theorem mean (σ : StageSlot P st Kj sel plane Ξ sg cw) :
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
      ∀ ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ,
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
          (closedBall i (80 * Ξ⁻¹ * (sg * ρ (sel i))) ∩
            ball x (8 * Ξ⁻¹ * (sg * ρ (sel x)))).Nonempty →
          plane i ≤ LinearMap.ker (ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
              ℝ²) →ₗ[ℝ] ℝ)) →
        ∀ R₀ βm : ℝ,
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
          (closedBall i (80 * Ξ⁻¹ * (sg * ρ (sel i))) ∩
            ball x (8 * Ξ⁻¹ * (sg * ρ (sel x)))).Nonempty →
          |ℓ i - R₀| ≤ βm) →
        |ℓ (σ.map z) - R₀| ≤ βm ∧ ‖ℓ.comp (fderiv ℝ σ.map z)‖ ≤ 2 * cw * βm / (sg * ρ (sel x)) := by
  cases σ with
  | active O =>
    intro x hx z hz ℓ hpl R₀ βm hβ
    exact O.scalar_mean_value_estimate_of_cloud hx ℓ hpl R₀ βm hβ z hz
  | inactive h =>
    intro x hx
    have hempty : x ∈ (∅ : Set _) := (gafCloud_eq_empty P h) ▸ hx
    exact (Set.notMem_empty x hempty).elim

end StageSlot

namespace StageChain

structure Conditions (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V)
    (Ξ Γ S eg c : Fin 3 → ℝ)
    (sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (plane : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) : Prop where
  std : 0 ≤ Λ ∧ 1 ≤ Δ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧
    0 ≤ σs ∧ σs ≤ 1 / 100 ∧ σc ∈ Icc (0 : ℝ) 1 ∧ γc ∈ Icc (0 : ℝ) 1 ∧ εr ∈ Icc (0 : ℝ) 1
  numbers : (∀ j, 0 < Ξ j ∧ 0 < S j ∧ 128 * (Ξ j)⁻¹ * S j ≤ 1 / 5 ∧ 0 ≤ eg j) ∧
    5 / 3 * Ξ 0 * S 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
    (5 / 3 * Ξ 0 * S 0 * gafCutoffConstant * gafDerivativeBound +
        Ξ 0 * gafDerivativeBound + eg 0) < c 0 ∧
    c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 3 * S 1 / 10 ∧
    (c 0 + (5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 3 * S 2 / 10 ∧
    (c 1 + (5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) < c 2
  hsel : ∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
      (sel st x) = x
  test0 : (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      Module.finrank ℝ (plane 0 x) = gafStageDim 0 ∧
        plane 0 x ≤ gafStageQ P.toLocalChartFamily P.zero 0) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 0) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
            ball x (S 0 * ρ (sel' x) / Γ 0))
          ((AffineSubspace.mk' x (plane 0 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (S 0 * ρ (sel' x) / Γ 0)) ≤ ENNReal.ofReal (Γ 0 * (S 0 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q : X, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      let Pq : TangentSpace 𝓘(ℝ, E3) q →L[ℝ] (plane 0 x) := (plane 0 x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) q)
      Function.Surjective Pq ∧
      (∀ v : TangentSpace 𝓘(ℝ, E3) q, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg 0 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v : TangentSpace 𝓘(ℝ, E3) q, (∀ k : TangentSpace 𝓘(ℝ, E3) q, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E3) q, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane 0 x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpScaleTag P.toLocalChartFamily P.zero) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane 0 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
  test1 : (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      Module.finrank ℝ (plane 1 x) = gafStageDim 1 ∧
        plane 1 x ≤ gafStageQ P.toLocalChartFamily P.zero 1) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 1) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 1 ∩
            ball x (S 1 * ρ (sel' x) / Γ 1))
          ((AffineSubspace.mk' x (plane 1 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (S 1 * ρ (sel' x) / Γ 1)) ≤ ENNReal.ofReal (Γ 1 * (S 1 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane 1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg 1) ∧
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(plane 1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
        (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
          1 / 2 ≤ ‖(plane 1 x).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
        (∀ k ∈ plane 1 x, ∃ w : TangentSpace 𝓘(ℝ, E3) q,
            (plane 1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane 1 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
  test2 : (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      Module.finrank ℝ (plane 2 x) = gafStageDim 2 ∧
        plane 2 x ≤ gafStageQ P.toLocalChartFamily P.zero 2) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 2) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 2 ∩
            ball x (S 2 * ρ (sel' x) / Γ 2))
          ((AffineSubspace.mk' x (plane 2 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (S 2 * ρ (sel' x) / Γ 2)) ≤ ENNReal.ofReal (Γ 2 * (S 2 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q : X, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
        x →
      let Pq : TangentSpace 𝓘(ℝ, E3) q →L[ℝ] (plane 2 x) := (plane 2 x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
      Function.Surjective Pq ∧
      (∀ v : TangentSpace 𝓘(ℝ, E3) q, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤
        eg 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v : TangentSpace 𝓘(ℝ, E3) q, (∀ k : TangentSpace 𝓘(ℝ, E3) q, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E3) q, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane 2 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
end StageChain

structure StageChain (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax
    τ γ δ εr e T V)
    (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) : Type where
  sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X
  plane : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
    Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
  conditions : StageChain.Conditions P Ξ Γ S eg c sel plane
  slot : ∀ st, StageSlot P st Kj (sel st) (plane st) (Ξ st) (S st) (cw st)

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem std (C : StageChain P Kj Ξ Γ S eg c cw) : type_of% C.conditions.std := C.conditions.std

theorem numbers (C : StageChain P Kj Ξ Γ S eg c cw) : type_of% C.conditions.numbers := C.conditions.numbers

theorem hsel (C : StageChain P Kj Ξ Γ S eg c cw) : type_of% C.conditions.hsel := C.conditions.hsel

theorem test0 (C : StageChain P Kj Ξ Γ S eg c cw) : type_of% C.conditions.test0 := C.conditions.test0

theorem test1 (C : StageChain P Kj Ξ Γ S eg c cw) : type_of% C.conditions.test1 := C.conditions.test1

theorem test2 (C : StageChain P Kj Ξ Γ S eg c cw) : type_of% C.conditions.test2 := C.conditions.test2

def Ψ₁ (C : StageChain P Kj Ξ Γ S eg c cw) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map y))
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P))

def Ψ₂ (C : StageChain P Kj Ξ Γ S eg c cw) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection ((C.slot 1).map y))
    (gafStageTwoCutoff P.toLocalChartFamily P.zero)

def Ψ₃ (C : StageChain P Kj Ξ Γ S eg c cw) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
    (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
    (gafStageThreeCutoff P.toLocalChartFamily P.zero)

def g₁ (C : StageChain P Kj Ξ Γ S eg c cw) : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
    P.zero => ℝ²) :=
  C.Ψ₁ ∘ cgpGlobalMap P.toLocalChartFamily P.zero

def g₂ (C : StageChain P Kj Ξ Γ S eg c cw) : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
    P.zero => ℝ²) :=
  C.Ψ₂ ∘ C.g₁

def E (C : StageChain P Kj Ξ Γ S eg c cw) : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily
    P.zero => ℝ²) :=
  C.Ψ₃ ∘ C.g₂

def scale (C : StageChain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => gafScaleMarker P.toLocalChartFamily P.zero (C.E p)

theorem g₁_eq (C : StageChain P Kj Ξ Γ S eg c cw) : C.g₁ =
    adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero := rfl

theorem g₂_eq (C : StageChain P Kj Ξ Γ S eg c cw) : C.g₂ =
    adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection ((C.slot 1).map y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) := rfl

theorem E_eq (C : StageChain P Kj Ξ Γ S eg c cw) : C.E =
    adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection ((C.slot 1).map y))
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
        (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
          (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map y))
          (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
            (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) := rfl

theorem Ψ_eq (C : StageChain P Kj Ξ Γ S eg c cw) :
    C.Ψ₁ = adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∧
    C.Ψ₂ = adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection ((C.slot 1).map y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∧
    C.Ψ₃ = adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map y))
      (gafStageThreeCutoff P.toLocalChartFamily P.zero) := ⟨rfl, rfl, rfl⟩

theorem stage_formula (C : StageChain P Kj Ξ Γ S eg c cw) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex
    P.toLocalChartFamily P.zero => ℝ²)) (p : X) :
    C.Ψ₁ z = z + (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P)) z •
      ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection ((C.slot 0).map ((gafStageQ
          P.toLocalChartFamily P.zero 0).starProjection z)) -
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection z) ∧
    C.Ψ₂ z = z + (gafStageTwoCutoff P.toLocalChartFamily P.zero) z •
      ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection ((C.slot 1).map ((gafStageQ
          P.toLocalChartFamily P.zero 1).starProjection z)) -
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) ∧
    C.Ψ₃ z = z + (gafStageThreeCutoff P.toLocalChartFamily P.zero) z •
      ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection ((C.slot 2).map ((gafStageQ
          P.toLocalChartFamily P.zero 2).starProjection z)) -
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection z) ∧
    C.g₁ p = C.Ψ₁ (cgpGlobalMap P.toLocalChartFamily P.zero p) ∧ C.g₂ p = C.Ψ₂ (C.g₁ p) ∧ C.E p =
        C.Ψ₃ (C.g₂ p) :=
  by
    have hΨ := Ψ_eq C
    have hg₁ := g₁_eq C
    have hg₂ := g₂_eq C
    have hE := E_eq C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hΨ.1, adjustmentMap_apply]
    · simp only [hΨ.2.1, adjustmentMap_apply]
    · simp only [hΨ.2.2, adjustmentMap_apply]
    · simp only [hg₁, hΨ.1, Function.comp_apply]
    · simp only [hg₂, hΨ.2.1, hg₁, Function.comp_apply]
    · simp only [hE, hΨ.2.2, hg₂, Function.comp_apply]

theorem stage_one_core (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      C.g₁ ∧
    (∀ p, ‖C.g₁ p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 0 * ρ p) ∧
    (∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      C.g₁ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        (5 / 3 * Ξ 0 * S 0 * gafCutoffConstant * gafDerivativeBound +
        Ξ 0 * gafDerivativeBound + eg 0) *
          Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (C.g₁ q) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (C.g₁ p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, hσc, hγc, hεr⟩ := C.conditions.std
  obtain ⟨hnum, hv₁, hc₀, hd₁, hc₀κ, hc₀s, hv₂, hc₁, hd₂, hc₁κ, hc₁s, hv₃, hc₂, hd₃⟩ := C.conditions.numbers
  obtain ⟨hΞ₀, hsg₀, hmo₀, heg₀⟩ := hnum 0
  have t0 := C.conditions.test0
  have k := core_stageOne P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    (C.sel 0) (C.conditions.hsel 0) hsg₀ hΞ₀ hmo₀ heg₀ (C.plane 0) (fun x hx => (t0.1 x hx).2)
    t0.2.2.2.2
    (fun x hx => (t0.2.2.1 x hx).imp fun i hi q hq => (hi q hq).2.1)
    ((C.slot 0).map) (C.slot 0).smooth (C.slot 0).bounds
    hv₁ hc₀
  rw [C.g₁_eq]
  exact k

theorem stage_two_core (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      C.g₂ ∧
    (∀ p, ‖C.g₂ p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 1 * ρ p) ∧
    (∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      C.g₂ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        ((5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant * (gafDerivativeBound + c 0) +
        Ξ 1 * (gafDerivativeBound + c 0) + eg 1 + 2 * c 0) *
          Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (C.g₂ q) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (C.g₂ p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, hσc, hγc, hεr⟩ := C.conditions.std
  obtain ⟨hnum, hv₁, hc₀, hd₁, hc₀κ, hc₀s, hv₂, hc₁, hd₂, hc₁κ, hc₁s, hv₃, hc₂, hd₃⟩ := C.conditions.numbers
  obtain ⟨hΞ₀, hsg₀, hmo₀, heg₀⟩ := hnum 0
  have t0 := C.conditions.test0
  obtain ⟨hΞ₁, hsg₁, hmo₁, heg₁⟩ := hnum 1
  have t1 := C.conditions.test1
  have k := core_stageTwo P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    (C.sel 0) (C.conditions.hsel 0) hsg₀ hΞ₀ hmo₀ heg₀ (C.plane 0) (fun x hx => (t0.1 x hx).2)
    t0.2.2.2.2
    (fun x hx => (t0.2.2.1 x hx).imp fun i hi q hq => (hi q hq).2.1)
    ((C.slot 0).map) (C.slot 0).smooth (C.slot 0).bounds
    (C.sel 1) (C.conditions.hsel 1) hsg₁ hΞ₁ hmo₁ heg₁ (C.plane 1) (fun x hx => (t1.1 x hx).2)
    t1.2.2.2
    (fun x hx => (t1.2.2.1 x hx).imp fun i hi => ⟨hi.1, fun q hq => (hi.2 q hq).1⟩)
    ((C.slot 1).map) (C.slot 1).smooth (C.slot 1).bounds
    hv₁ hc₀ hd₁ hc₀κ hc₀s hv₂ hc₁
  rw [C.g₂_eq]
  exact k

theorem stage_three_core (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      C.E ∧
    (∀ p, ‖C.E p -
      cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 2 * ρ p) ∧
    (∀ p w, ‖mvfderiv 𝓘(ℝ, E3)
      C.E p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        ((5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant * (gafDerivativeBound + c 1) +
        Ξ 2 * (gafDerivativeBound + c 1) + eg 2 + 2 * c 1) *
          Real.sqrt (g.inner p w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a)
        (C.E q) = 0) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p)
        (C.E p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, hσc, hγc, hεr⟩ := C.conditions.std
  obtain ⟨hnum, hv₁, hc₀, hd₁, hc₀κ, hc₀s, hv₂, hc₁, hd₂, hc₁κ, hc₁s, hv₃, hc₂, hd₃⟩ := C.conditions.numbers
  obtain ⟨hΞ₀, hsg₀, hmo₀, heg₀⟩ := hnum 0
  have t0 := C.conditions.test0
  obtain ⟨hΞ₁, hsg₁, hmo₁, heg₁⟩ := hnum 1
  have t1 := C.conditions.test1
  obtain ⟨hΞ₂, hsg₂, hmo₂, heg₂⟩ := hnum 2
  have t2 := C.conditions.test2
  have k := core_stageThree P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 hσc hγc hεr
    (C.sel 0) (C.conditions.hsel 0) hsg₀ hΞ₀ hmo₀ heg₀ (C.plane 0) (fun x hx => (t0.1 x hx).2)
    t0.2.2.2.2
    (fun x hx => (t0.2.2.1 x hx).imp fun i hi q hq => (hi q hq).2.1)
    ((C.slot 0).map) (C.slot 0).smooth (C.slot 0).bounds
    (C.sel 1) (C.conditions.hsel 1) hsg₁ hΞ₁ hmo₁ heg₁ (C.plane 1) (fun x hx => (t1.1 x hx).2)
    t1.2.2.2
    (fun x hx => (t1.2.2.1 x hx).imp fun i hi => ⟨hi.1, fun q hq => (hi.2 q hq).1⟩)
    ((C.slot 1).map) (C.slot 1).smooth (C.slot 1).bounds
    (C.sel 2) (C.conditions.hsel 2) hsg₂ hΞ₂ hmo₂ heg₂ (C.plane 2) (fun x hx => (t2.1 x hx).2)
    t2.2.2.2
    (fun x hx => (t2.2.2.1 x hx).imp fun i hi q hq => (hi q hq).2.1)
    ((C.slot 2).map) (C.slot 2).smooth (C.slot 2).bounds
    hv₁ hc₀ hd₁ hc₀κ hc₀s hv₂ hc₁ hd₂ hc₁κ hc₁s hv₃ hc₂
  rw [C.E_eq]
  exact k

theorem core_analytic (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.g₁ ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.g₂ ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.E ∧
    (∀ p, ‖C.g₁ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 0 * ρ p) ∧
    (∀ p, ‖C.g₂ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 1 * ρ p) ∧
    (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 2 * ρ p) ∧
    (∃ Hd : ℝ, Hd < c 0 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.g₁ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∃ Hd : ℝ, Hd < c 1 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.g₂ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∃ Hd : ℝ, Hd < c 2 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₁ q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₂ q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.E q) = 0) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₁ p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₂ p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.E p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (C.E p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  obtain ⟨-, -, -, hd₁, -, -, -, -, hd₂, -, -, -, -, hd₃⟩ := C.conditions.numbers
  have s1 := C.stage_one_core
  have s2 := C.stage_two_core
  have s3 := C.stage_three_core
  exact ⟨s1.1, s2.1, s3.1, s1.2.1, s2.2.1, s3.2.1, ⟨_, hd₁, s1.2.2.1⟩, ⟨_, hd₂, s2.2.2.1⟩,
    ⟨_, hd₃, s3.2.2.1⟩, s1.2.2.2.1, s2.2.2.2.1, s3.2.2.2.1,
    fun a p hp => s1.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _),
    fun a p hp => s2.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _),
    fun a p hp => s3.2.2.2.2 a p hp _ (right_mem_segment ℝ _ _), s3.2.2.2.2⟩

theorem stage_smooth (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.g₁ ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.g₂ ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.E :=
        by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact ⟨k1, k2, k3⟩

theorem stage_error_lt (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ p, ‖C.g₁ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 0 * ρ p) ∧
    (∀ p, ‖C.g₂ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 1 * ρ p) ∧
    (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 2 * ρ p) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact ⟨k4, k5, k6⟩

theorem stage_derivative_lt (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∃ Hd : ℝ, Hd < c 0 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.g₁ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∃ Hd : ℝ, Hd < c 1 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.g₂ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∃ Hd : ℝ, Hd < c 2 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact ⟨k7, k8, k9⟩

theorem stage_small_markers (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₁ q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₂ q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.E q) = 0) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact ⟨k10, k11, k12⟩

theorem prefix_am0 (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₁ p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₂ p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.E p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact ⟨k13, k14, k15⟩

theorem segment_am0 (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (C.E p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact k16

theorem keeps_orthogonal_coordinates (C : StageChain P Kj Ξ Γ S eg c cw) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ :
    GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    C.Ψ₁ z - z ∈ (gafStageQ P.toLocalChartFamily P.zero 0) ∧ C.Ψ₂ z - z ∈ (gafStageQ
        P.toLocalChartFamily P.zero 1) ∧ C.Ψ₃ z - z ∈ (gafStageQ P.toLocalChartFamily P.zero 2) ∧
    (gafStageQ P.toLocalChartFamily P.zero 1)ᗮ.starProjection (C.Ψ₂ z) = (gafStageQ
        P.toLocalChartFamily P.zero 1)ᗮ.starProjection z ∧
    (gafStageQ P.toLocalChartFamily P.zero 2)ᗮ.starProjection (C.Ψ₃ z) = (gafStageQ
        P.toLocalChartFamily P.zero 2)ᗮ.starProjection z ∧
    (∀ t, t ∉ gafStageTags P.toLocalChartFamily P.zero 1 → C.Ψ₂ z t = z t) ∧
    ∀ t, t ∉ gafStageTags P.toLocalChartFamily P.zero 2 → C.Ψ₃ z t = z t := by
  rw [C.Ψ_eq.1, C.Ψ_eq.2.1, C.Ψ_eq.2.2]
  have h1 := adjustmentMap_starProjection_sub_mem (gafStageQ P.toLocalChartFamily P.zero 0) (C.slot 0).map
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P)) z
  have h2 := adjustmentMap_starProjection_sub_mem (gafStageQ P.toLocalChartFamily P.zero 1) (C.slot 1).map
    (gafStageTwoCutoff P.toLocalChartFamily P.zero) z
  have h3 := adjustmentMap_starProjection_sub_mem (gafStageQ P.toLocalChartFamily P.zero 2) (C.slot 2).map
    (gafStageThreeCutoff P.toLocalChartFamily P.zero) z
  refine ⟨h1, h2, h3, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal _ h2
  · rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal _ h3
  · have h2t := gafStageQ_apply_eq_zero P.toLocalChartFamily P.zero (st := 1) h2 ht
    rwa [PiLp.sub_apply, sub_eq_zero] at h2t
  · have h3t := gafStageQ_apply_eq_zero P.toLocalChartFamily P.zero (st := 2) h3 ht
    rwa [PiLp.sub_apply, sub_eq_zero] at h3t

theorem keeps_earlier_family_blocks (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    C.E p (cgpScaleTag P.toLocalChartFamily P.zero) = C.g₁ p (cgpScaleTag P.toLocalChartFamily
        P.zero) ∧
    C.E p (cgpEdgeTag P.toLocalChartFamily P.zero) = C.g₁ p (cgpEdgeTag P.toLocalChartFamily
        P.zero) ∧
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
      C.E p (.inl j : GlobalBlockIndex P.toLocalChartFamily P.zero) = C.g₁ p (.inl j : GlobalBlockIndex
          P.toLocalChartFamily P.zero)) ∧
    ∀ j : P.toLocalChartFamily.edge.finite_centres.toFinset,
      C.E p (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) =
        C.g₂ p (.inr (.inr (.inl j)) : GlobalBlockIndex P.toLocalChartFamily P.zero) := by
  obtain ⟨hs1, hs2, he1, he2, hc, hed, -⟩ := gafStage_kept_tags P.toLocalChartFamily P.zero
  have k2 : ∀ t, t ∉ gafStageTags P.toLocalChartFamily P.zero 1 → C.g₂ p t = C.g₁ p t := fun t ht =>
    ((C.keeps_orthogonal_coordinates (C.g₁ p)).2.2.2.2.2.1 t ht)
  have k3 : ∀ t, t ∉ gafStageTags P.toLocalChartFamily P.zero 2 → C.E p t = C.g₂ p t := fun t ht =>
    ((C.keeps_orthogonal_coordinates (C.g₂ p)).2.2.2.2.2.2 t ht)
  exact ⟨(k3 _ hs2).trans (k2 _ hs1), (k3 _ he2).trans (k2 _ he1),
    fun j => (k3 _ (hc j).2).trans (k2 _ (hc j).1), fun j => k3 _ (hed j)⟩

theorem scale_eq_first_blend (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    C.scale p = gafScaleMarker P.toLocalChartFamily P.zero (C.g₁ p) ∧
    C.scale p = (1 - (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
        (gafCircleVector P)
        (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)) * ρ p +
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p) *
        gafScaleMarker P.toLocalChartFamily P.zero ((C.slot 0).map (cgpGlobalMap
            P.toLocalChartFamily P.zero p)) := by
  have hkeep : ∀ q, C.E q (cgpScaleTag P.toLocalChartFamily P.zero) = C.g₁ q (cgpScaleTag
      P.toLocalChartFamily P.zero) :=
    fun q => (C.keeps_earlier_family_blocks q).1
  have hc01 : c 0 ≤ 1 := by
    obtain ⟨-, -, hc₀, -⟩ := C.conditions.numbers
    linarith
  have hx := gafScale_exit P.toLocalChartFamily P.zero hc01 C.g₁ C.E C.stage_error_lt.1 hkeep p
  have hb := gafStageOne_scale_blend P.toLocalChartFamily P.zero (C.slot 0).map
    (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P)) p
  exact ⟨hx.1, hx.1.trans hb⟩

theorem scale_pos (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    |C.scale p - ρ p| < c 0 * ρ p ∧ 0 < C.scale p := by
  have hkeep : ∀ q, C.E q (cgpScaleTag P.toLocalChartFamily P.zero) = C.g₁ q (cgpScaleTag
      P.toLocalChartFamily P.zero) :=
    fun q => (C.keeps_earlier_family_blocks q).1
  have hc01 : c 0 ≤ 1 := by
    obtain ⟨-, -, hc₀, -⟩ := C.conditions.numbers
    linarith
  have hx := gafScale_exit P.toLocalChartFamily P.zero hc01 C.g₁ C.E C.stage_error_lt.1 hkeep p
  exact hx.2

theorem inactive_stage_id (C : StageChain P Kj Ξ Γ S eg c cw) :
    (∀ h, C.slot 0 = .inactive h → C.Ψ₁ = id) ∧ (∀ h, C.slot 1 = .inactive h → C.Ψ₂ = id) ∧
    ∀ h, C.slot 2 = .inactive h → C.Ψ₃ = id := by
  refine ⟨fun h hs => ?_, fun h hs => ?_, fun h hs => ?_⟩
  · rw [StageChain.Ψ₁, hs]
    exact adjustmentMap_starProjection_eq_id _ _
  · rw [StageChain.Ψ₂, hs]
    exact adjustmentMap_starProjection_eq_id _ _
  · rw [StageChain.Ψ₃, hs]
    exact adjustmentMap_starProjection_eq_id _ _

theorem empty_family_stage_id (C : StageChain P Kj Ξ Γ S eg c cw) :
    (P.circle.centres = ∅ → C.Ψ₁ = id) ∧ (P.edge.centres = ∅ → C.Ψ₂ = id) ∧
    (P.slim.centres = ∅ → C.Ψ₃ = id) :=
  ⟨fun h => adjustmentMap_eq_id_of_eq_zero _ _ ((gafStage_cutoff_empty P).1 h),
    fun h => adjustmentMap_eq_id_of_eq_zero _ _ ((gafStage_cutoff_empty P).2.1 h),
    fun h => adjustmentMap_eq_id_of_eq_zero _ _ ((gafStage_cutoff_empty P).2.2 h)⟩

theorem stage_id_off_support (C : StageChain P Kj Ξ Γ S eg c cw) (z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex
    P.toLocalChartFamily P.zero => ℝ²)) :
    (z ∉ tsupport (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector
        P)
      (gafCircleMarker P)) → C.Ψ₁ =ᶠ[𝓝 z] id) ∧
    (z ∉ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) → C.Ψ₂ =ᶠ[𝓝 z] id) ∧
    (z ∉ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) → C.Ψ₃ =ᶠ[𝓝 z] id) :=
  ⟨fun h => adjustmentMap_eventuallyEq_id _ _ h,
    fun h => adjustmentMap_eventuallyEq_id _ _ h,
    fun h => adjustmentMap_eventuallyEq_id _ _ h⟩

theorem stage_input_mem_tube (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    (cgpGlobalMap P.toLocalChartFamily P.zero p ∈ tsupport (markerLocalitySourceCutoff
        edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 0 ∧
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ ball ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (cgpGlobalMap
              P.toLocalChartFamily P.zero p))
        (S 0 * ρ (C.sel 0 ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    (C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1 ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
              p))
        (S 1 * ρ (C.sel 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) ∧
    (C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily
          P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 2 ∧
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈ ball ((gafStageQ
          P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero
              p))
        (S 2 * ρ (C.sel 2 ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (cgpGlobalMap
            P.toLocalChartFamily P.zero p))))) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, -, -, -⟩ := C.conditions.std
  obtain ⟨hnum, -, -, -, hc₀κ, hc₀s, -, -, -, hc₁κ, hc₁s, -, -, -⟩ := C.conditions.numbers
  obtain ⟨-, -, -, k4, k5, -, -, -, -, -, -, -, k13, k14, -, -⟩ := C.core_analytic
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    linarith
  have hpert₁ : ∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q
      :=
    fun q => (k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le)
  have hpert₂ : ∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q
      :=
    fun q => (k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁κ (hρ q).le)
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · exact ⟨stageOne_loc P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 p hp,
      mem_ball_self (mul_pos (hnum 0).2.1 (hρ _))⟩
  · have hx := (stageTwo_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _ hpert₁
      (edge_slim_marker_bound_of_cutoff_eq_zero P _ k13).1 p).1 hp
    exact ⟨hx, DifferentialGeometry.Geometry.Metric.stage_step_mem_ball (gafStageQ P.toLocalChartFamily P.zero 1) (gafCloud
        P.toLocalChartFamily P.zero 1) (C.sel 1) ρ
      (hnum 1).2.1 hc₀s (cgpGlobalMap P.toLocalChartFamily P.zero) C.g₁ (hρ p) hx
      (gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ hsmall 1 (C.sel 1)
          (C.conditions.hsel 1)) (k4 p).le⟩
  · have hx := (stageThree_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _
      hpert₂ (edge_slim_marker_bound_of_cutoff_eq_zero P _ k14).2 p).1 hp
    exact ⟨hx, DifferentialGeometry.Geometry.Metric.stage_step_mem_ball (gafStageQ P.toLocalChartFamily P.zero 2) (gafCloud
        P.toLocalChartFamily P.zero 2) (C.sel 2) ρ
      (hnum 2).2.1 hc₁s (cgpGlobalMap P.toLocalChartFamily P.zero) C.g₂ (hρ p) hx
      (gafCloud_preimage_ratio_two P.toLocalChartFamily P.zero hΔ hΛ hsmall 2 (C.sel 2)
          (C.conditions.hsel 2)) (k5 p).le⟩

theorem cutoff_bindings (C : StageChain P Kj Ξ Γ S eg c cw) :
    (ContDiff ℝ ∞ (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector
        P)
        (gafCircleMarker P)) ∧
      (∀ z, (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
          p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) →
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p) = 1) ∧
      (∀ p, cgpGlobalMap P.toLocalChartFamily P.zero p ∈ tsupport (markerLocalitySourceCutoff
          edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) →
        ∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
          p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ ≤ 13 / 2) ∧
      ∀ p, ‖fderiv ℝ (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1)
          (gafCircleVector P)
        (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)‖ ≤
        gafCutoffConstant / ρ p) ∧
    (ContDiffOn ℝ ∞ (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      (∀ z, (gafStageTwoCutoff P.toLocalChartFamily P.zero) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
          |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) = 1) ∧
      (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
        ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
          |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < gafScaleMarker P.toLocalChartFamily P.zero ((1 - t) • cgpGlobalMap P.toLocalChartFamily
            P.zero p + t • C.g₁ p) ∧
        ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
            P.toLocalChartFamily P.zero p + t • C.g₁ p)‖ ≤
          gafCutoffConstant / ρ p) ∧
    ContDiff ℝ ∞ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∧
      (∀ z, (gafStageThreeCutoff P.toLocalChartFamily P.zero) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
        (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1) ∧
      (∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
        ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
            7 * (10 ^ 5 * Δ)) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
            P.toLocalChartFamily P.zero p + t • C.g₂ p)‖ ≤
          gafCutoffConstant / ρ p := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hLΛ, hLmax, he, hT, hσs, hσs1, -, -, -⟩ := C.conditions.std
  obtain ⟨-, -, -, -, hc₀κ, -, -, -, -, hc₁κ, -, -, -, -⟩ := C.conditions.numbers
  obtain ⟨-, -, -, k4, k5, -, -, -, -, -, -, -, k13, k14, -, -⟩ := C.core_analytic
  have hpert₁ : ∀ q, ‖C.g₁ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q
      :=
    fun q => (k4 q).le.trans (mul_le_mul_of_nonneg_right hc₀κ (hρ q).le)
  have hpert₂ : ∀ q, ‖C.g₂ q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤ 4 * gafKappa / 5 * ρ q
      :=
    fun q => (k5 q).le.trans (mul_le_mul_of_nonneg_right hc₁κ (hρ q).le)
  exact ⟨stageOne_sourceCutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1,
    stageTwo_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _ hpert₁
      (edge_slim_marker_bound_of_cutoff_eq_zero P _ k13).1,
    stageThree_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 _ hpert₂
      (edge_slim_marker_bound_of_cutoff_eq_zero P _ k14).2⟩

theorem core (C : StageChain P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.g₁ ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.g₂ ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ C.E ∧
    (∀ p, ‖C.g₁ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 0 * ρ p) ∧
    (∀ p, ‖C.g₂ p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 1 * ρ p) ∧
    (∀ p, ‖C.E p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ < c 2 * ρ p) ∧
    (∃ Hd : ℝ, Hd < c 0 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.g₁ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∃ Hd : ℝ, Hd < c 1 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.g₂ p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∃ Hd : ℝ, Hd < c 2 ∧ ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) C.E p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤ Hd * Real.sqrt (g.inner p
          w w)) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₁ q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₂ q) = 0) ∧
    (∀ q (a : RetainedMarkerIndex P.toLocalChartFamily),
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 16 →
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.E q) = 0) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₁ p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.g₂ p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) (C.E p)| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    (∀ (a : RetainedMarkerIndex P.toLocalChartFamily) p,
      cgpMarkerCutoff P.toLocalChartFamily a p = 0 →
      ∀ z ∈ segment ℝ (cgpGlobalMap P.toLocalChartFamily P.zero p) (C.E p),
      |blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero a) z| ≤
        ρ (cgpMarkerCentre P.toLocalChartFamily a) / 32) ∧
    ∀ p, C.scale p = gafScaleMarker P.toLocalChartFamily P.zero (C.g₁ p) ∧ |C.scale p - ρ p| < c 0
        * ρ p ∧
      0 < C.scale p ∧ C.E p (cgpScaleTag P.toLocalChartFamily P.zero) = C.g₁ p (cgpScaleTag
          P.toLocalChartFamily P.zero) ∧
      C.E p (cgpEdgeTag P.toLocalChartFamily P.zero) = C.g₁ p (cgpEdgeTag P.toLocalChartFamily
          P.zero) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := C.core_analytic
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, fun p =>
    ⟨(C.scale_eq_first_blend p).1, (C.scale_pos p).1, (C.scale_pos p).2,
      (C.keeps_earlier_family_blocks p).1,
      (C.keeps_earlier_family_blocks p).2.1⟩⟩

end StageChain

end DifferentialGeometry.Geometry.Collapse
