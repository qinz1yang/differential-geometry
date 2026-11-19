module

public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Fibration.StagePackage
public import DifferentialGeometry.Geometry.Fibration.StageSmooth
public import DifferentialGeometry.Geometry.Fibration.StageOneStep
public import DifferentialGeometry.Geometry.Fibration.StageTwoThreeStep
public import DifferentialGeometry.Geometry.Fibration.StageZeroMarkerTwo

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN LocalChartAtlas.instMetricC

theorem core_stageOne
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    {c₀ : ℝ} (hv₁ : 5 / 3 * Ξ₀ * sg₀ < c₀) (hc₀ : c₀ ≤ 1 / 512) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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
    (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel x) = x)
    (Pst : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {sg E : ℝ} (hsg : 0 < sg) (hE : E ≤ 3 * sg / 10) (hEκ : E ≤ 4 * gafKappa / 5)
    (hPsm : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg * ρ (sel x)),
      ContDiffAt ℝ ∞ Pst z)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ f)
    (hprior : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hZM : ∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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
    (sel₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (sel₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    {Ξ₁ sg₁ eg₁ : ℝ} (hsg₁ : 0 < sg₁) (hΞ₁ : 0 < Ξ₁) (hmo₁ : 128 * Ξ₁⁻¹ * sg₁ ≤ 1 / 5)
    (heg₁ : 0 ≤ eg₁)
    (plane₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane₁ x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg₁)
    (a₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₁ : ContDiffOn ℝ ∞ a₁ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ball x (sg₁ * ρ (sel₁ x))))
    (hab₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)),
      ‖a₁ z - (x + (plane₁ x).starProjection (z - x))‖ ≤ Ξ₁ * (sg₁ * ρ (sel₁ x)) ∧
      DifferentiableAt ℝ a₁ z ∧ ‖fderiv ℝ a₁ z - (plane₁ x).starProjection‖ ≤ Ξ₁ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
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
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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
    (sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel x) = x)
    (Pst : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {sg E : ℝ} (hsg : 0 < sg) (hE : E ≤ 3 * sg / 10) (hEκ : E ≤ 4 * gafKappa / 5)
    (hPsm : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg * ρ (sel x)),
      ContDiffAt ℝ ∞ Pst z)
    (f : X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ f)
    (hprior : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hZM : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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
    (sel₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (sel₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    {Ξ₁ sg₁ eg₁ : ℝ} (hsg₁ : 0 < sg₁) (hΞ₁ : 0 < Ξ₁) (hmo₁ : 128 * Ξ₁⁻¹ * sg₁ ≤ 1 / 5)
    (heg₁ : 0 ≤ eg₁)
    (plane₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane₁ x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg₁)
    (a₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₁ : ContDiffOn ℝ ∞ a₁ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ball x (sg₁ * ρ (sel₁ x))))
    (hab₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)),
      ‖a₁ z - (x + (plane₁ x).starProjection (z - x))‖ ≤ Ξ₁ * (sg₁ * ρ (sel₁ x)) ∧
      DifferentiableAt ℝ a₁ z ∧ ‖fderiv ℝ a₁ z - (plane₁ x).starProjection‖ ≤ Ξ₁ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 1,
          (closedBall i (80 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ i))) ∩
            ball x (8 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₁ i ≤ Kkᗮ) →
        Kk.starProjection (a₁ z) = c)
    (sel₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₂ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel₂ x) = x)
    {Ξ₂ sg₂ eg₂ : ℝ} (hsg₂ : 0 < sg₂) (hΞ₂ : 0 < Ξ₂) (hmo₂ : 128 * Ξ₂⁻¹ * sg₂ ≤ 1 / 5)
    (heg₂ : 0 ≤ eg₂)
    (plane₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v -
            ((plane₂ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero))
                q) v : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₂ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₂ : ContDiffOn ℝ ∞ a₂ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ball x (sg₂ * ρ (sel₂ x))))
    (hab₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg₂ * ρ (sel₂ x)),
      ‖a₂ z - (x + (plane₂ x).starProjection (z - x))‖ ≤ Ξ₂ * (sg₂ * ρ (sel₂ x)) ∧
      DifferentiableAt ℝ a₂ z ∧ ‖fderiv ℝ a₂ z - (plane₂ x).starProjection‖ ≤ Ξ₂ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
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
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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
    (sel₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₀ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (sel₀ x) = x)
    {Ξ₀ sg₀ eg₀ : ℝ} (hsg₀ : 0 < sg₀) (hΞ₀ : 0 < Ξ₀) (hmo₀ : 128 * Ξ₀⁻¹ * sg₀ ≤ 1 / 5)
    (heg₀ : 0 ≤ eg₀)
    (plane₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
            ((plane₀ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpGlobalMap P.toLocalChartFamily P.zero) q) v :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₀ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₀ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₀ : ContDiffOn ℝ ∞ a₀ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ball x (sg₀ * ρ (sel₀ x))))
    (hab₀ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ z ∈ ball x (sg₀ * ρ (sel₀ x)),
      ‖a₀ z - (x + (plane₀ x).starProjection (z - x))‖ ≤ Ξ₀ * (sg₀ * ρ (sel₀ x)) ∧
      DifferentiableAt ℝ a₀ z ∧ ‖fderiv ℝ a₀ z - (plane₀ x).starProjection‖ ≤ Ξ₀ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 0,
          (closedBall i (80 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ i))) ∩
            ball x (8 * Ξ₀⁻¹ * (sg₀ * ρ (sel₀ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₀ i ≤ Kkᗮ) →
        Kk.starProjection (a₀ z) = c)
    (sel₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₁ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel₁ x) = x)
    {Ξ₁ sg₁ eg₁ : ℝ} (hsg₁ : 0 < sg₁) (hΞ₁ : 0 < Ξ₁) (hmo₁ : 128 * Ξ₁⁻¹ * sg₁ ≤ 1 / 5)
    (heg₁ : 0 ≤ eg₁)
    (plane₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane₁ x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg₁)
    (a₁ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₁ : ContDiffOn ℝ ∞ a₁ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      ball x (sg₁ * ρ (sel₁ x))))
    (hab₁ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg₁ * ρ (sel₁ x)),
      ‖a₁ z - (x + (plane₁ x).starProjection (z - x))‖ ≤ Ξ₁ * (sg₁ * ρ (sel₁ x)) ∧
      DifferentiableAt ℝ a₁ z ∧ ‖fderiv ℝ a₁ z - (plane₁ x).starProjection‖ ≤ Ξ₁ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ i ∈ gafCloud P.toLocalChartFamily P.zero 1,
          (closedBall i (80 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ i))) ∩
            ball x (8 * Ξ₁⁻¹ * (sg₁ * ρ (sel₁ x)))).Nonempty →
          Kk.starProjection i = c ∧ plane₁ i ≤ Kkᗮ) →
        Kk.starProjection (a₁ z) = c)
    (sel₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel₂ : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel₂ x) = x)
    {Ξ₂ sg₂ eg₂ : ℝ} (hsg₂ : 0 < sg₂) (hΞ₂ : 0 < Ξ₂) (hmo₂ : 128 * Ξ₂⁻¹ * sg₂ ≤ 1 / 5)
    (heg₂ : 0 ≤ eg₂)
    (plane₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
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
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))
    (hrank₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v -
            ((plane₂ x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero))
                q) v : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg₂ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (a₂ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hsm₂ : ContDiffOn ℝ ∞ a₂ (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ball x (sg₂ * ρ (sel₂ x))))
    (hab₂ : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg₂ * ρ (sel₂ x)),
      ‖a₂ z - (x + (plane₂ x).starProjection (z - x))‖ ≤ Ξ₂ * (sg₂ * ρ (sel₂ x)) ∧
      DifferentiableAt ℝ a₂ z ∧ ‖fderiv ℝ a₂ z - (plane₂ x).starProjection‖ ≤ Ξ₂ ∧
      ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
        (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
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
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
      (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1)
      (fun y => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (a₁ y))
      (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘
      (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 0)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (a₀ y))
        (markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) ∘ cgpGlobalMap P.toLocalChartFamily P.zero)) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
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

end DifferentialGeometry.Geometry.Collapse
