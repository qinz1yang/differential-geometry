module

public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.InnerProductSpace.StageRankComparison
public import DifferentialGeometry.Analysis.InnerProductSpace.UnitRankComparison
public import DifferentialGeometry.Analysis.LinearAlgebra.BoundedPreimage
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Analysis.Order.MonotoneBound
public import DifferentialGeometry.Geometry.Collapse.Fibration.BaseImages
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartCircle
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartEdge
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartSlim
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainLater
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainReplacement
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSubmersionInputs
public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudManifoldTangent

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem stage_rank_small {Ξ Ω Cu e : ℝ} (hΩ : 1 ≤ Ω) (hΞ0 : 0 ≤ Ξ)
    (hΞ : Ξ < 1 / (1000 * (Ω + 1))) (hCu : Cu ≤ 3 * Ω) (he : e ≤ 1) :
    0 + Ξ * (Cu + e + 0) < 1 / 2 := by
  have hΩ1 : 0 < Ω + 1 := by linarith
  rw [lt_div_iff₀ (by positivity)] at hΞ
  have h1 : Ξ * (Cu + e + 0) ≤ Ξ * (3 * Ω + 1) := by
    apply mul_le_mul_of_nonneg_left _ hΞ0
    linarith
  nlinarith

theorem stage_rank_small_delta {Ξ Ω Cu e δ : ℝ} (hΩ : 1 ≤ Ω) (hΞ0 : 0 ≤ Ξ)
    (hΞ : Ξ < 1 / (1000 * (Ω + 1))) (hCu : Cu ≤ 3 * Ω) (he : e ≤ 1)
    (hδ : δ ≤ 1 / 512) : δ + Ξ * (Cu + e + δ) < 1 / 2 := by
  have hΩ1 : 0 < Ω + 1 := by linarith
  rw [lt_div_iff₀ (by positivity)] at hΞ
  have h1 : Ξ * (Cu + e + δ) ≤ Ξ * (3 * Ω + 2) := by
    apply mul_le_mul_of_nonneg_left _ hΞ0
    linarith
  nlinarith

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_stage_core (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (O : CloudManifold (gafStageDim 0) Kj (Ξ 0) (cw 0) (gafCloud P.toLocalChartFamily P.zero 0)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 0) (fun x => S 0 * ρ (C.sel 0 x)) (C.plane 0))
    {p : X} (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) :
    ∀ y : ℝ², ∃ w : TangentSpace 𝓘(ℝ, E3) p,
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
        (fderiv ℝ O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero p)
          (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w)) = y := by
  have hx : cgpGlobalMap P.toLocalChartFamily P.zero p ∈ gafCloud P.toLocalChartFamily P.zero 0 := by
    rw [gafCloud_zero]
    exact ⟨p, ⟨j, hp, hη.le.trans (by norm_num)⟩, rfl⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E3) p) := inferInstanceAs (FiniteDimensional ℝ E3)
  obtain ⟨i, hPP⟩ := C.test0.2.2.1 _ hx
  have hPPp := hPP p rfl
  have hρi := hρ i.1
  have hρj := hρ j.1
  have hΩ := one_le_gafGraphOmega
  obtain ⟨hΞ0, -, -, he0⟩ := C.numbers.1 0
  obtain ⟨hεos, heos, he2⟩ := R.os 0
  have hrx := O.radius_pos _ hx
  have hQ := (O.ambient_value_deriv hx (mem_ball_self hrx)).2.2
  have h06 := C.circle_retained_coordinate R j hx rfl hp (hη.le.trans (by norm_num))
  have hm : ∀ v ∈ C.plane 0 (cgpGlobalMap P.toLocalChartFamily P.zero p),
      1 / (2 * gafGraphOmega) * ‖v‖ ≤ ‖gafCircleVector P.toLocalChartAtlas j v‖ := by
    intro v hv
    have h := h06 v hv
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨Tm, hQT, hTdim, hcof⟩ := _root_.DifferentialGeometry.MetricGeometry.CloudManifold.ambient_tangent_coframe O ⟨_, hx⟩ (mem_ball_self hrx)
    (gafCircleVector P.toLocalChartAtlas j) (norm_blockVectorCLM_le _) hm
    (R.eps_lt_margin 0).2
  have hm0 : 0 < 1 / (2 * gafGraphOmega) - Ξ 0 / 3 := by
    linarith [(R.eps_lt_margin 0).2]
  have hcof' : ∀ w ∈ Tm, (1 / (2 * gafGraphOmega) - Ξ 0 / 3) * ‖w‖ ≤
      ((1 + Ξ 0 / 3) * ρ j.1) * ‖((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) w‖ := by
    intro w hw
    have h := hcof w hw
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj)]
    have hr : ρ j.1 * ((ρ j.1)⁻¹ * ‖gafCircleVector P.toLocalChartAtlas j w‖) =
        ‖gafCircleVector P.toLocalChartAtlas j w‖ := by
      field_simp
    calc _ ≤ (1 + Ξ 0 / 3) * ‖gafCircleVector P.toLocalChartAtlas j w‖ := h
      _ = _ := by rw [mul_assoc, hr]
  have hLdim : Module.finrank ℝ (C.plane 0 (cgpGlobalMap P.toLocalChartFamily P.zero p)) =
      Module.finrank ℝ ℝ² := by
    rw [(C.test0.1 _ hx).1, finrank_euclideanSpace_fin]
    rfl
  have hsurj := surjective_comp_of_rank_comparison (V := TangentSpace 𝓘(ℝ, E3) p)
    (C.plane 0 (cgpGlobalMap P.toLocalChartFamily P.zero p))
    (ContinuousLinearMap.toLinearMap₁₂ (g.inner p))
    (fun w => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p w w))
    (fun w hw => Real.sqrt_pos.mpr (mul_pos (by positivity) (g.pos p w hw)))
    (((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p :
      TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p :
      TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (fderiv ℝ O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero p)) (δ := 0)
    hPPp.1 hPPp.2.1 (fun w hw => hPPp.2.2.1 w (fun k hk => by simpa using hw k hk)) hPPp.2.2.2
    (fun w => by simp) hQ hΞ0.le
    (stage_rank_small hΩ hΞ0.le hεos (by linarith [tcpGraphConst_le_gafGraphOmega])
      (by
        have h48 : 1 / (48 * gafGraphOmega) ≤ 1 / 48 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith))
    Tm hQT hTdim hLdim ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) hcof' hm0
  intro y
  obtain ⟨v, hv⟩ := hsurj y
  refine ⟨(ρ i.1)⁻¹ • v, ?_⟩
  rw [map_smul]
  exact hv

theorem stage_submersion_circle (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.stageMap 0 q)) p) := by
  have hj : j.1 ∈ P.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  cases hO : C.slot 0 with
  | inactive h =>
    exfalso
    have h' : P.circle.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  | active O =>
  have hx : cgpGlobalMap P.toLocalChartFamily P.zero p ∈ gafCloud P.toLocalChartFamily P.zero 0 := by
    rw [gafCloud_zero]
    exact ⟨p, ⟨j, hp, hη.le.trans (by norm_num)⟩, rfl⟩
  have hrx := O.radius_pos _ hx
  have hloc := C.stageMap_eventuallyEq hO (p := p) ⟨j, hp, hη⟩
  have hfun : (fun q => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (O.ambient ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.stageIn 0 q)))) =
      fun q => O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero q) := by
    funext q
    rw [gafStageQ_zero_starProjection, gafStageQ_zero_starProjection]
    rfl
  rw [hfun] at hloc
  have hloc' : (fun q => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
      (C.stageMap 0 q)) =ᶠ[𝓝 p] fun q => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
        (O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero q)) :=
    hloc.mono fun q hq => congrArg _ hq
  have hxΩ := mem_cloudDomain_of_mem (r := fun x => S 0 * ρ (C.sel 0 x)) hx (mem_ball_self hrx)
  have ha : DifferentiableAt ℝ O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero p) :=
    (O.ambient_contDiffAt hxΩ).differentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
      (cgpGlobalMap P.toLocalChartFamily P.zero) p :=
    (C.globalMap_smooth p).mdifferentiableAt (by simp)
  have hg : HasFDerivAt (fun z => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
      (O.ambient z)) (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j).comp
        (fderiv ℝ O.ambient (cgpGlobalMap P.toLocalChartFamily P.zero p)))
      (cgpGlobalMap P.toLocalChartFamily P.zero p) :=
    ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j).hasFDerivAt.comp _ ha.hasFDerivAt
  have hcomp := (hg.hasMFDerivAt.comp p hF.hasMFDerivAt).congr_of_eventuallyEq hloc'
  rw [hcomp.mfderiv]
  exact C.circle_stage_core R j O hp hη

theorem mvfderiv_projMap_two (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (p : X)
    (w : TangentSpace 𝓘(ℝ, E3) p) :
    mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily
      P.zero)) p w = (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) p w) := by
  have hfun : cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) =
      fun q => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero q) :=
    funext fun q => (gafStageQ_one_globalMap q).symm
  have hF : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
      (cgpGlobalMap P.toLocalChartFamily P.zero) p :=
    (C.globalMap_smooth p).mdifferentiableAt (by simp)
  have h := ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection).hasFDerivAt.hasMFDerivAt.comp p hF.hasMFDerivAt
  rw [hfun]
  exact DFunLike.congr_fun h.mfderiv w

theorem edge_unit_derivative_error (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (p : X) {i : X} (w₀ : TangentSpace 𝓘(ℝ, E3) p) (hw₀u : (ρ i)⁻¹ ^ 2 * g.inner p w₀ w₀ = 1)
    {Hd : ℝ} (hder : ‖mvfderiv 𝓘(ℝ, E3) C.g₁ p w₀ -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w₀‖ ≤
        Hd * Real.sqrt (g.inner p w₀ w₀)) :
    ‖((ρ i)⁻¹ • ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection).comp (mvfderiv 𝓘(ℝ, E3) C.g₁ p)) w₀ -
      ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p) w₀‖ ≤ Hd := by
  have hρi := hρ i
  have h0 : ((ρ i)⁻¹ • ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection).comp (mvfderiv 𝓘(ℝ, E3) C.g₁ p)) w₀ -
      ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p) w₀ =
      (ρ i)⁻¹ • (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (mvfderiv 𝓘(ℝ, E3) C.g₁ p w₀ -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w₀) := by
    change (ρ i)⁻¹ • (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (mvfderiv 𝓘(ℝ, E3) C.g₁ p w₀) -
      (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p w₀ = _
    rw [C.mvfderiv_projMap_two p, ← smul_sub, ← map_sub]
  rw [h0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρi)]
  have hsq : Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner p w₀ w₀) =
      (ρ i)⁻¹ * Real.sqrt (g.inner p w₀ w₀) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hw₀u, Real.sqrt_one] at hsq
  have h3 : ‖(gafStageQ P.toLocalChartFamily P.zero 1).starProjection (mvfderiv 𝓘(ℝ, E3) C.g₁ p w₀ -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w₀)‖ ≤
      Hd * Real.sqrt (g.inner p w₀ w₀) :=
    ((gafStageQ P.toLocalChartFamily P.zero 1).norm_starProjection_apply_le _).trans hder
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hρi.le)
  calc _ ≤ (ρ i)⁻¹ * (Hd * Real.sqrt (g.inner p w₀ w₀)) := h4
    _ = Hd * ((ρ i)⁻¹ * Real.sqrt (g.inner p w₀ w₀)) := by ring
    _ = Hd := by rw [← hsq, mul_one]

theorem edge_stage_finish (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.edge.finite_centres.toFinset)
    (O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1) (gafCloud P.toLocalChartFamily P.zero 1)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 1) (fun x => S 1 * ρ (C.sel 1 x)) (C.plane 1))
    {p : X} (hx : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1)
    (hz : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈ ball ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))
      (S 1 * ρ (C.sel 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p)))))
    {i : X} (w₀ : TangentSpace 𝓘(ℝ, E3) p) (hw₀u : (ρ i)⁻¹ ^ 2 * g.inner p w₀ w₀ = 1)
    (hw₀ : 1 / 2 ≤ ‖(C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))).starProjection
      ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p w₀)‖)
    (hnormal : ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p w₀ - (C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))).starProjection
      ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p w₀)‖ < eg 1)
    (hup : ‖(C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))).starProjection
      ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p w₀)‖ ≤ 3 * egpGraphConst)
    {Hd : ℝ} (hHd : Hd < c 0) (hder : ‖mvfderiv 𝓘(ℝ, E3) C.g₁ p w₀ -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w₀‖ ≤
        Hd * Real.sqrt (g.inner p w₀ w₀))
    (hm : ∀ v ∈ C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p)),
      1 / (2 * gafGraphOmega) * ‖v‖ ≤
        ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) v‖) :
    ∀ y : ℝ, ∃ w : TangentSpace 𝓘(ℝ, E3) p,
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (mvfderiv 𝓘(ℝ, E3) C.g₁ p w))) = y := by
  have hρj := hρ j.1
  have hΩ := one_le_gafGraphOmega
  have hΞ0 := (C.numbers.1 1).1
  have hεos := (R.os 1).1
  have he2 := (R.os 1).2.2
  have hQ := (O.ambient_value_deriv hx hz).2.2
  refine (_root_.DifferentialGeometry.MetricGeometry.CloudManifold.ambient_tangent_coframe O ⟨_, hx⟩ hz
    (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (norm_edgeAxis_le j) hm
    (R.eps_lt_margin 1).2).elim fun Tm hT => ?_
  have hm0 : 0 < 1 / (2 * gafGraphOmega) - Ξ 1 / 3 := by
    linarith only [(R.eps_lt_margin 1).2]
  have hcof' := coframe_smul (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    hρj _ hT.2.2
  have hdim1 : Module.finrank ℝ (C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p))) = Module.finrank ℝ ℝ :=
    (C.test1.1 _ hx).1.trans (Module.finrank_self ℝ).symm
  have hTdim' : Module.finrank ℝ Tm = Module.finrank ℝ ℝ := hT.2.1.trans hdim1
  have hB := C.edge_unit_derivative_error p w₀ hw₀u hder
  have hsurj := surjective_of_unit_pp_tangent (V := TangentSpace 𝓘(ℝ, E3) p)
    (C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p)))
    (((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) p :
      TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (((ρ i)⁻¹ • ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection).comp (mvfderiv 𝓘(ℝ, E3) C.g₁ p) :
      TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p))) w₀ hw₀ hnormal hup hB hQ hΞ0.le
    (stage_rank_small_delta hΩ hΞ0.le hεos
      (mul_le_mul_of_nonneg_left egpGraphConst_le_gafGraphOmega (by norm_num))
      (by
        have h48 : 1 / (48 * gafGraphOmega) ≤ 1 / 48 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hΩ])
        linarith only [he2, h48])
      (hHd.le.trans (C.c_le 0)))
    Tm hT.1 hTdim' (Module.finrank_self ℝ) (hdim1.trans (Module.finrank_self ℝ)) ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) hcof' hm0
  intro y
  obtain ⟨v, hv⟩ := hsurj y
  refine ⟨(ρ i)⁻¹ • v, ?_⟩
  rw [map_smul, map_smul]
  exact hv

theorem edge_stage_core (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.edge.finite_centres.toFinset)
    (O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1) (gafCloud P.toLocalChartFamily P.zero 1)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 1) (fun x => S 1 * ρ (C.sel 1 x)) (C.plane 1))
    {p : X} (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hη : |P.edge.coord j.1 p| < 6 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 6 * Δ) :
    ∀ y : ℝ, ∃ w : TangentSpace 𝓘(ℝ, E3) p,
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (mvfderiv 𝓘(ℝ, E3) C.g₁ p w))) = y := by
  obtain ⟨-, hΔ, -⟩ := C.std
  have hcut := C.cutoff_eq_one_of_plateau (st := 1) (p := p) ⟨j, hp, hη, ht⟩
  have hin := C.stage_input_mem_omega (st := 1) (p := p) (by rw [hcut]; exact one_ne_zero)
  have hxp : cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p =
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p) := (gafStageQ_one_globalMap p).symm
  have hΩ := one_le_gafGraphOmega
  have h06 := C.edge_retained_coordinate R j hin.1 hxp hp (by linarith) (by linarith)
  have hm : ∀ v ∈ C.plane 1 ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (cgpGlobalMap P.toLocalChartFamily P.zero p)),
      1 / (2 * gafGraphOmega) * ‖v‖ ≤
        ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) v‖ := fun v hv =>
    DifferentialGeometry.Analysis.Order.inv_two_mul_le_of_le (by linarith only [hΩ]) (h06 v hv)
  exact (C.test1.2.2.1 _ hin.1).elim fun i hi => (C.stage_derivative_lt.1).elim fun Hd hHd =>
    (hi.2 p hxp).2.2.1.elim fun w₀ hw₀ => C.edge_stage_finish R j O hin.1 hin.2.1 w₀ hw₀.1 hw₀.2
      ((hi.2 p hxp).1 w₀ hw₀.1) ((hi.2 p hxp).2.1 w₀ hw₀.1) hHd.1 (hHd.2 p w₀) hm

theorem edgeAxis_starProjection_two (j : P.edge.finite_centres.toFinset)
    (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection z) = ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) z := by
  rw [smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, gafEdgeVector, gafStageQ_edgeVector]

theorem edge_stage_hasMFDerivAt (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset)
    {O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1) (gafCloud P.toLocalChartFamily P.zero 1)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 1) (fun x => S 1 * ρ (C.sel 1 x)) (C.plane 1)}
    (hO : C.slot 1 = .active O) {p : X} (hp : p ∈ ball j.1 (100 * Δ * ρ j.1))
    (hη : |P.edge.coord j.1 p| < 6 * Δ) (ht : cgpHeight P.toLocalChartFamily p < 6 * Δ) :
    HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.stageMap 1 q)) p
      (((((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))).comp ((fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p))).comp
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection)).comp (mfderiv 𝓘(ℝ, E3)
          𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) C.g₁ p)) := by
  have hcut := C.cutoff_eq_one_of_plateau (st := 1) (p := p) ⟨j, hp, hη, ht⟩
  have hin := C.stage_input_mem_omega (st := 1) (p := p) (by rw [hcut]; exact one_ne_zero)
  have hloc := C.stageMap_eventuallyEq hO (p := p) ⟨j, hp, hη, ht⟩
  have hloc' : (fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.stageMap 1 q)) =ᶠ[𝓝 p]
      (fun y => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection y))) ∘ C.g₁ :=
    hloc.mono fun q hq => by
      beta_reduce at hq ⊢
      rw [hq]
      exact edgeAxis_starProjection_two j _
  have ha : DifferentiableAt ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p)) :=
    (O.ambient_contDiffAt hin.2.2).differentiableAt (by simp)
  have hg₁ : MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) C.g₁ p :=
    (C.stage_smooth.1 p).mdifferentiableAt (by simp)
  have hg : HasFDerivAt (fun y => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection y)))
      ((((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))).comp ((fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p))).comp
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection)) (C.g₁ p) :=
    (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))).hasFDerivAt.comp _ (ha.hasFDerivAt.comp _ ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection).hasFDerivAt)
  exact (hg.hasMFDerivAt.comp p hg₁.hasMFDerivAt).congr_of_eventuallyEq hloc'

theorem stage_submersion_edge (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hη : |P.edge.coord j.1 p| < 6 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 6 * Δ) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.stageMap 1 q)) p) := by
  have hj : j.1 ∈ P.edge.centres := (Set.Finite.mem_toFinset _).mp j.2
  cases hO : C.slot 1 with
  | inactive h =>
    exfalso
    have h' : P.edge.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  | active O =>
  rw [(C.edge_stage_hasMFDerivAt j hO hp hη ht).mfderiv]
  exact C.edge_stage_core R j O hp hη ht

end StageChain

end

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem slim_rank_small {δ Ξ Ω Cu e : ℝ} (hΩ : 1 ≤ Ω) (hΞ0 : 0 ≤ Ξ)
    (hΞ : Ξ < 1 / (1000 * (Ω + 1))) (hCu : Cu ≤ 3 * Ω) (he : e ≤ 1) (hδ : δ ≤ 1 / 512) :
    δ + Ξ * (Cu + e + δ) < 1 / 2 := by
  have hΩ1 : 0 < Ω + 1 := by linarith only [hΩ]
  rw [lt_div_iff₀ (by positivity)] at hΞ
  have h1 : Ξ * (Cu + e + δ) ≤ Ξ * (3 * (Ω + 1)) := by
    apply mul_le_mul_of_nonneg_left _ hΞ0
    linarith only [hCu, he, hδ]
  have h2 : Ξ * (3 * (Ω + 1)) < 3 / 1000 := by linarith only [hΞ]
  linarith only [hδ, h1, h2]

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem mvfderiv_projMap_stage_two (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (p : X)
    (w : TangentSpace 𝓘(ℝ, E3) p) :
    mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) p w =
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w) := by
  have hfun : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) =
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection ∘
        cgpGlobalMap P.toLocalChartFamily P.zero :=
    funext fun q => (gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 2 q).symm
  rw [hfun]
  exact mvfderiv_clm_comp _ ((C.globalMap_smooth p).mdifferentiableAt (by simp)) w

theorem slim_stage_input_close (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (p : X) {Hd : ℝ} (hHdb : ∀ (q : X) (w : TangentSpace 𝓘(ℝ, E3) q),
      ‖mvfderiv 𝓘(ℝ, E3) C.g₂ q w - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q w‖ ≤
        Hd * Real.sqrt (g.inner q w w)) {r : ℝ} (hr : 0 < r) (v : TangentSpace 𝓘(ℝ, E3) p) :
    ‖(r⁻¹ • (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (mvfderiv 𝓘(ℝ, E3) C.g₂ p v)) -
        r⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) p v‖ ≤
      Hd * Real.sqrt (r⁻¹ ^ 2 * g.inner p v v) := by
  rw [C.mvfderiv_projMap_stage_two p v, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  have h1 := (Submodule.norm_starProjection_apply_le (gafStageQ P.toLocalChartFamily P.zero 2)
    (mvfderiv 𝓘(ℝ, E3) C.g₂ p v - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero)
      p v)).trans (hHdb p v)
  have hsq : Real.sqrt (r⁻¹ ^ 2 * g.inner p v v) = r⁻¹ * Real.sqrt (g.inner p v v) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsq]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
  exact h2.trans_eq (mul_left_comm _ _ _)

theorem slim_rank_margin (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) {Hd : ℝ} (hHd : Hd < c 1) :
    Hd + Ξ 2 * (3 * sgpGraphBound + eg 2 + Hd) < 1 / 2 := by
  have hΩ := one_le_gafGraphOmega
  have hΞ0 := (C.numbers.1 2).1
  have hos := R.os 2
  have hc1 := C.c_le 1
  have h48 : 1 / (48 * gafGraphOmega) ≤ 1 / 48 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact slim_rank_small hΩ hΞ0.le hos.1 (by linarith [sgpGraphBound_le_gafGraphOmega])
    (by linarith [hos.2.2, (C.numbers.1 2).2.2.2]) (by linarith)

theorem slim_stage_rank (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw)
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2))
    {p : X} (hx : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p ∈
      gafCloud P.toLocalChartFamily P.zero 2)
    {z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hz : z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)
      (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)))) :
    ∃ i : P.slim.finite_centres.toFinset,
      Module.finrank ℝ (C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) ≤
      Module.finrank ℝ (LinearMap.range ((fderiv ℝ O.ambient z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∘ₗ
        (((ρ i.1)⁻¹ • ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection.comp
          (mvfderiv 𝓘(ℝ, E3) C.g₂ p)) : TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
            TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E3) p) := inferInstanceAs (FiniteDimensional ℝ E3)
  refine (C.test2.2.2.1 _ hx).elim fun i hPP => (C.stage_derivative_lt.2.1).elim fun Hd hH => ?_
  have hPPp := hPP p rfl
  have hρi := hρ i.1
  have hΞ0 := (C.numbers.1 2).1
  have hQ := (O.ambient_value_deriv hx hz).2.2
  refine ⟨i, rank_ge_of_pp_comparison (V := TangentSpace 𝓘(ℝ, E3) p)
    (C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p))
    (ContinuousLinearMap.toLinearMap₁₂ (g.inner p))
    (fun w => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p w w))
    (fun w hw => Real.sqrt_pos.mpr (mul_pos (by positivity) (g.pos p w hw)))
    (((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) p : TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    _ (fderiv ℝ O.ambient z) (δ := Hd)
    hPPp.1 hPPp.2.1 (fun w hw => hPPp.2.2.1 w (fun k hk => by simpa using hw k hk)) hPPp.2.2.2
    (C.slim_stage_input_close p hH.2 hρi) hQ hΞ0.le (C.slim_rank_margin R hH.1)⟩

theorem slim_stage_core (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset)
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2))
    {p : X} (hp : p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ 7 * 10 ^ 5 * Δ)
    {z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hz : z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)
      (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)))) :
    ∀ y : ℝ, ∃ w : TangentSpace 𝓘(ℝ, E3) p,
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (fderiv ℝ O.ambient z ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (mvfderiv 𝓘(ℝ, E3) C.g₂ p w))) = y := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  have hx := slimCloud_mem j hp hη
  have hρj := hρ j.1
  have hΩ := one_le_gafGraphOmega
  have hm : ∀ v ∈ C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p),
      1 / (2 * gafGraphOmega) * ‖v‖ ≤
        ‖axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j) v‖ := by
    intro v hv
    have h := C.slim_retained_coordinate R j hx rfl hp (by linarith only [hη, hΔ]) v hv
    rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    exact h.trans_eq (mul_comm _ _)
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E3) p) := inferInstanceAs (FiniteDimensional ℝ E3)
  obtain ⟨i, hPP⟩ := C.test2.2.2.1 _ hx
  obtain ⟨Hd, hH⟩ := C.stage_derivative_lt.2.1
  have hPPp := hPP p rfl
  have hρi := hρ i.1
  have hΞ0 := (C.numbers.1 2).1
  have hQ := (O.ambient_value_deriv hx hz).2.2
  obtain ⟨Tm, hQT, hTdim, hcof⟩ :=
    _root_.DifferentialGeometry.MetricGeometry.CloudManifold.ambient_tangent_coframe O ⟨_, hx⟩ hz
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (norm_slimCoord_le j) hm (R.eps_lt_margin 2).2
  have hm0 : 0 < 1 / (2 * gafGraphOmega) - Ξ 2 / 3 := by
    linarith [(R.eps_lt_margin 2).2]
  have hcof' : ∀ w ∈ Tm, (1 / (2 * gafGraphOmega) - Ξ 2 / 3) * ‖w‖ ≤
      ((1 + Ξ 2 / 3) * ρ j.1) *
        ‖((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖ := by
    intro w hw
    have h := hcof w hw
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj)]
    have hr : ρ j.1 * ((ρ j.1)⁻¹ *
        ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖) =
        ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖ := by
      field_simp
    calc _ ≤ (1 + Ξ 2 / 3) *
          ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖ := h
      _ = _ := by rw [mul_assoc, hr]
  have hLdim : Module.finrank ℝ (C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) = Module.finrank ℝ ℝ := by
    rw [(C.test2.1 _ hx).1, Module.finrank_self]
    rfl
  have hsurj := surjective_comp_of_rank_comparison (V := TangentSpace 𝓘(ℝ, E3) p)
    (C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p))
    (ContinuousLinearMap.toLinearMap₁₂ (g.inner p))
    (fun w => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p w w))
    (fun w hw => Real.sqrt_pos.mpr (mul_pos (by positivity) (g.pos p w hw)))
    (((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) p :
      TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (((ρ i.1)⁻¹ • ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection.comp
      (mvfderiv 𝓘(ℝ, E3) C.g₂ p)) :
      TangentSpace 𝓘(ℝ, E3) p →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
        TangentSpace 𝓘(ℝ, E3) p →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (fderiv ℝ O.ambient z) (δ := Hd)
    hPPp.1 hPPp.2.1 (fun w hw => hPPp.2.2.1 w (fun k hk => by simpa using hw k hk)) hPPp.2.2.2
    (C.slim_stage_input_close p hH.2 hρi) hQ hΞ0.le (C.slim_rank_margin R hH.1)
    Tm hQT hTdim hLdim ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    hcof' hm0
  intro y
  obtain ⟨v, hv⟩ := hsurj y
  refine ⟨(ρ i.1)⁻¹ • v, ?_⟩
  have hv' : ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (fderiv ℝ O.ambient z ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (mvfderiv 𝓘(ℝ, E3) C.g₂ p ((ρ i.1)⁻¹ • v)))) = y := by
    rw [map_smul, map_smul, map_smul, map_smul]
    change ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (fderiv ℝ O.ambient z ((ρ i.1)⁻¹ • ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (mvfderiv 𝓘(ℝ, E3) C.g₂ p v)))) = _ at hv
    simpa [map_smul] using hv
  exact hv'

theorem slimKappa_starProjection (j : P.slim.finite_centres.toFinset) (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection y) =
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y := by
  have ht : (.inr (.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈
      gafStageTags P.toLocalChartFamily P.zero 2 := by
    change (.inr (.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero) ∈
      cgpSlimProjectionTags P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hsv : gafSlimVector P.toLocalChartFamily P.zero j
      ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection y) =
      gafSlimVector P.toLocalChartFamily P.zero j y := by
    rw [gafSlimVector, blockVectorCLM_apply, blockVectorCLM_apply,
      starProjection_apply_of_mem_tags P.toLocalChartAtlas ht]
  rw [smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hsv]

theorem slim_stage_mfderiv (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2))
    (p : X) (ha : DifferentiableAt ℝ O.ambient
      ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p))) :
    HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (O.ambient ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ q)))) p
      ((((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)).comp
        ((fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (C.g₂ p))).comp (gafStageQ P.toLocalChartFamily P.zero 2).starProjection)).comp
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) C.g₂ p)) := by
  have hg₂ : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) C.g₂ p :=
    (C.stage_smooth.2.1 p).mdifferentiableAt (by simp)
  have hF : HasFDerivAt (fun y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (O.ambient ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection y)))
      (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)).comp
        ((fderiv ℝ O.ambient ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (C.g₂ p))).comp (gafStageQ P.toLocalChartFamily P.zero 2).starProjection)) (C.g₂ p) :=
    ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)).hasFDerivAt.comp
      _ (ha.hasFDerivAt.comp _ (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.hasFDerivAt)
  exact hF.hasMFDerivAt.comp p hg₂.hasMFDerivAt

theorem slim_stage_input_mem (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    {p : X} (hpl : p ∈ gafStagePlateau P.toLocalChartAtlas 2) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈
      ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)
        (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p))) := by
  have hzt := (C.stage_input_mem_omega (st := 2) (p := p) (by
    rw [C.cutoff_eq_one_of_plateau hpl]
    exact one_ne_zero)).2.1
  rw [gafStageQ_starProjection_globalMap] at hzt
  exact hzt

theorem slim_kappa_eventuallyEq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)}
    (hO : C.slot 2 = .active O) {p : X} (hpl : p ∈ gafStagePlateau P.toLocalChartAtlas 2) :
    (fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily
      P.zero j)) (C.stageMap 2 q)) =ᶠ[𝓝 p] fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (O.ambient ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ q))) :=
  (C.stageMap_eventuallyEq hO hpl).mono fun _ hq =>
    (congrArg _ hq).trans (slimKappa_starProjection j _)

theorem stage_submersion_slim_of_active (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset)
    {O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)}
    (hO : C.slot 2 = .active O) {p : X} (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q)) p) := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  have hpl : p ∈ gafStagePlateau P.toLocalChartAtlas 2 := ⟨j, hp, hη⟩
  have hp6 : p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) := by
    simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using hp
  have hη7 : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤
      7 * 10 ^ 5 * Δ := by linarith only [hη, hΔ]
  have hz := C.slim_stage_input_mem hpl
  refine surjective_mfderiv_congr_eventually (C.slim_kappa_eventuallyEq j hO hpl) ?_
  rw [(C.slim_stage_mfderiv j O p
      (O.ambient_value_deriv (slimCloud_mem j hp6 hη7) hz).2.1).mfderiv]
  exact C.slim_stage_core R j O hp6 hη7 hz

theorem stage_submersion_slim (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q)) p) := by
  rcases C.slot_two_active j with ⟨O, hO⟩
  exact C.stage_submersion_slim_of_active R j (O := O) hO hp hη

end StageChain

end

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_kappa_eq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (fun q => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) =
      fun q => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.stageMap 0 q) := by
  funext q
  rw [C.factor 0 q, smul_apply, smul_apply, (C.theta_retains_circle j _).1]

theorem edge_kappa_eq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) :
    (fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) =
      fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.stageMap 1 q) := by
  funext q
  rw [C.factor 1 q, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (C.theta_retains_edge j _).1]

theorem slim_kappa_eq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    (fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) =
      fun q => ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q) := by
  funext q
  rw [C.factor 2 q]
  rfl

theorem submersion_circle (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) p) := by
  refine ⟨?_, ?_⟩
  · rw [C.finalBase_inter_circle j, C.factor 0 p]
    exact Set.mem_image_of_mem _ (C.circle_mem_patch_of_domain5 j hp hη)
  · exact surjective_mfderiv_of_eq (C.circle_kappa_eq j)
      (C.stage_submersion_circle R j hp (hη.trans (by norm_num)))

theorem submersion_edge (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hη : |P.edge.coord j.1 p| < 5 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 5 * Δ) :
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) ∈
        C.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) p) := by
  have h56 : 5 * Δ < 6 * Δ :=
    mul_lt_mul_of_pos_right (by norm_num : (5 : ℝ) < 6)
      (lt_of_lt_of_le zero_lt_one C.std.2.1)
  refine ⟨?_, surjective_mfderiv_of_eq (I := 𝓘(ℝ, E3)) (x := p)
    (C.edge_kappa_eq j)
    (C.stage_submersion_edge R j hp (hη.trans h56) (ht.trans h56))⟩
  exact (Set.ext_iff.mp (C.finalBase_inter_edge j) _).mpr
    ⟨C.stageMap 1 p, C.edge_mem_patch_of_domain5 j hp hη ht,
      (C.factor 1 p).symm⟩

theorem submersion_slim (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ)) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        C.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) p) := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  refine ⟨?_, ?_⟩
  · rw [C.finalBase_inter_slim j, C.factor 2 p]
    exact Set.mem_image_of_mem _ (C.slim_mem_patch_of_domain5 j hp hη)
  · exact surjective_mfderiv_of_eq (C.slim_kappa_eq j)
      (C.stage_submersion_slim R j hp
        (hη.trans (mul_lt_mul_of_pos_right (by norm_num)
          (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hΔ)))))

theorem mem_finalBase (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) ∈ C.finalBase st := by
  revert hp
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => Fin.cases ?_ (fun m => Fin.elim0 m) k) i) st
  · intro hp
    exact hp.elim fun j hj => (C.submersion_circle R j hj.1 hj.2).1.1
  · intro hp
    exact hp.elim fun j hj => (C.submersion_edge R j hj.1 hj.2.1 hj.2.2).1.1
  · intro hp
    exact hp.elim fun j hj => (C.submersion_slim R j hj.1 hj.2).1.1

end StageChain

end DifferentialGeometry.Geometry.Collapse
