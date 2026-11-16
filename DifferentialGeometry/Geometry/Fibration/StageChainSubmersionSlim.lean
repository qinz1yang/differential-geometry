module

public import DifferentialGeometry.Analysis.InnerProductSpace.StageRankComparison
public import DifferentialGeometry.Geometry.Fibration.StageChainChartSlim
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Geometry.Fibration.StageChainLater
public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersionInputsApplications
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct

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

theorem mvfderiv_clm_comp_apply {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] F)
    {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mvfderiv I (A ∘ f) x v = A (mvfderiv I f x v) := by
  have hA : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (fun _ : M => A) x :=
    mdifferentiableAt_const
  have h := MDifferentiableAt.mvfderiv_clm_apply (I := I)
    (A := fun _ : M => A) (v := f) hA hf
  have hv := congrArg (fun L => L v) h
  simpa [Function.comp_def, mvfderiv_const] using hv

theorem surjective_mfderiv_of_eventuallyEq {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : M → F} {x : M} {L : TangentSpace I x →L[ℝ] F} (hev : f =ᶠ[𝓝 x] f')
    (hL : HasMFDerivAt I 𝓘(ℝ, F) f' x L) (hs : Surjective L) :
    Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  rw [hev.mfderiv_eq, hL.mfderiv]
  exact hs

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
  exact mvfderiv_clm_comp_apply _ ((C.globalMap_smooth p).mdifferentiableAt (by simp)) w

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
    (R : RoughStratumCharts C) {Hd : ℝ} (hHd : Hd < c 1) :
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
    (R : RoughStratumCharts C)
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
    (R : RoughStratumCharts C) (j : P.slim.finite_centres.toFinset)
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
    (R : RoughStratumCharts C) (j : P.slim.finite_centres.toFinset)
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
  exact surjective_mfderiv_of_eventuallyEq (C.slim_kappa_eventuallyEq j hO hpl)
    (C.slim_stage_mfderiv j O p
      (O.ambient_value_deriv (slimCloud_mem j hp6 hη7) hz).2.1)
    (C.slim_stage_core R j O hp6 hη7 hz)

theorem stage_submersion_slim (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts C) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap 2 q)) p) := by
  rcases C.slot_two_active j with ⟨O, hO⟩
  exact C.stage_submersion_slim_of_active R j (O := O) hO hp hη

end StageChain

end DifferentialGeometry.Geometry.Collapse
