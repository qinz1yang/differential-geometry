module

public import DifferentialGeometry.Geometry.Fibration.StageChainWithAdjustmentBound
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Geometry.Fibration.CircleSlimRatioSets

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem norm_inv_smul_blockVector_le {κ : Type*} [Fintype κ] (t : κ) {R : ℝ} (hR : 0 < R)
    (y : BlockSpace (fun _ : κ => ℝ²)) :
    ‖R⁻¹ • blockVectorCLM (V := fun _ : κ => ℝ²) t y‖ ≤ R⁻¹ * ‖y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 := (blockVectorCLM (V := fun _ : κ => ℝ²) t).le_opNorm y
  have h2 := norm_blockVectorCLM_le (V := fun _ : κ => ℝ²) t
  have h3 : ‖blockVectorCLM (V := fun _ : κ => ℝ²) t y‖ ≤ ‖y‖ := by
    nlinarith [norm_nonneg y, norm_nonneg (blockVectorCLM (V := fun _ : κ => ℝ²) t)]
  exact mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hR).le

private theorem inv_smul_proj_planeAxis_GAFC {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    EuclideanSpace.proj (0 : Fin 2) (R⁻¹ • (R • planeAxis t)) = t := by
  rw [smul_smul, inv_mul_cancel₀ hR, one_smul, proj_planeAxis]

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem abs_mvfderiv_comp_sub_le_GAFC (ℓ : F →L[ℝ] ℝ)
    {f f₀ : M → F} {η : M → ℝ} {p : M} (W : TangentSpace I p) {a b : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hf₀ : MDifferentiableAt I 𝓘(ℝ, F) f₀ p)
    (hη : (fun y => ℓ (f₀ y)) =ᶠ[𝓝 p] η)
    (hℓ : ∀ v : F, |ℓ v| ≤ a * ‖v‖) (ha : 0 ≤ a)
    (hder : ‖mvfderiv I f p W - mvfderiv I f₀ p W‖ ≤ b) :
    |mvfderiv I (fun y => ℓ (f y)) p W - mvfderiv I η p W| ≤ a * b := by
  have h₁ := mvfderiv_clm_comp_apply_of_mdifferentiableAt ℓ hf W
  have h₂ := mvfderiv_clm_comp_apply_of_mdifferentiableAt ℓ hf₀ W
  rw [h₁, ← ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hη v, h₂, ← map_sub]
  exact (hℓ _).trans (mul_le_mul_of_nonneg_left hder ha)

end Calculus

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_smooth (C : StageChain P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (fun y => (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E y))) =
      (fun y => ((ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i)) (C.E y)) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (fun y => (ρ i.1)⁻¹ •
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E y))) := by
  have hfun : (fun y => (ρ i.1)⁻¹ • blockVectorCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E y))) =
      (fun y => ((ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i)) (C.E y)) := by
    funext y
    rw [vector_stageQ P.toLocalChartFamily P.zero (st := 0) (t := .inl i)
      (Finset.mem_univ _) (C.E y), smul_apply]
  refine ⟨hfun, ?_⟩
  rw [hfun]
  exact ((ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (.inl i)).contDiff.contMDiff.comp C.stage_smooth.2.2

theorem slim_smooth (C : StageChain P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    (fun y => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E y)))) =
      (fun y => ((EuclideanSpace.proj (0 : Fin 2)).comp ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))))
          (C.E y)) ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E y)))) := by
  have hfun : (fun y => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E y)))) =
      (fun y => ((EuclideanSpace.proj (0 : Fin 2)).comp ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))))
          (C.E y)) := by
    funext y
    rw [vector_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
      (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.E y),
      ContinuousLinearMap.comp_apply, smul_apply]
  refine ⟨hfun, ?_⟩
  rw [hfun]
  exact ((EuclideanSpace.proj (0 : Fin 2)).comp ((ρ i.1)⁻¹ •
    blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)))).contDiff.contMDiff.comp C.stage_smooth.2.2

theorem circle_derivative (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∃ H : ℝ, H < c 2 ∧ ∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X),
      p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 8 →
      ∀ W : TangentSpace 𝓘(ℝ, E3) p,
        ‖mvfderiv 𝓘(ℝ, E3) (fun y => (ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
              ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E y))) p W -
          mvfderiv 𝓘(ℝ, E3) (cgpCoord P.toLocalChartFamily P.zero (.inl i)) p W‖ ≤
          H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p W W) := by
  obtain ⟨H, hH, hder⟩ := C.stage_derivative_lt.2.2
  refine ⟨H, hH, fun i p hpi hη W => ?_⟩
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  set ℓ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ² :=
    (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
    with hℓ
  have hE := C.stage_smooth.2.2
  have hF := C.globalMap_smooth
  have hcont : ContinuousOn (cgpCoord P.toLocalChartFamily P.zero (.inl i))
      (ball i.1 (200 * ρ i.1)) :=
    (cgpCircleCoord_contMDiffOn P.toLocalChartFamily hj).continuousOn
  have hO : IsOpen (ball i.1 (200 * ρ i.1) ∩
      cgpCoord P.toLocalChartFamily P.zero (.inl i) ⁻¹' {v : ℝ² | ‖v‖ < 8}) :=
    hcont.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_norm continuous_const)
  have hev : (fun y => ℓ (cgpGlobalMap P.toLocalChartFamily P.zero y)) =ᶠ[𝓝 p]
      cgpCoord P.toLocalChartFamily P.zero (.inl i) := by
    filter_upwards [hO.mem_nhds ⟨hpi, hη⟩] with y hy
    obtain ⟨-, hu, -, -⟩ := C.circle_full_block i hy.1 (le_of_lt hy.2)
    rw [hℓ, smul_apply, hu, smul_smul, inv_mul_cancel₀ hri.ne', one_smul]
  have h1 := mvfderiv_clm_comp_apply_of_mdifferentiableAt ℓ ((hE p).mdifferentiableAt (by simp)) W
  have h2 := mvfderiv_clm_comp_apply_of_mdifferentiableAt ℓ ((hF p).mdifferentiableAt (by simp)) W
  rw [(C.circle_smooth i).1, h1, ← ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v, h2, ← map_sub,
    DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hri]
  calc ‖ℓ (mvfderiv 𝓘(ℝ, E3) C.E p W -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p W)‖
      ≤ (ρ i.1)⁻¹ * ‖mvfderiv 𝓘(ℝ, E3) C.E p W -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p W‖ := by
        rw [hℓ, smul_apply]
        exact norm_inv_smul_blockVector_le _ hri _
    _ ≤ (ρ i.1)⁻¹ * (H * Real.sqrt (g.inner p W W)) :=
        mul_le_mul_of_nonneg_left (hder p W) (inv_pos.mpr hri).le
    _ = H * ((ρ i.1)⁻¹ * Real.sqrt (g.inner p W W)) := by ring

theorem slim_derivative (C : StageChain P Kj Ξ Γ S eg c cw) :
    ∃ H : ℝ, H < c 2 ∧ ∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset) (p : X),
      p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 8 * (10 ^ 5 * Δ) →
      ∀ W : TangentSpace 𝓘(ℝ, E3) p,
        |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
              ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E y)))) p W -
          mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p W| ≤
          H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p W W) := by
  obtain ⟨H, hH, hder⟩ := C.stage_derivative_lt.2.2
  refine ⟨H, hH, fun i p hpi hη W => ?_⟩
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hri := hρ i.1
  set ℓ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp ((ρ i.1)⁻¹ •
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)))
    with hℓ
  have hE := C.stage_smooth.2.2
  have hF := C.globalMap_smooth
  have hcont : ContinuousOn (P.slim.centre i.1 hj).coord (ball i.1 (10 ^ 6 * Δ * ρ i.1)) :=
    (P.slim.centre i.1 hj).contMDiffOn_coord.continuousOn
  have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) :=
    congrArg (fun r : ℝ => ball i.1 (r * Δ * ρ i.1))
      (by norm_num : (1000000 : ℝ) = 10 ^ 6)
  have hO : IsOpen (ball i.1 (10 ^ 6 * Δ * ρ i.1) ∩
      (P.slim.centre i.1 hj).coord ⁻¹' {t : ℝ | |t| < 8 * (10 ^ 5 * Δ)}) :=
    hcont.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_abs continuous_const)
  have hev : (fun y => ℓ (cgpGlobalMap P.toLocalChartFamily P.zero y)) =ᶠ[𝓝 p]
      (P.slim.centre i.1 hj).coord := by
    filter_upwards [hO.mem_nhds ⟨hball ▸ hpi, hη⟩] with y hy
    obtain ⟨-, hu, -, -⟩ := C.slim_full_block i (hball ▸ hy.1) (le_of_lt hy.2)
    change EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
      blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inl i)) (cgpGlobalMap P.toLocalChartFamily P.zero y)) = _
    exact (congrArg (fun v : ℝ² => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ • v)) hu).trans
      (inv_smul_proj_planeAxis_GAFC hri.ne' _)
  have hpr : ∀ v : ℝ², |EuclideanSpace.proj (0 : Fin 2) v| ≤ ‖v‖ := fun v => by
    simpa using PiLp.norm_apply_le v (0 : Fin 2)
  have hℓbound : ∀ v, |ℓ v| ≤ (ρ i.1)⁻¹ * ‖v‖ := by
    intro v
    rw [hℓ, ContinuousLinearMap.comp_apply, smul_apply]
    exact (hpr _).trans (norm_inv_smul_blockVector_le _ hri _)
  rw [(C.slim_smooth i).1]
  refine (abs_mvfderiv_comp_sub_le_GAFC ℓ W
    ((hE p).mdifferentiableAt (by simp)) ((hF p).mdifferentiableAt (by simp))
    hev hℓbound (inv_pos.mpr hri).le (hder p W)).trans_eq ?_
  rw [DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hri]
  exact mul_left_comm _ _ _

theorem slim_axis_value (C : StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 5 * (10 ^ 5 * Δ)) :
    |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
        blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p))) -
      (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 1 / 800 := by
  have k := (C.slim_coordinate hc i hpi hη).1
  have hpr : ∀ v : ℝ², |EuclideanSpace.proj (0 : Fin 2) v| ≤ ‖v‖ := fun v => by
    simpa using PiLp.norm_apply_le v (0 : Fin 2)
  have h := hpr ((ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inl i)) ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p)) -
    planeAxis ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p))
  rw [map_sub, proj_planeAxis] at h
  exact h.trans_lt k

end StageChain

namespace StageChainWithAdjustmentBound

variable {vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem coordinates (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    ∃ H : ℝ, H < 1 / 1000 ∧
      (∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X),
        p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 5 →
        ‖(ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) -
          cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 1 / 800 ∧
        ∀ W : TangentSpace 𝓘(ℝ, E3) p,
          ‖mvfderiv 𝓘(ℝ, E3) (fun y => (ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
                ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y))) p W -
            mvfderiv 𝓘(ℝ, E3) (cgpCoord P.toLocalChartFamily P.zero (.inl i)) p W‖ ≤
            H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p W W)) ∧
      ∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset) (p : X),
        p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 5 * (10 ^ 5 * Δ) →
        |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
            blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
              ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))) -
          (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 1 / 800 ∧
        ∀ W : TangentSpace 𝓘(ℝ, E3) p,
          |mvfderiv 𝓘(ℝ, E3) (fun y => EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inl i))
                ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E y)))) p W -
            mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p W| ≤
            H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner p W W) := by
  obtain ⟨H₁, hH₁, k₁⟩ := C.toChain.circle_derivative
  obtain ⟨H₂, hH₂, k₂⟩ := C.toChain.slim_derivative
  have hc := C.c_two_lt
  refine ⟨max H₁ H₂, max_lt (hH₁.trans hc) (hH₂.trans hc), fun i p hpi hη => ⟨
    (C.toChain.circle_coordinate hc i hpi hη).1, fun W => ?_⟩,
    fun i p hpi hη => ⟨C.toChain.slim_axis_value hc i hpi hη, fun W => ?_⟩⟩
  · refine (k₁ i p hpi (by linarith) W).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · have hηnonneg := abs_nonneg
      ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
    refine (k₂ i p hpi (by linarith) W).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
