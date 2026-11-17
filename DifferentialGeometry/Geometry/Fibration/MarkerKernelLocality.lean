module

public import DifferentialGeometry.Geometry.Fibration.StageChain
public import DifferentialGeometry.Geometry.Metric.CloudManifoldLocality
public import DifferentialGeometry.Geometry.Metric.CloudManifoldKernel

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

section Row

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

open Classical in
theorem blockRestrict_stageQ (st : Fin 3) (Tg : Finset (GlobalBlockIndex P.toLocalChartFamily P.zero))
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hw : blockRestrict Tg w = 0) :
    blockRestrict Tg ((gafStageQ P.toLocalChartFamily P.zero st).starProjection w) = 0 := by
  rw [gafStageQ_starProjection]
  have h1 := congrArg (fun A => A w) (blockRestrict_comp (V := fun _ : GlobalBlockIndex
    P.toLocalChartFamily P.zero => ℝ²) (gafStageTags P.toLocalChartFamily P.zero st) Tg)
  have h2 := congrArg (fun A => A w) (blockRestrict_comp (V := fun _ : GlobalBlockIndex
    P.toLocalChartFamily P.zero => ℝ²) Tg (gafStageTags P.toLocalChartFamily P.zero st))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, Finset.inter_comm, ← h2, hw, map_zero]

open Classical in
theorem blockMarker_stageQ (st : Fin 3) (t : GlobalBlockIndex P.toLocalChartFamily P.zero)
    (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hw : blockMarkerCLM t w = 0) :
    blockMarkerCLM t ((gafStageQ P.toLocalChartFamily P.zero st).starProjection w) = 0 := by
  rw [gafStageQ_starProjection, blockMarkerCLM_apply, blockRestrict_apply]
  rw [blockMarkerCLM_apply] at hw
  split_ifs
  · exact hw
  · rfl

open Classical in
theorem marker_locality (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
      (fun x => S st * ρ (C.sel st x)) (C.plane st))
    (hO : C.slot st = .active O) (Tg : Finset (GlobalBlockIndex P.toLocalChartFamily P.zero))
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hZL : ∀ i ∈ O.I, (closedBall i (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st i))) ∩
        ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x)))).Nonempty →
      blockRestrict Tg i = 0 ∧ C.plane st i ≤ LinearMap.ker
        ((blockRestrict (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) Tg :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ]
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ]
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
    (∀ z ∈ ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x))),
      blockRestrict Tg (cloudSpectralSection (Ξ st) (fun x => S st * ρ (C.sel st x)) (C.plane st)
        O.hI z) = blockRestrict Tg z) ∧
    (∀ w ∈ O.zeroSet ∩ ball x (3 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x))), blockRestrict Tg w = 0) ∧
    (∀ z ∈ ball x (S st * ρ (C.sel st x)),
      blockRestrict Tg ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
        ((C.slot st).map z)) = 0) ∧
    ∀ (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
      (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection z ∈
        ball x (S st * ρ (C.sel st x)) → blockRestrict Tg z = 0 →
      blockRestrict Tg (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.slot st).map y))
        ψ z) = 0 := by
  have hmap : (C.slot st).map = O.ambient := by rw [hO]; rfl
  rw [hmap]
  exact O.kernel (gafStageQ P.toLocalChartFamily P.zero st) (blockRestrict Tg)
    (blockRestrict_stageQ st Tg) hx hZL

open Classical in
theorem row_marker (C : StageChain P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
      (fun x => S st * ρ (C.sel st x)) (C.plane st))
    (hO : C.slot st = .active O) (t : GlobalBlockIndex P.toLocalChartFamily P.zero)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hZL : ∀ i ∈ O.I, (closedBall i (80 * (Ξ st)⁻¹ * (S st * ρ (C.sel st i))) ∩
        ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x)))).Nonempty →
      blockMarkerCLM t i = 0 ∧ C.plane st i ≤ LinearMap.ker
        ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) t :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) :
    (∀ z ∈ ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x))),
      blockMarkerCLM t (cloudSpectralSection (Ξ st) (fun x => S st * ρ (C.sel st x)) (C.plane st)
        O.hI z) = blockMarkerCLM t z) ∧
    (∀ w ∈ O.zeroSet ∩ ball x (3 * (Ξ st)⁻¹ * (S st * ρ (C.sel st x))), blockMarkerCLM t w = 0) ∧
    (∀ z ∈ ball x (S st * ρ (C.sel st x)),
      blockMarkerCLM t ((gafStageQ P.toLocalChartFamily P.zero st).starProjection
        ((C.slot st).map z)) = 0) ∧
    ∀ (ψ : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ)
      (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      (gafStageQ P.toLocalChartFamily P.zero st).starProjection z ∈
        ball x (S st * ρ (C.sel st x)) → blockMarkerCLM t z = 0 →
      blockMarkerCLM t (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero st)
        (fun y => (gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.slot st).map y))
        ψ z) = 0 := by
  have hmap : (C.slot st).map = O.ambient := by rw [hO]; rfl
  rw [hmap]
  exact O.kernel (gafStageQ P.toLocalChartFamily P.zero st) (blockMarkerCLM t)
    (blockMarker_stageQ st t) hx hZL

end Row

end DifferentialGeometry.Geometry.Collapse
