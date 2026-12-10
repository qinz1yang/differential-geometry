module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageClouds
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTargets
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedStageData
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustmentChoice

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Model

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)

theorem first_stage_cloud_zero : stageCloud L Z 0 = globalBlockMap L Z '' circleCoreSet L
    Z 7 := by
  change projectedGlobalMap L Z Finset.univ '' circleCoreSet L Z 7 = _
  exact congrArg (fun f => f '' circleCoreSet L Z 7) (projectedGlobalMap_univ L Z)

theorem cloud_enlarged_zero :
    stageCloudEnlarged L Z 0 = globalBlockMap L Z '' circleCoreSet L Z 8 := by
  change projectedGlobalMap L Z Finset.univ '' circleCoreSet L Z 8 = _
  exact congrArg (fun f => f '' circleCoreSet L Z 8) (projectedGlobalMap_univ L Z)

theorem stage_target_zero : stageTarget L Z 0 = ⊤ := by
  classical
  apply top_unique
  intro v _
  apply mem_global_stage_target_iff.mpr
  change DifferentialGeometry.Geometry.Metric.blockRestrict Finset.univ v = v
  exact congrFun (congrArg DFunLike.coe DifferentialGeometry.Geometry.Metric.blockRestrict_univ) v

theorem first_stage_comparison_transfer
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))) {sg Γ : ℝ} (hsg : 0 ≤ sg)
    (hdim : ∀ x ∈ globalBlockMap L Z '' circleCoreSet L Z 7, Module.finrank ℝ (plane x) = 2)
    (hcs : ∀ x ∈ globalBlockMap L Z '' circleCoreSet L Z 7,
      hausdorffEDist (globalBlockMap L Z '' circleCoreSet L Z 8 ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x / Γ))
        ((AffineSubspace.mk' x (plane x) : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))) ∩
          ball x (DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x / Γ)) ≤
        ENNReal.ofReal (Γ * DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x)) :
    (∀ x ∈ stageCloud L Z 0, Module.finrank ℝ (plane x) = gafStageDim 0 ∧
      plane x ≤ stageTarget L Z 0) ∧
    ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) → X,
      (∀ x ∈ stageCloudEnlarged L Z 0, projectedGlobalMap L Z (stageTags L Z 0) (sel
          x) = x) →
      ∀ x ∈ stageCloud L Z 0,
        hausdorffEDist (stageCloudEnlarged L Z 0 ∩ ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x))) := by
  refine ⟨fun x hx => ⟨hdim x ((first_stage_cloud_zero L Z) ▸ hx), ?_⟩,
    fun sel hsel x hx => ?_⟩
  · exact (stage_target_zero L Z).symm ▸ le_top
  have hx7 : x ∈ globalBlockMap L Z '' circleCoreSet L Z 7 :=
    (first_stage_cloud_zero L Z) ▸ hx
  have hx8 : x ∈ globalBlockMap L Z '' circleCoreSet L Z 8 :=
    image_mono (circleCoreSet_mono L Z (by norm_num)) hx7
  have hF : globalBlockMap L Z (sel x) = x :=
    (congrFun (projectedGlobalMap_univ L Z) (sel x)).symm.trans
      (hsel x ((cloud_enlarged_zero L Z).symm ▸ hx8))
  have hr : DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg x = sg * ρ (sel x) := by
    have h0 := (first_cloud_scale_control L Z (L' := 0) hsg (by norm_num)).1 (sel x)
    exact (congrArg (DifferentialGeometry.Geometry.Metric.scaleRadius (scaleBlockTag L Z) sg) hF).symm.trans h0
  exact (cloud_enlarged_zero L Z).symm ▸ hr ▸ hcs x hx7

end Model

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN
  LocalChartFamilyWithZeroModelsOn.instChartedN LocalChartFamilyWithZeroModelsOn.instMetricC

end DifferentialGeometry.Geometry.Collapse
