import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCusp74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainLinkValues74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSmoothBases
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSmoothBasesEuclid
import DifferentialGeometry.Topology.Manifold.LinearChartMaps74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)

abbrev blockSpace_R74 : Type :=
  BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
    S.F.family.toLocalChartPacketsC14.zero => ℝ²)

abbrev edgeDomain_R74 : Set M.X :=
  gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1

def edgeParent_R74 : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.edgeDomain_R74,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5_R74 _ 1)⟩

theorem mem_edgeParent_R74 {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.edgeParent_R74 ↔ M.ψ.symm x ∈ S.edgeDomain_R74 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem edgeParent_interior_R74 : (S.edgeParent_R74 : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty_R74
  intro x _
  exact BoundarylessManifold.isInteriorPoint

theorem stageProjW_apply_R74 (j : Fin 3) (q : M.X) :
    S.stageProjW_R74 j (M.ψ q) = S.chain.toGaf02ChainE.cutQ_R74 j q := by
  change S.chain.toGaf02ChainE.cutQ_R74 j (M.ψ.symm (M.ψ q)) = _
  rw [M.ψ.symm_apply_apply]

def edgeProj_R74 (A : SmoothStageBases74 S) :
    C(S.edgeParent_R74, ↥(S.chain.toChain.finalBase_BAS 1)) where
  toFun x := ⟨S.stageProjW_R74 1 x.1,
    A.proj.mapsTo_final 1 ((mem_edgeParent_R74 (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth_R74 1).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem edgeProj_val_R74 (A : SmoothStageBases74 S) (x : S.edgeParent_R74) :
    ((S.edgeProj_R74 A x : ↥(S.chain.toChain.finalBase_BAS 1)) : BlockSpace
      (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
        S.F.family.toLocalChartPacketsC14.zero => ℝ²)) = S.stageProjW_R74 1 x.1 :=
  rfl

theorem edgeProj_smooth_R74 (A : SmoothStageBases74 S) :
    letI := A.edgeChartedSpace1
    ContMDiff W.model (𝓡 1) ∞ (S.edgeProj_R74 A) := by
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  refine contMDiff_into_linear_R74 (W := S.chain.toChain.finalBase_BAS 1) ?_
    (S.edgeProj_R74 A).continuous ?_
  · exact linearChartedSpace_R74_hlin _ _ _ _ _ _ _ _ _ _
  · exact (S.stageProjW_smooth_R74 1).comp contMDiff_subtype_val

theorem edgeProj_submersion_R74 (A : SmoothStageBases74 S) :
    letI := A.edgeChartedSpace1
    ∀ x : S.edgeParent_R74, Surjective (mfderiv W.model (𝓡 1) (S.edgeProj_R74 A) x) := by
  let _ := A.edgeChartedSpace1
  have hman := A.edge_isManifold1.1
  intro x
  refine surjective_mfderiv_of_val_ne_zero_R74 (W := S.chain.toChain.finalBase_BAS 1)
    A.edge_isManifold1.2.1 (by simp) (S.edgeProj_smooth_R74 A) x ?_
  intro hzero
  have hx := x.2
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨j, hjb, hjc, hjh⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.edge_submersion j hjb hjc hjh
  have hπx := ((S.stageProjW_smooth_R74 1) x.1).mdifferentiableAt (by simp)
  have h0 := mfderiv_comp_subtype_val_R74 (I := W.model) S.edgeParent_R74
    (g := fun z : S.edgeParent_R74 => ((S.edgeProj_R74 A z : ↥(S.chain.toChain.finalBase_BAS 1)) :
      S.blockSpace_R74)) (fun _ => rfl) x hπx
  have h0' : mfderiv W.model 𝓘(ℝ, S.blockSpace_R74) (S.stageProjW_R74 1) (M.ψ p) = 0 := by
    exact Eq.mpr (congrArg (fun y : W.Carrier =>
      mfderiv W.model 𝓘(ℝ, S.blockSpace_R74) (S.stageProjW_R74 1) y = 0) hpx)
      (h0.symm.trans hzero)
  have hπ := ((S.stageProjW_smooth_R74 1) (M.ψ p)).mdifferentiableAt (by simp)
  have hns := not_surjective_mfderiv_of_zero_R74 (ψ := (M.ψ : M.X → W.Carrier))
    (pr := S.stageProjW_R74 1)
    ((S.F.ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector _ _ j)) p
    (f := fun q => ((S.F.ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector _ _ j))
      (S.chain.toGaf02ChainE.cutQ_R74 1 q))
    (fun q => congrArg _ (S.stageProjW_apply_R74 1 q).symm) (M.ψ.mdifferentiable (by simp) p)
    hπ h0'
  exact hns hsub

def edgeHeightP_R74 : S.edgeParent_R74 → ℝ :=
  fun x => S.edgeHeightW_R74 x.1

theorem edgeHeightP_smooth_R74 : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ S.edgeHeightP_R74 :=
  S.edgeHeightW_smooth_R74.comp contMDiff_subtype_val

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
