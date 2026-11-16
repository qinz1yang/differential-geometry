module

public import DifferentialGeometry.Geometry.Collapse.ClosedModelCusp
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainLinkValues
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
public import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBasesEuclid
public import DifferentialGeometry.Topology.Manifold.LinearChartMaps

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev blockSpace : Type :=
  BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)

abbrev edgeDomain : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1

def edgeParent : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.edgeDomain,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5 _ 1)⟩

theorem mem_edgeParent {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.edgeParent ↔ M.ψ.symm x ∈ S.edgeDomain := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem edgeParent_interior : (S.edgeParent : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty
  intro x _
  exact BoundarylessManifold.isInteriorPoint

theorem stageProjW_apply (j : Fin 3) (q : M.X) :
    S.stageProjW j (M.ψ q) = S.chain.toStageChainWithPlanes.cutQ j q := by
  change S.chain.toStageChainWithPlanes.cutQ j (M.ψ.symm (M.ψ q)) = _
  rw [M.ψ.symm_apply_apply]

def edgeProj (A : SmoothStageBases S) :
    C(S.edgeParent, ↥(S.chain.toChain.finalBase 1)) where
  toFun x := ⟨S.stageProjW 1 x.1,
    A.proj.mapsTo_base 1 ((mem_edgeParent (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth 1).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem edgeProj_val (A : SmoothStageBases S) (x : S.edgeParent) :
    ((S.edgeProj A x : ↥(S.chain.toChain.finalBase 1)) : BlockSpace
      (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)) = S.stageProjW 1 x.1 :=
  rfl

theorem edgeProj_smooth (A : SmoothStageBases S) :
    letI := A.edgeChartedSpace1
    ContMDiff W.model (𝓡 1) ∞ (S.edgeProj A) := by
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  refine contMDiff_into_linear (W := S.chain.toChain.finalBase 1) ?_
    (S.edgeProj A).continuous ?_
  · exact linearChartedSpace_chartAt_eq_continuousLinearMap _ _ _ _ _ _ _ _ _ _
  · exact (S.stageProjW_smooth 1).comp contMDiff_subtype_val

theorem edgeProj_submersion (A : SmoothStageBases S) :
    letI := A.edgeChartedSpace1
    ∀ x : S.edgeParent, Surjective (mfderiv W.model (𝓡 1) (S.edgeProj A) x) := by
  let _ := A.edgeChartedSpace1
  have hman := A.edge_isManifold1.1
  intro x
  refine surjective_mfderiv_of_val_ne_zero (W := S.chain.toChain.finalBase 1)
    A.edge_isManifold1.2.1 (by simp) (S.edgeProj_smooth A) x ?_
  intro hzero
  have hx := x.2
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨j, hjb, hjc, hjh⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.edge_submersion j hjb hjc hjh
  have hπx := ((S.stageProjW_smooth 1) x.1).mdifferentiableAt (by simp)
  have h0 := mfderiv_comp_subtype_val (I := W.model) S.edgeParent
    (g := fun z : S.edgeParent => ((S.edgeProj A z : ↥(S.chain.toChain.finalBase 1)) :
      S.blockSpace)) (fun _ => rfl) x hπx
  have h0' : mfderiv W.model 𝓘(ℝ, S.blockSpace) (S.stageProjW 1) (M.ψ p) = 0 := by
    exact Eq.mpr (congrArg (fun y : W.Carrier =>
      mfderiv W.model 𝓘(ℝ, S.blockSpace) (S.stageProjW 1) y = 0) hpx)
      (h0.symm.trans hzero)
  have hπ := ((S.stageProjW_smooth 1) (M.ψ p)).mdifferentiableAt (by simp)
  have hns := not_surjective_mfderiv_of_zero (ψ := (M.ψ : M.X → W.Carrier))
    (pr := S.stageProjW 1)
    ((S.F.ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector _ _ j)) p
    (f := fun q => ((S.F.ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector _ _ j))
      (S.chain.toStageChainWithPlanes.cutQ 1 q))
    (fun q => congrArg _ (S.stageProjW_apply 1 q).symm) (M.ψ.mdifferentiable (by simp) p)
    hπ h0'
  exact hns hsub

def edgeHeightP : S.edgeParent → ℝ :=
  fun x => S.edgeHeightW x.1

theorem edgeHeightP_smooth : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ S.edgeHeightP :=
  S.edgeHeightW_smooth.comp contMDiff_subtype_val

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
