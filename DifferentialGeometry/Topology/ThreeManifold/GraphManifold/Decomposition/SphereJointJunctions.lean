module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointRegions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)

def sphereJunctions : Junctions sphereW (BoundaryTori.empty sphereW) sphereZeroDomains
    sphereCuspCores sphereSlimPieces sphereEdgeBundle sphereCircleBundle where
  cover := sphere_cover
  interiors_disjoint := sphere_interiors_disjoint
  shared_eq := sphereSlim_shared_eq
  zero_cusp_disjoint _ b := b.elim0
  horizontal := sphereHorizontal
  horizontal_disk := sphere_horizontal_disk
  edge_faces := sphere_edge_faces
  rimBase := sphereRimBase
  rimBase_smooth := contMDiff_sphereRimBase.contMDiffOn
  rim_fibre := sphereRim_fibre
  edge_region := sphere_edge_region
  local_faces := sphere_local_faces
  region_eq := sphere_region_eq
  frontier_slimExcisedRegion_eq_residualBoundary := sphere_frontier
  region_boundary := sphere_region_boundary
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet := sphere_slim
  shared_removed := sphere_shared_removed

theorem sphereJunctions_horizontal :
    sphereJunctions.horizontal = sphereHorizontal :=
  rfl

theorem sphereJunctions_rimBase (c : edgeBaseOpens) :
    sphereJunctions.rimBase c = sphereRimBase c :=
  rfl

theorem sphereJunctions_rimBase_end (a : Fin 2 × Bool) :
    sphereCircleEquiv
        (show sphereCircleBaseOpens from sphereJunctions.rimBase (sphereEdgeEndEquiv a).1).val =
      (circEndVal (finTwoEquiv a.1), circEndVal (finTwoEquiv a.1 != a.2)) := by
  change sphereCircleEquiv ((sphereRimBase (sphereEdgeEndEquiv a).1 : sphereCircleBaseOpens) :
    E2) = _
  rw [sphereEdgeEndEquiv_apply, sphereRimBase_interval,
    ContinuousLinearEquiv.apply_symm_apply, circEndVal_eq_cond]
  refine Prod.ext rfl ?_
  change cycleHandleRadius (handleRadiusParam (finTwoEquiv a.1) (iccEnd a.2).val) = _
  have h0 : cycleHandleRadius 0 = 1 := by
    rw [cycleHandleRadius_inner (by norm_num)]
    norm_num
  have h1 : cycleHandleRadius 1 = 4 := by
    rw [cycleHandleRadius_outer (by norm_num)]
    norm_num
  rcases a with ⟨i, e⟩
  dsimp only
  cases finTwoEquiv i <;> cases e <;> simp [handleRadiusParam, iccEnd, h0, h1] <;> rfl

theorem sphereSharedNear_off_region :
    Disjoint (closure (sphereSharedNear : Set sphereW.Carrier)) sphereCircleBundle.region := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := closure_sphereSharedNear hx
  have h2 := (sphereCircleRegion_subset_band hx').1
  change sphereHeight x ≤ -4 / 5 at h1
  linarith

theorem sphereSharedSafe_off_region (σ : SharedFace sphereSlimPieces) :
    Disjoint (closure (sphereSharedSafeFamily σ : Set sphereW.Carrier))
      sphereCircleBundle.region :=
  sphereSharedNear_off_region

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
