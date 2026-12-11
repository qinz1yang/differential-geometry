module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimBundleRestrict
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}

theorem PreparedGraphManifoldRows.restrict_base_link (Pr : PreparedGraphManifoldRows W E) :
    Subtype.val '' ((Pr.rows.circle.restrictProj Pr.globalFaces.base) ⁻¹'
        (Subtype.val ⁻¹' Pr.rows.circle.cbase : Set Pr.globalFaces.base)) =
      Pr.rows.circle.region ∧
    (Pr.rows.circle.restrictDomain Pr.globalFaces.base : Set W.Carrier) =
      Subtype.val '' {x : Pr.rows.circle.domain |
        Pr.rows.circle.proj x ∈ range (Subtype.val : Pr.globalFaces.base → Pr.rows.circle.Base)} ∧
    Topology.IsOpenEmbedding
      (Subtype.val : Pr.globalFaces.base → Pr.rows.circle.Base) ∧
    ∀ c : Pr.globalFaces.base,
      Bijective (mfderiv (𝓡 2) (𝓡 2)
        (Subtype.val : Pr.globalFaces.base → Pr.rows.circle.Base) c) :=
  (Pr.rows.circle.toSmoothFiberBundle).restrict_link Pr.globalFaces.base
    Pr.globalFaces.cbase_subset

theorem PreparedGraphManifoldRows.restrict_base_trivialization (Pr : PreparedGraphManifoldRows W E)
    (b : Pr.globalFaces.base)
    (x : TopologicalSpace.Opens.comap (Pr.rows.circle.restrictProj Pr.globalFaces.base)
      (Pr.rows.circle.restrictNeighborhood Pr.globalFaces.base b)) :
    ((Pr.rows.circle.restrictTrivialization Pr.globalFaces.base b x).1 :
        Pr.globalFaces.base) = Pr.rows.circle.restrictProj Pr.globalFaces.base x.val :=
  (Pr.rows.circle.toSmoothFiberBundle).restrictProjection_trivialization
    Pr.globalFaces.base b x

theorem sphere_restrict_base_region
    (J : Junctions sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
      sphereSlimPieces sphereEdgeBundle sphereCircleBundle) :
    Subtype.val '' (((spherePreparedW J).toGraphManifoldRows.rows.circle.restrictProj
        (spherePreparedW J).toGraphManifoldRows.globalFaces.base) ⁻¹'
        (Subtype.val ⁻¹' (spherePreparedW J).toGraphManifoldRows.rows.circle.cbase :
          Set (spherePreparedW J).toGraphManifoldRows.globalFaces.base)) =
      (spherePreparedW J).toGraphManifoldRows.rows.circle.region :=
  ((spherePreparedW J).toGraphManifoldRows.restrict_base_link).1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
