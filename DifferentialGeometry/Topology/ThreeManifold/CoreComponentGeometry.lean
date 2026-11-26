module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DifferentialGeometry.Topology.Manifold.Components
public import DifferentialGeometry.Topology.Manifold.InteriorBoundary
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Geometry.Boundary.EmbeddedManifoldComponent

@[expose] public section

section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem exists_coreInclusion_mem_component (K : ConnectedComponents N.Carrier) :
    ∃ x : T.core, C.coreInclusion x ∈ N.componentSet K := by
  obtain ⟨y,hy⟩ := N.componentSet_nonempty K
  have hc : y ∈ range C.coreInclusion ∪ ⋃ b,range (C.cap b) := C.exhaustive ▸ mem_univ y
  rcases hc with ⟨x,hx⟩ | hc
  · exact ⟨x,hx ▸ hy⟩
  · obtain ⟨b,x,hx⟩ := mem_iUnion.mp hc
    have hpre : IsPreconnected (range (C.cap b)) := by
      let _ : PreconnectedSpace (ClosedCell 3) := isPreconnected_iff_preconnectedSpace.mp
        (show IsPreconnected {x : E3 | ‖x‖ ≤ 1} from by
          simpa only [closedBall,dist_zero_right] using (convex_closedBall (0:E3) 1).isPreconnected)
      exact isPreconnected_range (C.cap b).continuous
    let z : S2 := ⟨EuclideanSpace.single 0 1,by simp⟩
    let xcore := T.coreBoundarySphere b (C.attaching b z)
    refine ⟨xcore, ?_⟩
    have hcomp : ConnectedComponents.mk (C.cap b (sphereToClosedCell z)) = ConnectedComponents.mk y := by
      apply ConnectedComponents.coe_eq_coe'.mpr
      exact hpre.subset_connectedComponent ⟨x,hx⟩ ⟨sphereToClosedCell z,rfl⟩
    rw [N.mem_componentSet] at hy ⊢
    have heq : C.coreInclusion xcore = C.cap b (sphereToClosedCell z) := (C.boundary_eq b z).symm
    rw [heq,hcomp]
    exact hy

theorem exists_coreInterior_mem_component (K : ConnectedComponents N.Carrier) :
    letI := C.coreCharts
    ∃ x : T.core, (𝓡∂ 3).IsInteriorPoint x ∧ C.coreInclusion x ∈ N.componentSet K := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  obtain ⟨x,hx⟩ := C.exists_coreInclusion_mem_component K
  let U : Set T.core := C.coreInclusion ⁻¹' N.componentSet K
  have hU : IsOpen U := (N.isOpen_componentSet K).preimage C.coreInclusion.continuous
  have hUne : U.Nonempty := ⟨x,hx⟩
  obtain ⟨y,hyU,hyint⟩ := (dense_iff_inter_open.mp (ModelWithCorners.dense_interior (𝓡∂ 3))) U hU hUne
  exact ⟨y,hyint,hyU⟩

end DifferentialGeometry.Topology.SphericalCapping

end

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

open DifferentialGeometry.Geometry.Boundary

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem image_interior_core :
    let _ := C.coreCharts
    let _ := C.coreSmooth
    (Subtype.val : T.core → M.Carrier) '' (𝓡∂ 3).interior T.core = interior T.core := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  simpa only [Subtype.range_val] using image_interior_eq_of_fullRank_embedding
    (Subtype.val : T.core → M.Carrier) C.core_induced.contMDiff
    C.core_induced.isEmbedding
    (fun x => (C.core_induced.isImmersion.isImmersionAt x).mfderiv_injective (by simp))
    (by simp)

include C in
theorem closure_interior_core : closure (interior T.core) = T.core := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  simpa only [Subtype.range_val] using closure_interior_range_of_fullRank_closedEmbedding
    (Subtype.val : T.core → M.Carrier) C.core_induced.contMDiff
    C.core_compact.isClosed.isClosedEmbedding_subtypeVal
    (fun x => (C.core_induced.isImmersion.isImmersionAt x).mfderiv_injective (by simp))
    (by simp)

include C in
theorem frontier_core : frontier T.core = ⋃ b : T.Boundary, range (T.boundarySphere b) := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  have hh := image_boundary_eq_frontier_of_fullRank_closedEmbedding
    (Subtype.val : T.core → M.Carrier) C.core_induced.contMDiff
    C.core_compact.isClosed.isClosedEmbedding_subtypeVal
    (fun x => (C.core_induced.isImmersion.isImmersionAt x).mfderiv_injective (by simp))
    (by simp)
  rw [Subtype.range_val, C.core_boundary, image_iUnion] at hh
  rw [← hh]
  congr 1
  funext b
  rw [← range_comp]
  rfl

include C in
theorem coreComponent_geometry (x : T.core) :
    let W := (Subtype.val : T.core → M.Carrier) '' connectedComponent x
    IsCompact W ∧ IsConnected W ∧ closure (interior W) = W ∧
      IsPreconnected (interior W) ∧
      frontier W = ⋃ b : {b : T.Boundary //
        ∃ z, T.coreBoundarySphere b z ∈ connectedComponent x}, range (T.boundarySphere b.val) := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  let _ : CompactSpace T.core := isCompact_iff_compactSpace.mp C.core_compact
  let W := (Subtype.val : T.core → M.Carrier) '' connectedComponent x
  have hgeo := frontier_connectedComponent_eq_iUnion_boundary (n := 3)
    (M := M.Carrier) (W := T.core) (Subtype.val) C.core_induced x
  rcases hgeo with ⟨hcompact, hconn, hregular, hinterior, hfront⟩
  have hpre (b : T.Boundary) : IsPreconnected (range (T.coreBoundarySphere b)) := by
    let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_iff_connectedSpace.mp
        (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
    exact isPreconnected_range (T.coreBoundarySphere b).continuous
  refine ⟨hcompact, hconn, hregular, hinterior, ?_⟩
  ext y
  constructor
  · intro hy
    rw [hfront] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [C.core_boundary, mem_inter_iff, mem_iUnion] at hw
    obtain ⟨⟨b, hb⟩, hwC⟩ := hw
    obtain ⟨q, hq⟩ := hb
    refine mem_iUnion.mpr ⟨⟨b, ⟨q, hq ▸ hwC⟩⟩, q, ?_⟩
    simpa [SphericalTubeSystem.coreBoundarySphere] using congrArg Subtype.val hq
  · intro hy
    rw [hfront]
    obtain ⟨⟨b, hb⟩, q, hq⟩ := mem_iUnion.mp hy
    obtain ⟨z, hzC⟩ := hb
    have hmem := (hpre b).subset_connectedComponent (mem_range_self z) (mem_range_self q)
    have hqC : T.coreBoundarySphere b q ∈ connectedComponent x := by
      rw [connectedComponent_eq hzC]
      exact hmem
    refine ⟨T.coreBoundarySphere b q, ?_, ?_⟩
    · rw [C.core_boundary]
      exact ⟨mem_iUnion.mpr ⟨b, ⟨q, rfl⟩⟩, hqC⟩
    · simpa [SphericalTubeSystem.coreBoundarySphere] using hq

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem coreInclusion_mem_componentSet (K : ConnectedComponents E.capped.Carrier)
    (x : E.tubes.core) (hx : ConnectedComponents.mk (E.capping.coreInclusion x) = K)
    (y : connectedComponent x) : E.capping.coreInclusion y ∈ E.capped.componentSet K := by
  rw [ClosedOrientedManifold.mem_componentSet, ← hx]
  exact ConnectedComponents.coe_eq_coe'.mpr
    (E.capping.coreInclusion.continuous.image_connectedComponent_subset x ⟨y, y.2, rfl⟩)

end DifferentialGeometry.Topology.SphericalCutCapTransition
