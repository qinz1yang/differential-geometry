import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import DifferentialGeometry.Geometry.Boundary.EmbeddingFrontier
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import DifferentialGeometry.Topology.Connected.RegularClosedComponents
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import DifferentialGeometry.Topology.ThreeManifold.CutCap
import DifferentialGeometry.Geometry.Boundary.EmbeddedManifoldComponent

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
