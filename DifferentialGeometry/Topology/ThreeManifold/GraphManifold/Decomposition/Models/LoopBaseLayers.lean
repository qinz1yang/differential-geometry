module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Layers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopCircleData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopVertexFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopVerticalBase

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Decomposition

def loopVertexLayer : VertexLayer (Geometrization.carrier standardThreeSphereLift.{0}) where
  vertexCount := 2
  vertex := loopCertificateVertex

def loopEdgeLayer : EdgeLayer (Geometrization.carrier standardThreeSphereLift.{0}) where
  handleCount := 1
  handle := fun _ => standardLoopBallHandleCycle.handle loopVertexIndex
  edgeCircleCount := 0
  edgeCircle := fun e => e.elim0

def loopPortLayer : PortLayer (Geometrization.carrier standardThreeSphereLift.{0})
    (Geometrization.GraphPresentation.BoundaryTori.empty (Geometrization.carrier standardThreeSphereLift.{0})) loopVertexLayer where
  external_exhausted := by
    rw [Geometrization.GraphPresentation.BoundaryTori.empty_image]
    exact closedCarrier_boundary_eq_empty _
  externalOwner := fun i => i.elim0
  external_owned := fun i => i.elim0

def loopSeamLayer : SeamLayer (Geometrization.carrier standardThreeSphereLift.{0})
    loopVertexLayer loopCircleRegionData where
  torusSeamCount := 0
  torusSeam := fun c => c.elim0
  torusSide := fun c => c.elim0
  torusSide_neg := fun c => c.elim0
  torusSide_pos := fun c => c.elim0
  torusSeam_disjoint := fun c => c.elim0
  sphereSeamCount := 0
  sphereSeam := fun c => c.elim0
  sphereSide := fun c => c.elim0
  sphereSide_neg := fun c => c.elim0
  sphereSide_pos := fun c => c.elim0
  sphereSeam_disjoint := fun c => c.elim0
  sphere_torus_seam_disjoint := fun c => c.elim0

theorem loopCoverLayer : CoverLayer (Geometrization.carrier standardThreeSphereLift.{0})
    loopVertexLayer loopEdgeLayer loopCircleRegionData where
  cover := by
    simp only [loopVertexLayer,loopEdgeLayer,iUnion_of_empty,union_empty,iUnion_const]
    exact loopCertificateVertex_cover
  vertex_disjoint := loopCertificateVertex_disjoint
  handle_disjoint := by
    intro h h' hne
    have he : h = h' := by
      apply Fin.ext
      have hh : h.val < 1 := h.isLt
      have hh' : h'.val < 1 := h'.isLt
      omega
    exact False.elim (hne he)
  edgeCircle_disjoint := fun e => e.elim0
  vertex_handle_disjoint := fun k _h => loopCertificateVertex_handle_disjoint k
  edgeCircle_vertex_disjoint := fun e => e.elim0
  edgeCircle_handle_disjoint := fun e => e.elim0
  circ_vertex_disjoint := loopCertificateVertex_region_disjoint
  circ_handle_disjoint := fun _h =>
    loopCircleRegion_raw_disjoint.mono_right
      (interior_mono fun _ hp => Or.inr (mem_iUnion.mpr ⟨loopVertexIndex, hp⟩))
  circ_edgeCircle_disjoint := fun e => e.elim0

theorem loopVerticalLayer : VerticalLayer (Geometrization.carrier standardThreeSphereLift.{0})
    loopEdgeLayer loopCircleRegionData where
  vertical_fibre := fun _h t => ⟨loopHandleBase t,loopHandle_vertical_fibre t⟩
  edgeCircle_vertical := fun e => e.elim0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
