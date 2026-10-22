import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GSeamFaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GSafeNeighbourhoods
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GVertexPortLayers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereCornersAdapted

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable (J : JunctionsV2 sphereW (BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

theorem sphere_nat_card_sphereShared_GSF : Nat.card (sphereRowsW J).SphereShared_GSF = 1 := by
  have : Unique (sphereRowsW J).SphereShared_GSF :=
    { default := ⟨sphereSharedFace, sphereSharedFace_shape⟩
      uniq := fun τ => Subtype.ext (eq_sphereSharedFace τ.1) }
  exact Nat.card_unique

theorem sphere_isEmpty_torusShared_GSF : IsEmpty (sphereRowsW J).TorusShared_GSF := by
  refine ⟨fun τ => ?_⟩
  have h := τ.2
  change sphereSlimPieces.endShape τ.1.1 = .torus at h
  rw [eq_sphereSharedFace τ.1, sphereSharedFace_shape] at h
  cases h

theorem sphere_sphereSeamCount_GSF {V : VertexLayer sphereW}
    {vlink : VertexModelLink (sphereRowsW J) V} {O : PortLayer sphereW (BoundaryTori.empty sphereW) V}
    {circ : CircleRegion sphereW} {S : SeamLayer sphereW V circ}
    {F : FaceLayer sphereW (BoundaryTori.empty sphereW) V S O}
    {N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier}
    (L : SeamFacesLink (sphereRowsW J) V vlink O S F N) : S.sphereSeamCount = 1 := by
  rw [← Nat.card_fin S.sphereSeamCount, Nat.card_congr L.sphereEquiv]
  exact sphere_nat_card_sphereShared_GSF J

theorem sphere_torusSeamCount_GSF {V : VertexLayer sphereW}
    {vlink : VertexModelLink (sphereRowsW J) V} {O : PortLayer sphereW (BoundaryTori.empty sphereW) V}
    {circ : CircleRegion sphereW} {S : SeamLayer sphereW V circ}
    {F : FaceLayer sphereW (BoundaryTori.empty sphereW) V S O}
    {N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier}
    (L : SeamFacesLink (sphereRowsW J) V vlink O S F N) : S.torusSeamCount = 0 := by
  have := sphere_isEmpty_torusShared_GSF J
  rw [← Nat.card_fin S.torusSeamCount, Nat.card_congr L.torusEquiv]
  exact Nat.card_of_isEmpty

theorem sphere_exists_seams_faces_GSF (circ : CircleRegion sphereW) :
    ∃ (N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier)
      (_ : SharedSafe (sphereRowsW J) N) (V : VertexLayer sphereW)
      (vlink : VertexModelLink (sphereRowsW J) V)
      (O : PortLayer sphereW (BoundaryTori.empty sphereW) V) (_ : PortModelLink _ vlink O)
      (S : SeamLayer sphereW V circ) (F : FaceLayer sphereW (BoundaryTori.empty sphereW) V S O),
      Nonempty (SeamFacesLink (sphereRowsW J) V vlink O S F N) ∧ S.sphereSeamCount = 1 ∧
        S.torusSeamCount = 0 := by
  obtain ⟨N, hN⟩ := exists_sharedSafe_GSAFE (sphereRowsW J)
  obtain ⟨V, ⟨vlink⟩⟩ := exists_vertexLayer_G1 (sphereRowsW J)
  obtain ⟨O, olink⟩ := exists_portLayer_G1 (sphereRowsW J) V vlink
  obtain ⟨S, F, ⟨L⟩⟩ := exists_seams_faces_GSF (sphereRowsW J) V vlink circ O olink N hN
  exact ⟨N, hN, V, vlink, O, olink, S, F, ⟨L⟩, sphere_sphereSeamCount_GSF J L,
    sphere_torusSeamCount_GSF J L⟩

theorem sphere_seam_zeroSlice_GSF {V : VertexLayer sphereW}
    {vlink : VertexModelLink (sphereRowsW J) V} {O : PortLayer sphereW (BoundaryTori.empty sphereW) V}
    {circ : CircleRegion sphereW} {S : SeamLayer sphereW V circ}
    {F : FaceLayer sphereW (BoundaryTori.empty sphereW) V S O}
    {N : (sphereRowsW J).SharedFace → TopologicalSpace.Opens sphereW.Carrier}
    (L : SeamFacesLink (sphereRowsW J) V vlink O S F N) (c : Fin S.sphereSeamCount) :
    (range fun z => (S.sphereSeam c).collar (z, 0)) = {x | sphereHeight x = -15 / 17} := by
  rw [L.sphere_slim c]
  change sphereSlimPieces.endSet (L.sphereEquiv c).1.1 = _
  rw [eq_sphereSharedFace (L.sphereEquiv c).1]
  exact sphereSharedFace_set

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
