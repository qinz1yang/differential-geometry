module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionGraph
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleSeamSides

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem nonempty_cyclePartition_of_badVertexCount_eq_zero (hsph : D.sphereSeamCount = 0)
    (hbad : D.badVertexCount = 0) : Nonempty D.CyclePartition :=
  D.nonempty_cyclePartition hsph fun f hf hS =>
    D.partitionedSphereFace_ball_of_badVertexCount_eq_zero hbad f hf hS

theorem existsUnique_face_of_isBall {k : Fin D.vertexCount} (hk : (D.vertex k).IsBall) :
    ∃! f, D.faceOwner f = k := by
  obtain ⟨x, hx⟩ := hk.boundaryImage_nonempty
  rw [← D.face_exhausted k] at hx
  obtain ⟨f, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hf, -⟩ := mem_iUnion.mp hx
  refine ⟨f, hf, fun f' hf' => ?_⟩
  by_contra hne
  have hpre := hk.isConnected_boundaryImage.isPreconnected
  have hdis := D.face_disjoint_of_faceOwner_eq hne (hf'.trans hf.symm)
  rw [D.face_eq_boundaryImage_of_isPreconnected hpre f' hf',
    D.face_eq_boundaryImage_of_isPreconnected hpre f hf, disjoint_self, bot_eq_empty] at hdis
  exact hk.boundaryImage_nonempty.ne_empty hdis

theorem torusSide_ne_of_false (c : Fin D.torusSeamCount) (k : Fin D.vertexCount)
    (hk : D.torusSide c false = some k) : D.torusSide c true ≠ some k := fun h =>
  D.torusSide_ne c k h hk

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
