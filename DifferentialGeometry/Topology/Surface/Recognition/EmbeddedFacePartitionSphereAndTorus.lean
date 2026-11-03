module

public import DifferentialGeometry.Topology.Surface.Recognition.EmbeddedFacePartition

@[expose] public section

set_option autoImplicit false

open Set Function Topology

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

def torusFacePartition : EmbeddedFacePartition (Circle × Circle) where
  diskCount := 0
  pieceCount := 1
  disk := fun i => i.elim0
  piece := fun _ => univ
  side := fun i => i.elim0
  isClosed_disk := fun i => i.elim0
  isClosed_piece := fun _ => isClosed_univ
  piece_nonempty := fun _ => univ_nonempty
  cover := by simp [iUnion_const]
  disk_disjoint := fun i => i.elim0
  piece_disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
  side_spec := fun i => i.elim0
  degree := fun _ => Or.inl (by simp)
  disk_param := fun i => i.elim0
  annulus_param := fun _ h => by simp at h
  circle_base := fun _ _ => ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val,
    isOpenMap_fst.comp (Homeomorph.Set.univ (Circle × Circle)).isOpenMap⟩

theorem torusFacePartition_diskCount : torusFacePartition.diskCount = 0 :=
  torusFacePartition.diskCount_eq_zero_of_torus (Homeomorph.refl _)

theorem no_diskFree_sphere_partition (P : EmbeddedFacePartition SphereTwo) :
    P.diskCount ≠ 0 := by
  rw [P.diskCount_eq_two_of_sphere (Homeomorph.refl _)]
  decide

end DifferentialGeometry.Topology.Surface
