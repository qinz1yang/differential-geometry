module

public import DifferentialGeometry.Topology.Surface.Recognition.DiskFaceRecognition

@[expose] public section

set_option autoImplicit false

open Set Function Topology

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

structure EmbeddedFacePartition (Y : Type*) [TopologicalSpace Y] where
  diskCount : ℕ
  pieceCount : ℕ
  disk : Fin diskCount → Set Y
  piece : Fin pieceCount → Set Y
  side : Fin diskCount → Fin pieceCount
  isClosed_disk : ∀ i, IsClosed (disk i)
  isClosed_piece : ∀ j, IsClosed (piece j)
  piece_nonempty : ∀ j, (piece j).Nonempty
  cover : (⋃ i, disk i) ∪ (⋃ j, piece j) = univ
  disk_disjoint : Pairwise (Disjoint on disk)
  piece_disjoint : Pairwise (Disjoint on piece)
  side_spec : ∀ i j, (disk i ∩ piece j).Nonempty → side i = j
  degree : ∀ j, (Finset.univ.filter (fun i => side i = j)).card = 0 ∨
    (Finset.univ.filter (fun i => side i = j)).card = 2
  disk_param : ∀ i, ∃ h : Disk 2 → Y, Continuous h ∧ Injective h ∧ range h = disk i ∧
    h '' diskSphere 2 = disk i ∩ piece (side i)
  annulus_param : ∀ j, (Finset.univ.filter (fun i => side i = j)).card = 2 →
    ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1 → Y, Continuous e ∧
      Injective e ∧ range e = piece j ∧ ∀ i, side i = j →
        disk i ∩ piece j = e '' {q | (q.2 : ℝ) = 0} ∨ disk i ∩ piece j = e '' {q | (q.2 : ℝ) = 1}
  circle_base : ∀ j, (Finset.univ.filter (fun i => side i = j)).card = 0 →
    ∃ p : piece j → Circle, Continuous p ∧ IsOpenMap p

namespace EmbeddedFacePartition

variable {Y : Type*} [TopologicalSpace Y] (P : Surface.EmbeddedFacePartition Y)

theorem pieceCount_eq_one_and_diskCount [ConnectedSpace Y] :
    P.pieceCount = 1 ∧ (P.diskCount = 0 ∨ P.diskCount = 2) := by
  have h := disk_face_count_dichotomy P.disk P.piece P.isClosed_disk P.isClosed_piece
    P.piece_nonempty P.cover P.disk_disjoint P.piece_disjoint P.side P.side_spec P.degree
  simpa only [Fintype.card_fin] using h

theorem pieceCount_eq_one [ConnectedSpace Y] : P.pieceCount = 1 :=
  P.pieceCount_eq_one_and_diskCount.1

theorem diskCount_eq_two_of_sphere (φ : Y ≃ₜ SphereTwo) : P.diskCount = 2 := by
  have h := disk_face_count_sphereTwo φ P.disk P.piece P.isClosed_disk P.isClosed_piece
    P.piece_nonempty P.cover P.disk_disjoint P.piece_disjoint P.side P.side_spec P.degree
    P.circle_base
  simpa only [Fintype.card_fin] using h.2

theorem diskCount_eq_zero_of_torus (φ : Y ≃ₜ Circle × Circle) : P.diskCount = 0 := by
  have h := disk_face_count_torus φ P.disk P.piece P.isClosed_disk P.isClosed_piece
    P.piece_nonempty P.cover P.disk_disjoint P.piece_disjoint P.side P.side_spec P.degree
    P.disk_param P.annulus_param
  simpa only [Fintype.card_fin] using h.2

theorem exists_piece_eq_univ_of_diskCount_eq_zero [ConnectedSpace Y] (h0 : P.diskCount = 0) :
    ∃ j, P.piece j = univ := by
  have h1 := P.pieceCount_eq_one
  refine ⟨⟨0, by omega⟩, eq_univ_of_forall fun y => ?_⟩
  have hy : y ∈ (⋃ i, P.disk i) ∪ (⋃ j, P.piece j) := P.cover ▸ mem_univ y
  rcases hy with hy | hy
  · obtain ⟨i, -⟩ := mem_iUnion.mp hy
    exact (Fin.elim0 (h0 ▸ i))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
    exact hj0 ▸ hj

theorem exists_piece_eq_univ_of_torus (φ : Y ≃ₜ Circle × Circle) : ∃ j, P.piece j = univ := by
  have : ConnectedSpace Y := φ.symm.surjective.connectedSpace φ.symm.continuous
  exact P.exists_piece_eq_univ_of_diskCount_eq_zero (P.diskCount_eq_zero_of_torus φ)

end EmbeddedFacePartition

end DifferentialGeometry.Topology.Surface
