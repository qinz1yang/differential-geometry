/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.ConeFreeFace
import DifferentialGeometry.Topology.PiecewiseLinear.TetrahedronDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.Cone.Deletion

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_coneComplex_eraseTriangleComplex_tetrahedron_iff [dE : DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {p : E} (hp : IsConeBase p K)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 3) {t : Finset E} (ht : t ∈ K.faces)
    {u : Finset E} (hucard : u.card = 4) :
    u ∈ (coneComplex (hp.of_faces_subset (eraseTriangleComplex_faces_subset K t))).faces ↔
      u ∈ (coneComplex hp).faces ∧ u ≠ insert p t := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hpt : p ∉ t := hp.notMem_face ht
  constructor
  · rintro (hu | rfl | ⟨s, hs, rfl⟩)
    · have hle := hcard u (eraseTriangleComplex_faces_subset K t hu)
      omega
    · simp only [Finset.card_singleton] at hucard
      omega
    · have hsK := eraseTriangleComplex_faces_subset K t hs
      have hps : p ∉ s := hp.notMem_face hsK
      have hscard : s.card = 3 := by
        rw [Finset.card_insert_of_notMem hps] at hucard
        omega
      have hst := ((mem_eraseTriangleComplex_triangle_iff K t hcard hscard).mp hs).2
      refine ⟨Or.inr (Or.inr ⟨s, hsK, rfl⟩), ?_⟩
      intro heq
      have h := congrArg (fun r : Finset E => r.erase p) heq
      rw [Finset.erase_insert hps, Finset.erase_insert hpt] at h
      exact hst h
  · rintro ⟨hu | rfl | ⟨s, hs, rfl⟩, hut⟩
    · have hle := hcard u hu
      omega
    · simp only [Finset.card_singleton] at hucard
      omega
    · have hps : p ∉ s := hp.notMem_face hs
      have hscard : s.card = 3 := by
        rw [Finset.card_insert_of_notMem hps] at hucard
        omega
      refine Or.inr (Or.inr ⟨s, ?_, rfl⟩)
      apply (mem_eraseTriangleComplex_triangle_iff K t hcard hscard).mpr
      exact ⟨hs, fun hst => hut (congrArg (fun r : Finset E => insert p r) hst)⟩

theorem exists_isPLHomeomorphOn_frontier_coneComplex_eraseTriangleComplex
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K) (hK : IsPLBall 2 K.space)
    {t s : Finset (EuclideanSpace ℝ (Fin 3))} (ht : t ∈ K.faces) (htcard : t.card = 3)
    (hs : s.Nonempty) (hst : s ⊆ t) (hsne : s ≠ t)
    (htrace : (@boundaryComplex _ _ _ (Classical.decEq _) 2 K).space ∩
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset _) : Set (EuclideanSpace ℝ (Fin 3))))
    (hR : IsPLBall 2 (eraseTriangleComplex K t).space)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (htU : convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧
      h '' frontier (@coneComplex _ _ _ (Classical.decEq _) p K hp).space =
        frontier (@coneComplex _ _ _ (Classical.decEq _) p (eraseTriangleComplex K t)
          (hp.of_faces_subset (eraseTriangleComplex_faces_subset K t))).space ∧ EqOn h id Uᶜ := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let L := eraseTriangleComplex K t
  let _ : Finite L.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
  have hcard : ∀ s ∈ K.faces, s.card ≤ 3 := fun s hs => card_le_of_isPLBall K hK hs
  have hdelete : ∀ u ∈ K.faces, u.card = 3 → (u ∈ L.faces ↔ u ≠ t) := by
    intro u hu hucard
    change u ∈ (eraseTriangleComplex K t).faces ↔ u ≠ t
    rw [mem_eraseTriangleComplex_triangle_iff K t hcard hucard]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  have hD : IsPLBall 2 (frontier (coneComplex hp).space ∩
      convexHull ℝ ((insert p t : Finset (EuclideanSpace ℝ (Fin 3))) : Set
        (EuclideanSpace ℝ (Fin 3)))) :=
    isPLBall_frontier_coneComplex_inter_convexHull_insert (dE := Classical.decEq _) (n := 1)
      (by simp) K hp hK ht htcard hs hst hsne
      (by simpa only [Finset.coe_erase] using htrace)
  obtain ⟨h, hh, himage, hfix⟩ := exists_isPLHomeomorphOn_frontier_cone_of_freeFace
    (dE := Classical.decEq _) K L hp hK hR (eraseTriangleComplex_faces_subset K t) ht htcard
      hdelete hD hU (by simpa only [Finset.coe_insert] using htU)
  exact ⟨h, hh, by simpa only [L] using himage, hfix⟩

end DifferentialGeometry.Topology.PiecewiseLinear
