/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.ConeFreeFace
import DifferentialGeometry.Topology.PiecewiseLinear.TetrahedronDeletion

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_coneComplex_of_delete_free_tetrahedron
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    [Finite L.faces] [dE : DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K)
    (hK : IsPLBall 2 K.space) (hLK : L.faces ⊆ K.faces) {t : Finset (EuclideanSpace ℝ (Fin 3))}
    (ht : t ∈ K.faces) (_htcard : t.card = 3)
    (hdelete : ∀ u ∈ K.faces, u.card = 3 → (u ∈ L.faces ↔ u ≠ t)) :
    ∀ u ∈ (coneComplex hp).faces, u.card = 4 →
      (u ∈ (coneComplex (hp.of_faces_subset (L := K) (L' := L) hLK)).faces ↔
        u ≠ insert p t) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq (EuclideanSpace ℝ (Fin 3)))
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  intro u hu hucard
  constructor
  · intro huL
    rcases (mem_coneComplex_faces_iff (hp.of_faces_subset (L := K) (L' := L) hLK)).mp huL with
      huLface | huSingleton | ⟨s, hsL, rfl⟩
    · have hpnot : p ∉ u := (hp.of_faces_subset (L := K) (L' := L) hLK).notMem_face huLface
      intro heq
      exact hpnot (by rw [heq]; exact Finset.mem_insert_self p t)
    · rw [huSingleton] at hucard
      simp only [Finset.card_singleton] at hucard
      omega
    · intro heq
      have hpt : p ∉ t := hp.notMem_face ht
      have hps : p ∉ s := hp.notMem_face (hLK hsL)
      have hscard : s.card = 3 := by
        rw [Finset.card_insert_of_notMem hps] at hucard
        omega
      have hst : s = t := by
        have h := congrArg (fun r : Finset (EuclideanSpace ℝ (Fin 3)) => r.erase p) heq
        simpa only [Finset.erase_insert hps, Finset.erase_insert hpt] using h
      exact (hdelete s (hLK hsL) hscard).mp hsL hst
  · intro hne
    rcases (mem_coneComplex_faces_iff hp).mp hu with huK | huSingleton | ⟨s, hsK, rfl⟩
    · have hle := card_le_of_isPLBall K hK huK
      omega
    · rw [huSingleton] at hucard
      simp only [Finset.card_singleton] at hucard
      omega
    · have hps : p ∉ s := hp.notMem_face hsK
      have hscard : s.card = 3 := by
        rw [Finset.card_insert_of_notMem hps] at hucard
        omega
      have hst : s ≠ t := by
        intro hst
        exact hne (by simp [hst])
      have hsL : s ∈ L.faces := (hdelete s hsK hscard).mpr hst
      exact (mem_coneComplex_faces_iff (hp.of_faces_subset (L := K) (L' := L) hLK)).mpr
        (Or.inr (Or.inr ⟨s, hsL, rfl⟩))

theorem exists_isPLHomeomorphOn_frontier_cone_of_freeFace
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    [Finite L.faces] [dE : DecidableEq (EuclideanSpace ℝ (Fin 3))]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K)
    (hK : IsPLBall 2 K.space) (hL : IsPLBall 2 L.space) (hLK : L.faces ⊆ K.faces)
    {t : Finset (EuclideanSpace ℝ (Fin 3))} (ht : t ∈ K.faces) (htcard : t.card = 3)
    (hdelete : ∀ u ∈ K.faces, u.card = 3 → (u ∈ L.faces ↔ u ≠ t))
    (hD : IsPLBall 2 (frontier (coneComplex hp).space ∩
      convexHull ℝ ((insert p t : Finset (EuclideanSpace ℝ (Fin 3))) : Set
        (EuclideanSpace ℝ (Fin 3)))))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (htU : convexHull ℝ ((insert p t : Finset (EuclideanSpace ℝ (Fin 3))) : Set
      (EuclideanSpace ℝ (Fin 3))) ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧
      h '' frontier (coneComplex hp).space =
        frontier (coneComplex (hp.of_faces_subset (L := K) (L' := L) hLK)).space ∧
      EqOn h id Uᶜ := by
  classical
  cases Subsingleton.elim dE (Classical.decEq (EuclideanSpace ℝ (Fin 3)))
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let hpL := hp.of_faces_subset (L := K) (L' := L) hLK
  have htop : insert p t ∈ (coneComplex hp).faces := Or.inr (Or.inr ⟨t, ht, rfl⟩)
  have htopcard : (insert p t).card = 4 := by
    rw [Finset.card_insert_of_notMem (hp.notMem_face ht), htcard]
  have hdeleteCone := mem_coneComplex_of_delete_free_tetrahedron K L hp hK hLK ht htcard hdelete
  have : Finite (coneComplex hp).faces :=
    (coneComplex_faces_finite hp (Set.toFinite K.faces)).to_subtype
  have : Finite (coneComplex hpL).faces :=
    (coneComplex_faces_finite hpL (Set.toFinite L.faces)).to_subtype
  have hKcone : IsPLBall 3 (coneComplex hp).space := hp.isPLBall_of_isPLBall hK
  have hLcone : IsPLBall 3 (coneComplex hpL).space := hpL.isPLBall_of_isPLBall hL
  have hsub : (coneComplex hpL).faces ⊆ (coneComplex hp).faces := by
    rintro u (hu | rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl (hLK hu)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨s, hLK hs, rfl⟩)
  exact exists_isPLHomeomorphOn_frontier_of_delete_free_tetrahedron
    (coneComplex hp) (coneComplex hpL) hKcone hLcone hsub htop htopcard hdeleteCone hD hU htU

end DifferentialGeometry.Topology.PiecewiseLinear
