/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Schoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.Cone.Deletion
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplyEmbedded
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
public import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.PushProperty
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Analysis.Convex.CompactFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.FreeDiskCell

@[expose] public section

section ConeFreeFace

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem frontier_coneComplex_inter_convexHull_insert [dE : DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 2) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {p : E} (hp : IsConeBase p L) (hL : IsPLBall (n + 1) L.space)
    {t s : Finset E} (ht : t ∈ L.faces) (hs : s.Nonempty)
    (htrace : (boundaryComplex (n + 1) L).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E)) :
    frontier (coneComplex hp).space ∩ convexHull ℝ ((insert p t : Finset E) : Set E) =
      convexHull ℝ (t : Set E) ∪
        ⋃ v ∈ s, convexHull ℝ ((insert p (t.erase v) : Finset E) : Set E) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let hpB := hp.of_faces_subset (boundaryComplex_faces_subset (n + 1) L)
  have hpt : p ∉ t := hp.notMem_face ht
  have hapex : p ∈ ⋃ v ∈ s, convexHull ℝ ((insert p (t.erase v) : Finset E) : Set E) := by
    obtain ⟨v, hv⟩ := hs
    exact mem_iUnion₂.mpr ⟨v, hv, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
  rw [frontier_coneComplex hn hp hL]
  apply Subset.antisymm
  · rintro x ⟨hxL | hxB, hxT⟩
    · rcases exists_combo_of_mem_convexHull_insert hpt hxT with rfl | ⟨z, hz, r, hr, -, hxr⟩
      · exact (hp.notMem_space hxL).elim
      · have hxz := hp.radial z (L.convexHull_subset_space ht hz) x hxL r hr hxr
        exact Or.inl (hxz.symm ▸ hz)
    · rcases (mem_coneComplex_space_iff hpB).mp hxB with rfl | ⟨z, hz, r, hr, hr1, rfl⟩
      · exact Or.inr hapex
      · rcases exists_combo_of_mem_convexHull_insert hpt hxT with hxp | ⟨w, hw, q, hq, -, hxq⟩
        · rw [hxp]
          exact Or.inr hapex
        · have hzw := hp.radial.eq_of_add_smul_eq (boundaryComplex_space_subset (n + 1) L hz)
            (L.convexHull_subset_space ht hw) hr hq hxq
          have hzT : z ∈ convexHull ℝ (t : Set E) := hzw.symm ▸ hw
          obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (htrace ▸ (show z ∈
            (boundaryComplex (n + 1) L).space ∩ convexHull ℝ (t : Set E) from ⟨hz, hzT⟩))
          exact Or.inr (mem_iUnion₂.mpr ⟨v, hv, mem_convexHull_insert_of_combo hzv hr.le hr1⟩)
  · rintro x (hxT | hxR)
    · exact ⟨Or.inl (L.convexHull_subset_space ht hxT),
        convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p t)) hxT⟩
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxR
      have hxT := convexHull_mono (Finset.coe_subset.mpr
        (Finset.insert_subset_insert p (Finset.erase_subset v t))) hxv
      refine ⟨Or.inr ?_, hxT⟩
      rcases exists_combo_of_mem_convexHull_insert (show p ∉ t.erase v from
        fun h => hpt (Finset.mem_of_mem_erase h)) hxv with rfl | ⟨z, hz, r, hr, hr1, rfl⟩
      · exact apex_mem_coneComplex_space hpB
      · have hzB : z ∈ (boundaryComplex (n + 1) L).space :=
          (htrace.symm ▸ (show z ∈ ⋃ w ∈ s, convexHull ℝ ((t.erase w : Finset E) : Set E) from
            mem_iUnion₂.mpr ⟨v, hv, hz⟩)).1
        exact (mem_coneComplex_space_iff hpB).mpr (Or.inr ⟨z, hzB, r, hr, hr1, rfl⟩)

theorem isPLBall_frontier_coneComplex_inter_convexHull_insert [dE : DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 2) (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {p : E} (hp : IsConeBase p L) (hL : IsPLBall (n + 1) L.space)
    {t s : Finset E} (ht : t ∈ L.faces) (htcard : t.card = n + 2)
    (hs : s.Nonempty) (hst : s ⊆ t) (hsne : s ≠ t)
    (htrace : (boundaryComplex (n + 1) L).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E)) :
    IsPLBall (n + 1) (frontier (coneComplex hp).space ∩
      convexHull ℝ ((insert p t : Finset E) : Set E)) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hpt : p ∉ t := hp.notMem_face ht
  have hps : p ∉ s := fun h => hpt (hst h)
  have hT : AffineIndependent ℝ ((↑) : ↥(insert p t : Finset E) → E) := by
    have h := hp.indep t ht
    rwa [← Finset.coe_insert] at h
  have hTcard : (insert p t).card = (n + 1) + 2 := by
    rw [Finset.card_insert_of_notMem hpt, htcard]
  have hsT : insert p s ⊆ insert p t := Finset.insert_subset_insert p hst
  have hne : insert p s ≠ insert p t := by
    intro heq
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hsne⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hps, Finset.card_insert_of_notMem hpt] at hc
    omega
  have hball := isPLBall_simplexAvoiding_singleton hT hTcard hsT (Finset.insert_nonempty p s) hne
  rw [simplexAvoiding_singleton_space] at hball
  rw [frontier_coneComplex_inter_convexHull_insert hn L hp hL ht hs htrace]
  have heq : (⋃ v ∈ insert p s, convexHull ℝ (((insert p t).erase v : Finset E) : Set E)) =
      convexHull ℝ (t : Set E) ∪
        ⋃ v ∈ s, convexHull ℝ ((insert p (t.erase v) : Finset E) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inl (by simpa only [Finset.erase_insert hpt] using hxv)
      · exact Or.inr (mem_iUnion₂.mpr ⟨v, hv, by
          simpa only [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hv hps).symm] using hxv⟩)
    · rintro (hx | hx)
      · exact mem_iUnion₂.mpr ⟨p, Finset.mem_insert_self p s, by
          simpa only [Finset.erase_insert hpt] using hx⟩
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨v, Finset.mem_insert_of_mem hv, by
          simpa only [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hv hps).symm] using hxv⟩
  exact heq ▸ hball

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeFreeFace

section ConeDeletion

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

end ConeDeletion

section ConeStraightening

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_straighten_cone_of_isGlueIso_planar
    [dE : DecidableEq (EuclideanSpace ℝ (Fin 3))] [dP : DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces] [Finite L.faces]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K) (hL : IsPLBall 2 L.space)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hIso : IsGlueIso K L φ ψ)
    {t₀ : Finset (EuclideanSpace ℝ (Fin 3))} (ht₀ : t₀ ∈ K.faces) (ht₀card : t₀.card = 3)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hKU : (coneComplex hp).space ⊆ U) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧ h '' frontier (coneComplex hp).space =
        frontier (convexHull ℝ ((insert p t₀ : Finset _) : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      EqOn h id Uᶜ := by
  cases Subsingleton.elim dE (Classical.decEq _)
  cases Subsingleton.elim dP (Classical.decEq _)
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  have hK : IsPLBall 2 K.space := hL.of_isPLHomeomorphOn hIso.symm.isPLHomeomorphOn
  by_cases heq : K.space = convexHull ℝ (t₀ : Set (EuclideanSpace ℝ (Fin 3)))
  · have hspace : (coneComplex hp).space =
        convexHull ℝ ((insert p t₀ : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x
      rw [mem_coneComplex_space_iff, heq]
      constructor
      · rintro (rfl | ⟨z, hz, r, hr, hr1, rfl⟩)
        · exact subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
        · exact mem_convexHull_insert_of_combo hz hr.le hr1
      · exact exists_combo_of_mem_convexHull_insert (hp.notMem_face ht₀)
    refine ⟨Homeomorph.refl _, ?_, ?_, fun _ _ => rfl⟩
    · exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
        (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx⟩
    · change id '' frontier (coneComplex hp).space = _
      rw [image_id, hspace]
  · obtain ⟨t, s, ht, htcard, htt₀, hs, hst, hscard, htrace, -, hball⟩ :=
      exists_isPLBall_eraseTriangleComplex_of_isGlueIso_planar K L hIso hL ht₀ ht₀card heq
    have hsne : s ≠ t := by
      intro h
      have hc := congrArg Finset.card h
      omega
    have htU : convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U :=
      ((coneComplex hp).convexHull_subset_space (Or.inr (Or.inr ⟨t, ht, rfl⟩))).trans hKU
    obtain ⟨g, hg, hgK, hgfix⟩ := exists_isPLHomeomorphOn_frontier_coneComplex_eraseTriangleComplex
      K hp hK ht htcard (K.nonempty_of_mem_faces hs) hst hsne
      (by simpa only [Finset.coe_erase] using htrace) hball hU (by simpa only [Finset.coe_insert]
          using htU)
    let K' := eraseTriangleComplex K t
    let L' := eraseTriangleComplex L (t.image φ)
    let _ : Finite K'.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
    let _ : Finite L'.faces := (eraseTriangleComplex_faces_finite L (t.image φ)).to_subtype
    let hp' := hp.of_faces_subset (eraseTriangleComplex_faces_subset K t)
    have hIso' : IsGlueIso K' L' φ ψ := hIso.eraseTriangleComplex ht
    have hL' : IsPLBall 2 L'.space := hball.of_isPLHomeomorphOn hIso'.isPLHomeomorphOn
    have ht₀' : t₀ ∈ K'.faces :=
      (mem_eraseTriangleComplex_triangle_iff K t
        (fun u hu => card_le_of_isPLBall K hK hu) ht₀card).mpr ⟨ht₀, htt₀.symm⟩
    have hK'U : (coneComplex hp').space ⊆ U := by
      intro x hx
      apply hKU
      rcases (mem_coneComplex_space_iff hp').mp hx with rfl | ⟨z, hz, r, hr, hr1, rfl⟩
      · exact apex_mem_coneComplex_space hp
      · exact (mem_coneComplex_space_iff hp).mpr (Or.inr ⟨z,
          space_mono_of_faces_subset (eraseTriangleComplex_faces_subset K t) hz, r, hr, hr1, rfl⟩)
    obtain ⟨H, hH, hHK, hHfix⟩ := exists_isPLHomeomorphOn_straighten_cone_of_isGlueIso_planar
      K' L' hp' hL' hIso' ht₀' ht₀card hU hK'U
    refine ⟨g.trans H, hg.trans hH, ?_, ?_⟩
    · change (fun x => H (g x)) '' frontier (coneComplex hp).space = _
      rw [← image_image H g, hgK]
      exact hHK
    · intro x hx
      change H (g x) = x
      rw [hgfix hx, id_eq]
      exact hHfix hx
termination_by {u ∈ K.faces | u.card = 3}.ncard
decreasing_by
  exact ncard_triangles_eraseTriangleComplex_lt K t ht htcard (fun u hu => card_le_of_isPLBall K hK
      hu)

theorem isSimplyEmbedded_frontier_coneComplex [dE : DecidableEq (EuclideanSpace ℝ (Fin 3))]
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsConeBase p K) (hK : IsPLBall 2 K.space) :
    IsSimplyEmbedded (frontier (coneComplex hp).space) := by
  classical
  cases Subsingleton.elim dE (Classical.decEq _)
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  have hC : IsPLBall 3 (coneComplex hp).space := hp.isPLBall_of_isPLBall hK
  refine ⟨hC.isPLSphere_frontier, fun W hW hWo hCW => ?_⟩
  have hCU : (coneComplex hp).space ⊆ W :=
    DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
      hC.isPolyhedron.isCompact hW hWo hCW
  obtain ⟨A, L, φ, ψ, hA, hAfin, hLfin, hL, hIso⟩ := exists_isSubdivision_isGlueIso_planar K hK
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let hpA := hp.of_isSubdivision hA
  have hAC : (coneComplex hpA).space = (coneComplex hp).space := (coneComplex_isSubdivision hp
      hA).space_eq
  have hAball : IsPLBall 2 A.space := hL.of_isPLHomeomorphOn hIso.symm.isPLHomeomorphOn
  obtain ⟨x, hx⟩ := hAball.nonempty
  obtain ⟨s, hs, -⟩ := A.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htcard⟩ := exists_face_superset_card_eq_of_isPLBall A hAball hs
  obtain ⟨h, hh, himage, hfix⟩ := exists_isPLHomeomorphOn_straighten_cone_of_isGlueIso_planar
    A L hpA hL hIso ht htcard hWo (fun x hx => hCU (hAC ▸ hx))
  refine ⟨insert p t, h, ?_, ?_, hh, ?_, hfix⟩
  · have h := hpA.indep t ht
    rwa [← Finset.coe_insert] at h
  · rw [Finset.card_insert_of_notMem (hpA.notMem_face ht), htcard]
  · rwa [hAC] at himage

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeStraightening

section SphericalTriangleDeletion

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eraseTriangleComplex_space_eq_closure_sdiff_convexHull
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hpure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = 3) :
    (eraseTriangleComplex K t).space = closure (K.space \ convexHull ℝ (t : Set E)) := by
  classical
  rw [closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy K K (Subset.refl _) ht]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨u, hu, hucard, hut, hsu, hs⟩, hxs⟩ :=
      (eraseTriangleComplex K t).mem_space_iff.mp hx
    have hut' : ¬u ⊆ t := fun h => hut (Finset.eq_of_subset_of_card_le h (by omega))
    exact (subcomplexGeneratedBy K {r | ¬r ⊆ t}).convexHull_subset_space
      ⟨u, ⟨hu, hut'⟩, hsu, hs⟩ hxs
  · intro x hx
    obtain ⟨s, ⟨r, hr, hsr, hs⟩, hxs⟩ :=
      (subcomplexGeneratedBy K {r | ¬r ⊆ t}).mem_space_iff.mp hx
    obtain ⟨u, hu, hru, hucard⟩ := hpure r hr.1
    have hut : u ≠ t := fun h => hr.2 (h ▸ hru)
    exact (eraseTriangleComplex K t).convexHull_subset_space
      ⟨u, hu, hucard, hut, hsr.trans hru, hs⟩ hxs

theorem isPLBall_eraseTriangleComplex_of_isPLSphere_two
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    {t : Finset E} (ht : t ∈ K.faces) (htcard : t.card = 3) :
    IsPLBall 2 (eraseTriangleComplex K t).space := by
  rw [eraseTriangleComplex_space_eq_closure_sdiff_convexHull K
    (fun s hs => exists_face_superset_card_eq_of_isPLSphere K hK hs) ht htcard]
  exact hK.isPLBall_closure_sdiff (isPLBall_convexHull_of_affineIndependent t (K.indep ht) htcard)
    (K.convexHull_subset_space ht)

end DifferentialGeometry.Topology.PiecewiseLinear

end SphericalTriangleDeletion

section ConvexStraightening

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_frontier_of_convex
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : Convex ℝ C) (hball : IsPLBall 3 C) :
    IsSimplyEmbedded (frontier C) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hS : IsPLSphere 2 (frontier C) := hball.isPLSphere_frontier
  obtain ⟨K, hKfin, hKspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 2 K.space := hKspace.symm ▸ hS
  obtain ⟨p, hp⟩ := hball.interior_nonempty
  let hpK := isConeBase_of_space_subset_frontier_convex hC hball.isPolyhedron.isClosed hp K
      hKspace.le
  have hcone : (coneComplex hpK).space = C :=
    coneComplex_space_eq_of_convex hC hball.isPolyhedron.isCompact (interior_subset hp) hpK hKspace
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htcard⟩ := exists_face_superset_card_eq_of_isPLSphere K hK hs
  let R := eraseTriangleComplex K t
  let _ : Finite R.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
  have hR : IsPLBall 2 R.space := isPLBall_eraseTriangleComplex_of_isPLSphere_two K hK ht htcard
  let hpR := hpK.of_faces_subset (eraseTriangleComplex_faces_subset K t)
  have hRcone : IsPLBall 3 (coneComplex hpR).space := hpR.isPLBall_of_isPLBall hR
  let _ : Finite (coneComplex hpK).faces := (coneComplex_faces_finite hpK hKfin).to_subtype
  let _ : Finite (coneComplex hpR).faces :=
    (coneComplex_faces_finite hpR (eraseTriangleComplex_faces_finite K t)).to_subtype
  have hsub : (coneComplex hpR).faces ⊆ (coneComplex hpK).faces := by
    rintro u (hu | rfl | ⟨v, hv, rfl⟩)
    · exact Or.inl (eraseTriangleComplex_faces_subset K t hu)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨v, eraseTriangleComplex_faces_subset K t hv, rfl⟩)
  have htop : insert p t ∈ (coneComplex hpK).faces := Or.inr (Or.inr ⟨t, ht, rfl⟩)
  have htopcard : (insert p t).card = 4 := by
    rw [Finset.card_insert_of_notMem (hpK.notMem_face ht), htcard]
  have hdelete : ∀ u ∈ (coneComplex hpK).faces, u.card = 4 →
      (u ∈ (coneComplex hpR).faces ↔ u ≠ insert p t) := by
    intro u hu hucard
    simpa only [hu, true_and] using mem_coneComplex_eraseTriangleComplex_tetrahedron_iff K hpK
      (fun v hv => card_le_of_isPLSphere K hK hv) ht hucard
  have hpatch : frontier (coneComplex hpK).space ∩
      convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) =
        convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hcone, ← hKspace]
    exact hpK.space_inter_convexHull_insert ht
  have hD : IsPLBall 2 (frontier (coneComplex hpK).space ∩
      convexHull ℝ ((insert p t : Finset _) : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [hpatch]
    exact isPLBall_convexHull_of_affineIndependent t (K.indep ht) htcard
  have hsimple := isSimplyEmbedded_frontier_coneComplex R hpR hR
  refine ⟨hS, fun W hW hWo hSW => ?_⟩
  have hCW : C ⊆ W := DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
    hball.isPolyhedron.isCompact hW hWo hSW
  have hconeW : (coneComplex hpK).space ⊆ W := hcone ▸ hCW
  have hRsub : (coneComplex hpR).space ⊆ (coneComplex hpK).space := space_mono_of_faces_subset hsub
  have hRfrontW : frontier (coneComplex hpR).space ⊆ W :=
    hRcone.isPolyhedron.isClosed.frontier_subset.trans (hRsub.trans hconeW)
  obtain ⟨g, hg, hgC, hgfix⟩ := exists_isPLHomeomorphOn_frontier_of_delete_free_tetrahedron
    (coneComplex hpK) (coneComplex hpR) (hcone.symm ▸ hball) hRcone hsub htop htopcard hdelete
    hD hWo (((coneComplex hpK).convexHull_subset_space htop).trans hconeW)
  obtain ⟨T, H, hT, hTcard, hH, hHC, hHfix⟩ := hsimple.2 W hW hWo hRfrontW
  refine ⟨T, g.trans H, hT, hTcard, hg.trans hH, ?_, ?_⟩
  · change (fun x => H (g x)) '' frontier C = _
    rw [← image_image H g, ← hcone, hgC]
    exact hHC
  · intro x hx
    change H (g x) = x
    rw [hgfix hx, id_eq]
    exact hHfix hx

end DifferentialGeometry.Topology.PiecewiseLinear

end ConvexStraightening

section DiskGluing

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_push_union_sdiff_diskInterior
    {C S₁ S₂ D : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : HasPushProperty C) (hCfront : frontier C = S₁) (hS₂ : IsPLSphere 2 S₂)
    {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hD : S₁ ∩ S₂ = D)
    (hout : S₂ \ D ⊆ Cᶜ) {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧
      h '' ((S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2)) = S₂ ∧ EqOn h id Wᶜ := by
  have hS₁ : IsPLSphere 2 S₁ := hCfront ▸ hC.1.isPLSphere_frontier
  have hD₁ : D ⊆ S₁ := hD ▸ inter_subset_left
  have hD₂ : D ⊆ S₂ := hD ▸ inter_subset_right
  let A₁ := closure (S₁ \ D)
  let A₂ := closure (S₂ \ D)
  have hA₁ : IsPLBall 2 A₁ := hS₁.isPLBall_closure_sdiff ⟨q, hq⟩ hD₁
  have hA₂ : IsPLBall 2 A₂ := hS₂.isPLBall_closure_sdiff ⟨q, hq⟩ hD₂
  have hA₁S : A₁ ⊆ S₁ := closure_minimal sdiff_subset hS₁.isPolyhedron.isClosed
  have hA₂S : A₂ ⊆ S₂ := closure_minimal sdiff_subset hS₂.isPolyhedron.isClosed
  obtain ⟨f, hf⟩ := hA₁
  have hJ₁ : f '' stdSimplexBoundary 2 = A₁ ∩ D :=
    hS₁.image_stdSimplexBoundary_complement ⟨q, hq⟩ hD₁ hf
  have hJ : D ∩ A₁ = D ∩ A₂ :=
    (hS₁.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hD₁).trans
      (hS₂.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hD₂).symm
  have hA₂out : A₂ ⊆ (interior C)ᶜ :=
    closure_minimal (hout.trans (compl_subset_compl.mpr interior_subset))
        isOpen_interior.isClosed_compl
  have hCA : C ∩ A₂ ⊆ f '' stdSimplexBoundary 2 := by
    rintro x ⟨hxC, hxA₂⟩
    have hxS₁ : x ∈ S₁ := hCfront ▸ (show x ∈ frontier C from ⟨subset_closure hxC, hA₂out hxA₂⟩)
    have hxD : x ∈ D := hD ▸ ⟨hxS₁, hA₂S hxA₂⟩
    rw [hJ₁]
    exact ⟨(hJ.symm ▸ (show x ∈ D ∩ A₂ from ⟨hxD, hxA₂⟩)).2, hxD⟩
  have hdense : A₂ ⊆ closure (A₂ \ C) := by
    apply closure_mono
    intro x hx
    exact ⟨subset_closure hx, hout hx⟩
  have hpush : HasPushPropertyAt C A₁ := hC.2 A₁ ⟨f, hf⟩ (hCfront.symm ▸ hA₁S)
  obtain ⟨h, hh, -, -, hfix, himage⟩ :=
    hpush.exists_homeomorph_fixed_on_of_inter_subset hf hA₂.isPolyhedron hCA hdense hW hCW
  have hsource : A₁ ∪ A₂ = (S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2) := by
    rw [show A₁ = S₁ \ (D \ q '' stdSimplexBoundary 2) from
      hS₁.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hq hD₁,
      show A₂ = S₂ \ (D \ q '' stdSimplexBoundary 2) from
      hS₂.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hq hD₂, union_sdiff_distrib]
  have htarget : D ∪ A₂ = S₂ := by
    apply Subset.antisymm (union_subset hD₂ hA₂S)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hx, hxD⟩)
  have hcomp : closure (frontier C \ A₁) = D := by
    rw [hCfront]
    exact hS₁.closure_sdiff_closure_sdiff_eq ⟨q, hq⟩ hD₁
  rw [hsource, hcomp, htarget] at himage
  exact ⟨h, hh, himage, hfix⟩

theorem exists_isPLHomeomorphOn_straighten_union_sdiff_diskInterior
    {S₁ S₂ D : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsSimplyEmbedded S₁) (hS₂ : IsSimplyEmbedded S₂)
    {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hD : S₁ ∩ S₂ = D)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : Convex ℝ W) (hWo : IsOpen W) (hSW : S₁ ∪ S₂ ⊆ W) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 3)))
      (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3)) ∧ T.card = 4 ∧
      IsPLHomeomorphOn h univ univ ∧
      h '' ((S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2)) =
        frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) ∧ EqOn h id Wᶜ := by
  classical
  obtain ⟨T₁, h₁, hT₁, hcard₁, hh₁, himage₁, -⟩ := hS₁.2 univ convex_univ isOpen_univ (subset_univ
      _)
  let C₁ := h₁.symm '' convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3)))
  have hC₁ : HasPushProperty C₁ := (hasPushProperty_convexHull_simplex T₁ hT₁ hcard₁).image
      hh₁.homeomorph_symm
  have hfront₁ : frontier C₁ = S₁ := by
    rw [show frontier C₁ = frontier (h₁.symm '' convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3))))
        from rfl,
      ← h₁.symm.image_frontier, ← himage₁, h₁.image_symm, h₁.injective.preimage_image]
  have hnorm : h₁ '' C₁ = convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
    change h₁ '' (h₁.symm '' _) = _
    rw [image_image]
    simp only [Homeomorph.apply_symm_apply, image_id']
  have hD₁ : D ⊆ S₁ := hD ▸ inter_subset_left
  have hD₂ : D ⊆ S₂ := hD ▸ inter_subset_right
  have hS₁W : S₁ ⊆ W := subset_union_left.trans hSW
  have hS₂W : S₂ ⊆ W := subset_union_right.trans hSW
  have hC₁W : C₁ ⊆ W :=
      DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
    hC₁.1.isPolyhedron.isCompact hW hWo (hfront₁.symm ▸ hS₁W)
  have hmove : ∃ S' : Set (EuclideanSpace ℝ (Fin 3)), IsSimplyEmbedded S' ∧ S' ⊆ W ∧
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), IsPLHomeomorphOn g univ univ ∧
        g '' ((S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2)) = S' ∧ EqOn g id Wᶜ := by
    by_cases hout : S₂ \ D ⊆ C₁ᶜ
    · exact ⟨S₂, hS₂, hS₂W,
        exists_isPLHomeomorphOn_push_union_sdiff_diskInterior hC₁ hfront₁ hS₂.1 hq hD hout hWo hC₁W⟩
    have hcover : S₂ \ D ⊆ interior C₁ ∪ C₁ᶜ := by
      rintro x ⟨hxS₂, hxD⟩
      by_cases hxC₁ : x ∈ C₁
      · left
        by_contra hxint
        have hxS₁ : x ∈ S₁ := hfront₁ ▸ (show x ∈ frontier C₁ from ⟨subset_closure hxC₁, hxint⟩)
        exact hxD (hD ▸ ⟨hxS₁, hxS₂⟩)
      · exact Or.inr hxC₁
    have hin : S₂ \ D ⊆ interior C₁ :=
      (IsPreconnected.subset_or_subset isOpen_interior hC₁.1.isPolyhedron.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) hcover
        (hS₂.1.isConnected_sdiff_of_isPLBall_two ⟨q, hq⟩ hD₂).isPreconnected).resolve_right hout
    have hS₂C₁ : S₂ ⊆ C₁ := by
      intro x hx
      by_cases hxD : x ∈ D
      · exact hC₁.1.isPolyhedron.isClosed.frontier_subset (hfront₁.symm ▸ hD₁ hxD)
      · exact interior_subset (hin ⟨hx, hxD⟩)
    obtain ⟨C₂, hball₂, hfront₂, -, hC₂⟩ := exists_hasPushProperty_of_isSimplyEmbedded hS₂
    have hC₂C₁ : C₂ ⊆ C₁ :=
        DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_of_convex_image
      hball₂.isPolyhedron.isCompact h₁ (hnorm.symm ▸ convex_convexHull ℝ _)
          hC₁.1.isPolyhedron.isClosed
      (hfront₂.symm ▸ hS₂C₁)
    have hout' : S₁ \ D ⊆ C₂ᶜ := by
      rintro x ⟨hxS₁, hxD⟩ hxC₂
      have hxint : x ∈ interior C₂ := by
        by_contra h
        have hxS₂ : x ∈ S₂ := hfront₂ ▸ (show x ∈ frontier C₂ from ⟨subset_closure hxC₂, h⟩)
        exact hxD (hD ▸ ⟨hxS₁, hxS₂⟩)
      have hxfront : x ∈ frontier C₁ := hfront₁.symm ▸ hxS₁
      exact hxfront.2 (interior_mono hC₂C₁ hxint)
    have hC₂W : C₂ ⊆ W := hC₂C₁.trans hC₁W
    obtain ⟨g, hg, hgs, hgfix⟩ := exists_isPLHomeomorphOn_push_union_sdiff_diskInterior
      hC₂ hfront₂ hS₁.1 hq ((inter_comm _ _).trans hD) hout' hWo hC₂W
    rw [union_comm S₂ S₁] at hgs
    exact ⟨S₁, hS₁, hS₁W, g, hg, hgs, hgfix⟩
  obtain ⟨S', hS', hS'W, g, hg, hgs, hgfix⟩ := hmove
  obtain ⟨T, H, hT, hcard, hH, hHS, hHfix⟩ := hS'.2 W hW hWo hS'W
  refine ⟨T, g.trans H, hT, hcard, hg.trans hH, ?_, ?_⟩
  · change (fun x => H (g x)) '' _ = _
    rw [← image_image H g, hgs]
    exact hHS
  · intro x hx
    change H (g x) = x
    rw [hgfix hx, id_eq]
    exact hHfix hx

end DifferentialGeometry.Topology.PiecewiseLinear

end DiskGluing

section AffineSubspaceTransport

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_affine_of_subset_affineSubspace
    {P : Set E} (hP : IsPolyhedron P) (s : AffineSubspace ℝ E) (hs : (s : Set E).Nonempty)
    (hdim : Module.finrank ℝ s.direction = Module.finrank ℝ F) (hPs : P ⊆ s) :
    ∃ (A : E →ᵃ[ℝ] F) (B : F →ᵃ[ℝ] E),
      IsPLHomeomorphOn A P (A '' P) ∧ EqOn (B ∘ A) id P := by
  classical
  obtain ⟨p, hp⟩ := hs
  let e : s.direction ≃ₗ[ℝ] F := LinearEquiv.ofFinrankEq _ _ hdim
  obtain ⟨r, hr⟩ := s.direction.subtype.exists_leftInverse_of_injective s.direction.ker_subtype
  let A : E →ᵃ[ℝ] F := (e.toLinearMap.comp r).toAffineMap.comp
    (AffineMap.id ℝ E - AffineMap.const ℝ E p)
  let B : F →ᵃ[ℝ] E := (s.direction.subtype.comp e.symm.toLinearMap).toAffineMap + AffineMap.const ℝ
      F p
  have hBA : EqOn (B ∘ A) id P := by
    intro x hx
    change (e.symm (e (r (x - p))) : E) + p = x
    rw [e.symm_apply_apply]
    have hxp : x - p ∈ s.direction := s.vsub_mem_direction (hPs hx) hp
    have hrxp : r (x - p) = ⟨x - p, hxp⟩ := LinearMap.congr_fun hr ⟨x - p, hxp⟩
    rw [hrxp]
    exact sub_add_cancel x p
  have hinj : InjOn A P := by
    intro x hx y hy hxy
    exact (hBA hx).symm.trans ((congrArg B hxy).trans (hBA hy))
  refine ⟨A, B, ?_, hBA⟩
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine A isOpen_univ).mono_of_isPolyhedron hP (subset_univ _))
    ⟨fun x hx => mem_image_of_mem A hx, hinj, fun _ hx => hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end AffineSubspaceTransport

section PlanarDiskContainment

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.subset_convex_of_boundary_subset_of_subset_affineSubspace
    {n : ℕ} {D W : Set E} {q : (Fin (n + 2) → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    (s : AffineSubspace ℝ E) (hs : Module.finrank ℝ s.direction = n + 1) (hDs : D ⊆ s)
    (hW : Convex ℝ W) (hWo : IsOpen W) (hJW : q '' stdSimplexBoundary (n + 1) ⊆ W) : D ⊆ W := by
  have hD : IsPLBall (n + 1) D := ⟨q, hq⟩
  obtain ⟨A, B, hA, hBA⟩ := exists_isPLHomeomorphOn_affine_of_subset_affineSubspace
    (F := EuclideanSpace ℝ (Fin (n + 1))) hD.isPolyhedron s (hD.nonempty.mono hDs)
    (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hs) hDs
  have hfront := (hq.trans hA).image_stdSimplexBoundary
  have htarget : frontier (A '' D) ⊆ B ⁻¹' W := by
    rw [← hfront]
    rintro y ⟨x, hx, rfl⟩
    change B (A (q x)) ∈ W
    rw [show B (A (q x)) = q x from hBA (hq.bijOn.mapsTo hx.1)]
    exact hJW (mem_image_of_mem q hx)
  have hsub : A '' D ⊆ B ⁻¹' W :=
    DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_open
      (hD.of_isPLHomeomorphOn hA).isPolyhedron.isCompact (hW.affine_preimage B)
      (hWo.preimage B.continuous_of_finiteDimensional) htarget
  intro x hx
  have h := hsub (mem_image_of_mem A hx)
  change B (A x) ∈ W at h
  rwa [show B (A x) = x from hBA hx] at h

end DifferentialGeometry.Topology.PiecewiseLinear

end PlanarDiskContainment

section PlanarDiskGluing

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_union_sdiff_diskInterior
    {S₁ S₂ D : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsSimplyEmbedded S₁) (hS₂ : IsSimplyEmbedded S₂)
    {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hD : S₁ ∩ S₂ = D)
    (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hs : Module.finrank ℝ s.direction = 2) (hDs : D ⊆ s) :
    IsSimplyEmbedded ((S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2)) := by
  have hsphere : IsPLSphere 2 ((S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2)) := by
    obtain ⟨T, h, hT, hcard, hh, himage, -⟩ :=
      exists_isPLHomeomorphOn_straighten_union_sdiff_diskInterior hS₁ hS₂ hq hD
        convex_univ isOpen_univ (subset_univ _)
    have hshape : IsPLSphere 2 (frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))))) :=
      (isPLBall_convexHull_of_affineIndependent T hT hcard).isPLSphere_frontier
    have hback := hshape.of_isPLHomeomorphOn (hh.homeomorph_symm.restrict hshape.isPolyhedron
        (subset_univ _))
    rw [← himage, h.image_symm, h.injective.preimage_image] at hback
    exact hback
  refine ⟨hsphere, fun W hW hWo hSW => ?_⟩
  have hD₁ : D ⊆ S₁ := hD ▸ inter_subset_left
  have hJW : q '' stdSimplexBoundary 2 ⊆ W := by
    intro x hx
    have hxD : x ∈ D := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact hq.bijOn.mapsTo hy.1
    exact hSW ⟨Or.inl (hD₁ hxD), fun h => h.2 hx⟩
  have hDW : D ⊆ W := hq.subset_convex_of_boundary_subset_of_subset_affineSubspace s hs hDs hW hWo
      hJW
  have hSW' : S₁ ∪ S₂ ⊆ W := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact hDW hxD
    · exact hSW ⟨hx, fun h => hxD h.1⟩
  exact exists_isPLHomeomorphOn_straighten_union_sdiff_diskInterior hS₁ hS₂ hq hD hW hWo hSW'

theorem isSimplyEmbedded_union_sdiff_diskInterior_of_subset_fiber
    {S₁ S₂ D : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁ : IsSimplyEmbedded S₁) (hS₂ : IsSimplyEmbedded S₂)
    {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hDr : D ⊆ {x | ℓ x = r}) (hD : S₁ ∩ S₂ = D) :
    IsSimplyEmbedded ((S₁ ∪ S₂) \ (D \ q '' stdSimplexBoundary 2)) := by
  have hball : IsPLBall 2 D := ⟨q, hq⟩
  obtain ⟨x, hx⟩ := hball.nonempty
  let s := AffineSubspace.mk' x (LinearMap.ker ℓ)
  have hdim : Module.finrank ℝ s.direction = 2 := by
    rw [AffineSubspace.direction_mk']
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hℓ
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    omega
  apply isSimplyEmbedded_union_sdiff_diskInterior hS₁ hS₂ hq hD s hdim
  intro y hy
  change y ∈ AffineSubspace.mk' x (LinearMap.ker ℓ)
  rw [AffineSubspace.mem_mk']
  change ℓ (y - x) = 0
  rw [map_sub, hDr hy, hDr hx, sub_self]

end DifferentialGeometry.Topology.PiecewiseLinear

end PlanarDiskGluing

section SchoenfliesFoundations

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem schoenflies_input : SchoenfliesInput where
  isSimplyEmbedded_frontier_of_convex _ hconv hball :=
    PiecewiseLinear.isSimplyEmbedded_frontier_of_convex hconv hball
  isSimplyEmbedded_frontier_coneComplex L _ hp hfinite hL := by
    let _ : Finite L.faces := hfinite.to_subtype
    exact PiecewiseLinear.isSimplyEmbedded_frontier_coneComplex L hp hL
  isSimplyEmbedded_union_sdiff_diskInterior _ _ _ _ ℓ _ hS₁ hS₂ hq hℓ hDr hD :=
    isSimplyEmbedded_union_sdiff_diskInterior_of_subset_fiber hS₁ hS₂ hq ℓ hℓ hDr hD
  exists_two_free_disk_cells _ _ h hmore := h.exists_two_free_disk_cells hmore

end DifferentialGeometry.Topology.PiecewiseLinear

end SchoenfliesFoundations

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.isSimplyEmbedded {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLSphere 2 S) : IsSimplyEmbedded S :=
  isSimplyEmbedded_of_isPLSphere_two schoenflies_input hS

theorem IsPLSphere.exists_isPLBall_frontier_eq {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPLSphere 2 S) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 B ∧ frontier B = S ∧ Bornology.IsBounded B :=
  exists_isPLBall_of_isPLSphere_two schoenflies_input hS

end DifferentialGeometry.Topology.PiecewiseLinear
