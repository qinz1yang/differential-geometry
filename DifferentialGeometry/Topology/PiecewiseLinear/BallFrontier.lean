/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
public import DifferentialGeometry.External.Schoenflies.BoundaryContinuity2
public import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.image_stdSimplexBoundary {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P) :
    f '' stdSimplexBoundary (n + 1) = frontier P := by
  classical
  have hP : IsPLBall (n + 1) P := ⟨f, hf⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hfK : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space := hKP.symm ▸ hf
  have hK : IsPLBall (n + 1) K.space := ⟨f, hfK⟩
  rw [← hKP, frontier_space_eq_boundaryComplex_space (n := n)
      hK.isCombinatorialManifoldWithBoundary]
  have hboundary := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hfK
  rw [simplexBoundary_stdVertices_space] at hboundary
  convert hboundary.symm using 1
  congr 2
  exact Subsingleton.elim _ _

theorem IsPLBall.isPLSphere_frontier {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPLBall (n + 1) P) :
    IsPLSphere n (frontier P) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 1))) := Classical.decEq _
  obtain ⟨K, hfin, rfl⟩ := hP.isPolyhedron.exists_simplicialComplex
  have := hfin.to_subtype
  rw [frontier_space_eq_boundaryComplex_space (n := n) (K := K)
    (IsPLBall.isCombinatorialManifoldWithBoundary (n := n) (K := K) hP)]
  exact isPLSphere_boundaryComplex_space_of_isPLBall (n := n) K hP

theorem IsPLBall.interior_nonempty {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPLBall (n + 1) P) :
    (interior P).Nonempty := by
  obtain ⟨f, hf⟩ := hP
  exact ⟨f (stdCenter n),
    mem_interior_image_of_isPLHomeomorphOn_stdSimplex hf (stdCenter_mem_openSimplex n)⟩

theorem IsPLBall.closure_interior {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPLBall (n + 1) P) :
    closure (interior P) = P := by
  obtain ⟨f, hf⟩ := hP
  have hclosed : IsClosed P := (IsPLBall.isPolyhedron ⟨f, hf⟩).isClosed
  have hdiff : P \ f '' stdSimplexBoundary (n + 1) = interior P := by
    rw [hf.image_stdSimplexBoundary, hclosed.frontier_eq,
      sdiff_sdiff_cancel_left interior_subset]
  rw [← hdiff]
  exact hf.closure_sdiff_image_stdSimplexBoundary

theorem IsPLBall.interior_eq_empty_of_lt_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {P : Set E} (hP : IsPLBall n P) (hn : n < Module.finrank ℝ E) : interior P = ∅ := by
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall n K.space := hKP.symm ▸ hP
  rw [← hKP, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨s, hs, hcard, -⟩ := exists_face_card_eq_finrank_succ_of_mem_closure K
    isOpen_interior interior_subset (subset_closure hx)
  have hle := card_le_of_isPLBall K hK hs
  omega

theorem IsPLBall.inter_subset_frontier_of_isPLBall {n m : ℕ}
    {P Q : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hQ : IsPLBall (n + 1) Q)
    (hI : IsPLBall m (P ∩ Q)) (hm : m < n + 1) : P ∩ Q ⊆ frontier P := by
  have hempty : interior (P ∩ Q) = ∅ :=
    hI.interior_eq_empty_of_lt_finrank (by simpa using hm)
  have hdis : interior P ∩ interior Q = ∅ := by rwa [interior_inter] at hempty
  intro x hx
  refine ⟨subset_closure hx.1, fun hxint => ?_⟩
  have hxcl : x ∈ closure (interior P ∩ interior Q) :=
    isOpen_interior.inter_closure ⟨hxint, hQ.closure_interior.symm ▸ hx.2⟩
  simp only [hdis, closure_empty, mem_empty_iff_false] at hxcl

theorem exists_isPLHomeomorphOn_of_frontier {n : ℕ}
    {P Q : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hP : IsPLBall (n + 1) P) (hQ : IsPLBall (n + 1) Q)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : IsPLHomeomorphOn g (frontier P) (frontier Q)) :
    ∃ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      IsPLHomeomorphOn G P Q ∧ EqOn G g (frontier P) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 1))) := Classical.decEq _
  obtain ⟨K, hfinK, rfl⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hfinL, rfl⟩ := hQ.isPolyhedron.exists_simplicialComplex
  have := hfinK.to_subtype
  have := hfinL.to_subtype
  rw [frontier_space_eq_boundaryComplex_space (n := n) (K := K)
    (IsPLBall.isCombinatorialManifoldWithBoundary (n := n) (K := K) hP),
    frontier_space_eq_boundaryComplex_space (n := n) (K := L)
      (IsPLBall.isCombinatorialManifoldWithBoundary (n := n) (K := L) hQ)] at hg
  rw [frontier_space_eq_boundaryComplex_space (n := n) (K := K)
    (IsPLBall.isCombinatorialManifoldWithBoundary (n := n) (K := K) hP)]
  exact exists_isPLHomeomorphOn_of_boundaryComplex (n := n) K L hP hQ hg

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_eqOn_crosscut
    {J P J' P' : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J) (hP : IsPLBall 1 P)
    {p q : EuclideanSpace ℝ (Fin 2)} (hcross : Schoenflies.IsCrosscut J P p q)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : IsPLHomeomorphOn f (J ∪ P) (J' ∪ P')) (hfJ : f '' J = J') (hfP : f '' P = P')
    (hcross' : Schoenflies.IsCrosscut J' P' (f p) (f q)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn G (closure (Schoenflies.inside J)) (closure (Schoenflies.inside J')) ∧
        EqOn G f (J ∪ P) := by
  have hfJ' : IsPLHomeomorphOn f J J' :=
    hfJ ▸ hf.restrict hJ.isPolyhedron subset_union_left
  have hfP' : IsPLHomeomorphOn f P P' :=
    hfP ▸ hf.restrict hP.isPolyhedron subset_union_right
  have hJ' := hJ.of_isPLHomeomorphOn hfJ'
  have hP' := hP.of_isPLHomeomorphOn hfP'
  have hpq : p ≠ q := by
    obtain ⟨γ, -, hi, -, hγ0, hγ1⟩ := hcross.arc
    intro hpq
    exact zero_ne_one (hi Schoenflies.zero_mem_I Schoenflies.one_mem_I
      (hγ0.trans (hpq.trans hγ1.symm)))
  obtain ⟨A, B, hcut, -, -⟩ := exists_isCutPair_isPLBall_of_isPLSphere_one hJ
    hcross.left_mem hcross.right_mem hpq
  have hcut' : Schoenflies.IsCutPair J' (f p) (f q) (f '' A) (f '' B) := by
    rw [← hfJ]
    exact hcut.image hfJ'.isPiecewiseAffineOn.continuousOn hfJ'.bijOn.injOn
  have hAP := isPLSphere_one_union_of_isCrosscut hJ hP hcross hcut
  have hBP := isPLSphere_one_union_of_isCrosscut hJ hP hcross hcut.symm
  have hAP' := isPLSphere_one_union_of_isCrosscut hJ' hP' hcross' hcut'
  have hBP' := isPLSphere_one_union_of_isCrosscut hJ' hP' hcross' hcut'.symm
  let D₁ := closure (Schoenflies.inside (A ∪ P))
  let D₂ := closure (Schoenflies.inside (B ∪ P))
  let D₁' := closure (Schoenflies.inside (f '' A ∪ P'))
  let D₂' := closure (Schoenflies.inside (f '' B ∪ P'))
  have hD₁ : IsPLBall 2 D₁ := isPLBall_closure_inside_of_isPLSphere_one hAP
  have hD₂ : IsPLBall 2 D₂ := isPLBall_closure_inside_of_isPLSphere_one hBP
  have hD₁' : IsPLBall 2 D₁' := isPLBall_closure_inside_of_isPLSphere_one hAP'
  have hD₂' : IsPLBall 2 D₂' := isPLBall_closure_inside_of_isPLSphere_one hBP'
  have hfr₁ : frontier D₁ = A ∪ P := frontier_closure_inside_of_isPLSphere_one hAP
  have hfr₂ : frontier D₂ = B ∪ P := frontier_closure_inside_of_isPLSphere_one hBP
  have hfr₁' : frontier D₁' = f '' A ∪ P' := frontier_closure_inside_of_isPLSphere_one hAP'
  have hfr₂' : frontier D₂' = f '' B ∪ P' := frontier_closure_inside_of_isPLSphere_one hBP'
  have hf₁ : IsPLHomeomorphOn f (frontier D₁) (frontier D₁') := by
    rw [hfr₁, hfr₁']
    have h := hf.restrict hAP.isPolyhedron (union_subset_union_left P hcut.fst_subset)
    rwa [image_union, hfP] at h
  have hf₂ : IsPLHomeomorphOn f (frontier D₂) (frontier D₂') := by
    rw [hfr₂, hfr₂']
    have h := hf.restrict hBP.isPolyhedron (union_subset_union_left P hcut.snd_subset)
    rwa [image_union, hfP] at h
  obtain ⟨G₁, hG₁, heq₁⟩ := exists_isPLHomeomorphOn_of_frontier hD₁ hD₁' hf₁
  obtain ⟨G₂, hG₂, heq₂⟩ := exists_isPLHomeomorphOn_of_frontier hD₂ hD₂' hf₂
  rw [hfr₁] at heq₁
  rw [hfr₂] at heq₂
  have hinter : D₁ ∩ D₂ = P := PlanarJordan.closure_inside_inter_of_isCrosscut hcross hcut
  have hinter' : D₁' ∩ D₂' = P' := PlanarJordan.closure_inside_inter_of_isCrosscut hcross' hcut'
  have hagree : EqOn G₁ G₂ (D₁ ∩ D₂) := by
    rw [hinter]
    exact fun x hx => (heq₁ (Or.inr hx)).trans (heq₂ (Or.inr hx)).symm
  have hsurj : SurjOn G₁ (D₁ ∩ D₂) (D₁' ∩ D₂') := by
    rw [hinter, hinter']
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hfP'.bijOn.surjOn hy
    exact ⟨x, hx, (heq₁ (Or.inr hx)).trans hxy⟩
  obtain ⟨G, hG, hGleft, hGright⟩ := exists_isPLHomeomorphOn_union
    hD₁.isPolyhedron hD₂.isPolyhedron hG₁ hG₂ hagree hsurj
  have hsub₁ : A ∪ P ⊆ D₁ := hfr₁.symm.subset.trans
    (frontier_subset_closure.trans hD₁.isPolyhedron.isClosed.closure_eq.subset)
  have hsub₂ : B ∪ P ⊆ D₂ := hfr₂.symm.subset.trans
    (frontier_subset_closure.trans hD₂.isPolyhedron.isClosed.closure_eq.subset)
  have hleft : EqOn G f (A ∪ P) :=
    fun x hx => (hGleft (hsub₁ hx)).trans (heq₁ hx)
  have hright : EqOn G f (B ∪ P) :=
    fun x hx => (hGright (hsub₂ hx)).trans (heq₂ hx)
  refine ⟨G, ?_, ?_⟩
  · have hun : D₁ ∪ D₂ = closure (Schoenflies.inside J) :=
      PlanarJordan.closure_inside_union_of_isCrosscut hcross hcut
    have hun' : D₁' ∪ D₂' = closure (Schoenflies.inside J') :=
      PlanarJordan.closure_inside_union_of_isCrosscut hcross' hcut'
    rwa [hun, hun'] at hG
  · rintro x (hx | hx)
    · rw [← hcut.union_eq] at hx
      exact hx.elim (fun h => hleft (Or.inl h)) (fun h => hright (Or.inl h))
    · exact hleft (Or.inr hx)

theorem exists_isPLHomeomorphOn_eqOn_curve_and_crosscut
    {J P J' P' : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J) (hP : IsPLBall 1 P)
    {p q : EuclideanSpace ℝ (Fin 2)} (hcross : Schoenflies.IsCrosscut J P p q)
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : IsPLHomeomorphOn f J J') (hg : IsPLHomeomorphOn g P P')
    (hgp : g p = f p) (hgq : g q = f q)
    (hcross' : Schoenflies.IsCrosscut J' P' (f p) (f q)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn G (closure (Schoenflies.inside J)) (closure (Schoenflies.inside J')) ∧
        EqOn G f J ∧ EqOn G g P := by
  have hinter : J ∩ P = {p, q} := by rw [inter_comm, hcross.inter_eq]
  have hinter' : J' ∩ P' = {f p, f q} := by rw [inter_comm, hcross'.inter_eq]
  have heq : EqOn f g (J ∩ P) := by
    rw [hinter]
    rintro x (rfl | rfl)
    · exact hgp.symm
    · exact hgq.symm
  have hsurj : SurjOn f (J ∩ P) (J' ∩ P') := by
    rw [hinter, hinter']
    rintro y (rfl | rfl)
    · exact ⟨p, by simp, rfl⟩
    · exact ⟨q, by simp, rfl⟩
  obtain ⟨h, hh, hhf, hhg⟩ := exists_isPLHomeomorphOn_union
    hJ.isPolyhedron hP.isPolyhedron hf hg heq hsurj
  have hp : h p = f p := hhf hcross.left_mem
  have hq : h q = f q := hhf hcross.right_mem
  obtain ⟨G, hG, hGh⟩ := exists_isPLHomeomorphOn_eqOn_crosscut hJ hP hcross hh
    (hhf.image_eq.trans hf.image_eq) (hhg.image_eq.trans hg.image_eq) (by rwa [hp, hq])
  exact ⟨G, hG, fun x hx => (hGh (Or.inl hx)).trans (hhf hx),
    fun x hx => (hGh (Or.inr hx)).trans (hhg hx)⟩

theorem exists_isPLHomeomorphOn_map_crosscut_eqOn_curve
    {J P J' P' : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    (hP : IsPLBall 1 P) (hP' : IsPLBall 1 P')
    {p q : EuclideanSpace ℝ (Fin 2)} (hcross : Schoenflies.IsCrosscut J P p q)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : IsPLHomeomorphOn f J J')
    (hcross' : Schoenflies.IsCrosscut J' P' (f p) (f q)) :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn G (closure (Schoenflies.inside J)) (closure (Schoenflies.inside J')) ∧
        EqOn G f J ∧ G '' P = P' := by
  obtain ⟨g, hg, hgp, hgq⟩ := exists_isPLHomeomorphOn_of_isArcBetween hP hP' hcross.arc hcross'.arc
  obtain ⟨G, hG, hGf, hGg⟩ := exists_isPLHomeomorphOn_eqOn_curve_and_crosscut
    hJ hP hcross hf hg hgp hgq hcross'
  exact ⟨G, hG, hGf, hGg.image_eq.trans hg.image_eq⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end
