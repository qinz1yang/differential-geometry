/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BridgeArcShrinking

@[expose] public section

section BridgeDiskBoundaryArc

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isBridgeDisk_closure_boundary_sdiff_of_boundary_arc
    {C D β : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDC : D ⊆ C)
    {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) β)
    (hβ : β ⊆ r '' stdSimplexBoundary 2) (htrace : D ∩ frontier C = β) :
    IsBridgeDisk C (closure ((r '' stdSimplexBoundary 2) \ β)) D (γ 0) (γ 1) := by
  obtain ⟨U, η, hη, hη0, hη1, hcover, hmeet⟩ :=
    exists_complementary_arc_of_isPLSphere_one hr.isPLSphere_image_stdSimplexBoundary hγ hβ
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKD⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hbd : r '' stdSimplexBoundary 2 = (boundaryComplex 2 K).space :=
    hr.image_stdSimplexBoundary_eq_boundaryComplex K hKD
  have hUK : U ⊆ (boundaryComplex 2 K).space :=
    subset_union_right.trans (hcover.trans hbd).subset
  have hUD : U ⊆ D :=
    hUK.trans ((boundaryComplex_space_subset 2 K).trans hKD.subset)
  have hUfront : U ∩ frontier C = {η 0, η 1} := by
    rw [hη0, hη1, ← hmeet, inter_comm β U]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, htrace.subset ⟨hUD hx.1, hx.2⟩⟩
    · exact fun hx => ⟨hx.1, (htrace.symm.subset hx.2).2⟩
  have hbridge : IsBridgeDisk C U D (γ 0) (γ 1) := by
    rw [← hKD, ← hη0, ← hη1]
    apply exists_isBridgeDisk_of_boundary_cover K (hKD.symm ▸ hD)
      (hKD.subset.trans hDC) hη hUK
    · rw [hKD, htrace]
      exact hβ.trans hbd.subset
    · rw [← hbd, ← hcover]
      rintro x (hxβ | hxU)
      · exact Or.inr (htrace.symm.subset hxβ).2
      · exact Or.inl hxU
    · exact hUfront
  have heq := hbridge.closure_boundary_sdiff_inter_frontier K hKD
  rw [← hbd, htrace] at heq
  exact heq.symm ▸ hbridge

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeDiskBoundaryArc

section BridgeDiskTriangulation

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem singleton_mem_faces_of_restrict_space_singleton
    (K : Geometry.SimplicialComplex ℝ E) {x : E}
    (hx : (restrict K {x}).space = {x}) : {x} ∈ K.faces := by
  obtain ⟨s, hs, _⟩ := (restrict K {x}).mem_space_iff.mp (hx.symm ▸ mem_singleton x)
  obtain ⟨v, hv⟩ := (restrict K {x}).nonempty_of_mem_faces hs
  have hvx : v = x := hs.2 (subset_convexHull ℝ (s : Set E) hv)
  subst v
  exact K.down_closed hs.1 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty x)

open Classical in
theorem IsBridgeDisk.exists_compatible_triangulation
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hC : IsPolyhedron C) (hx : x ∈ B ∩ frontier C) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ C ⊆ interior T.space ∧
      (restrict T C).space = C ∧ (restrict T B).space = B ∧
      (restrict T A).space = A ∧ (restrict T (B ∩ frontier C)).space = B ∩ frontier C ∧
      {a} ∈ T.faces ∧ {b} ∈ T.faces ∧ {x} ∈ T.faces := by
  have hcopy := h
  obtain ⟨q, hq, hBC, hbase, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨γ, hγ, _, _⟩ := h.exists_parametrization
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  have hAB : A ⊆ B := by
    rw [← hbase]
    exact (image_mono (fun _ hz => hz.1)).trans hq.image_eq.subset
  have ha : a ∈ C := h.subset (h.inter_frontier.symm.subset (Or.inl rfl)).1
  have hb : b ∈ C := h.subset (h.inter_frontier.symm.subset (Or.inr rfl)).1
  obtain ⟨N, hN, hCN, _⟩ := exists_isPolyhedron_neighborhood hC.isCompact isOpen_univ
    (subset_univ C)
  obtain ⟨K, hKfin, hKN⟩ := hN.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let Q : Fin 7 → Set E := ![C, B, A, B ∩ frontier C, {a}, {b}, {x}]
  have hQ : ∀ i, IsPolyhedron (Q i) := by
    intro i
    fin_cases i <;> dsimp [Q]
    · exact hC
    · exact hB.isPolyhedron
    · exact hA.isPolyhedron
    · exact h.isPLBall_inter_frontier.isPolyhedron
    · exact (isPLBall_zero_iff.mpr ⟨a, rfl⟩).isPolyhedron
    · exact (isPLBall_zero_iff.mpr ⟨b, rfl⟩).isPolyhedron
    · exact (isPLBall_zero_iff.mpr ⟨x, rfl⟩).isPolyhedron
  have hQC : ∀ i, Q i ⊆ C := by
    intro i
    fin_cases i <;> dsimp [Q]
    · exact Subset.rfl
    · exact hBC
    · exact hAB.trans hBC
    · exact inter_subset_left.trans hBC
    · exact singleton_subset_iff.mpr ha
    · exact singleton_subset_iff.mpr hb
    · exact singleton_subset_iff.mpr (hBC hx.1)
  obtain ⟨T, hTK, hTfin, hQT⟩ := exists_isSubdivision_subcomplexes K Q hQ
    (fun i => (hQC i).trans (hCN.trans (interior_subset.trans hKN.symm.subset)))
  have hres : ∀ i, (restrict T (Q i)).space = Q i :=
    fun i => restrict_space_of_eq_biUnion T (Q i) (hQT i)
  refine ⟨T, hTfin, ?_, hres 0, hres 1, hres 2, hres 3,
    singleton_mem_faces_of_restrict_space_singleton T (hres 4),
    singleton_mem_faces_of_restrict_space_singleton T (hres 5),
    singleton_mem_faces_of_restrict_space_singleton T (hres 6)⟩
  rw [hTK.space_eq, hKN]
  exact hCN

end DifferentialGeometry.Topology.PiecewiseLinear

end BridgeDiskTriangulation

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_isBridgeDisk_of_collar_arc
    {C β R : Set E} {γ : ℝ → E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) β)
    {c : E × ℝ → E} (hc : IsPLHomeomorphOn c (β ×ˢ Icc (0 : ℝ) 1) R)
    (hRC : R ⊆ C) (hc0 : ∀ x ∈ β, c (x, 0) = x) (htrace : R ∩ frontier C = β) :
    ∃ U : Set E, IsBridgeDisk C U R (γ 0) (γ 1) := by
  have hI : IsPLBall 1 (Icc (0 : ℝ) 1) := isPLBall_Icc zero_lt_one
  have hQ : IsPLBall 2 (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isPLBall_two_prod hI hI
  obtain ⟨p, hp⟩ := hQ
  let f : ℝ × ℝ → E := c ∘ Prod.map γ id
  have hf : IsPLHomeomorphOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R :=
    (hγ.prodMap hI.isPolyhedron.isPLHomeomorphOn_id).trans hc
  have hpbd : p '' stdSimplexBoundary 2 =
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    classical
    have hQ : IsPLBall 2 (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := ⟨p, hp⟩
    obtain ⟨K, hKfin, hKQ⟩ := hQ.isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hKfin.to_subtype
    have hK : IsPLBall 2 K.space := hKQ.symm ▸ hQ
    rw [hp.image_stdSimplexBoundary_eq_boundaryComplex K hKQ,
      ← frontier_space_eq_boundaryComplex_space_of_finrank
        (by simp [Module.finrank_prod]) K hK.isCombinatorialManifoldWithBoundary, hKQ]
  have hside : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
    exact fun z hz => Or.inl ⟨hz.1, Or.inl hz.2⟩
  have hβbd : β ⊆ (f ∘ p) '' stdSimplexBoundary 2 := by
    rw [image_comp, hpbd]
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hx
    exact ⟨(t, 0), hside ⟨ht, rfl⟩, hc0 (γ t) (hγ.bijOn.mapsTo ht)⟩
  exact ⟨_, isBridgeDisk_closure_boundary_sdiff_of_boundary_arc
    (hp.trans hf) hRC hγ hβbd htrace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
