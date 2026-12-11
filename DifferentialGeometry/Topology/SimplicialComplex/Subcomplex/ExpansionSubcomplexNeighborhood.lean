module

public import DifferentialGeometry.Topology.SimplicialComplex.Refinement.RefinementRestriction
public import DifferentialGeometry.Topology.SimplicialComplex.Stellar.StellarCommonRefinement
public import DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.SubcomplexNeighborhood

public section

namespace DifferentialGeometry.Topology.SimplicialComplex.Subcomplex

open Set _root_.Geometry _root_.Topology

variable {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_subcomplex_neighborhood_preserving_expansions
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L.faces ⊆ K.faces)
    {A U : Set E} (hA : IsCompact A) (hAK : A ⊆ K.space)
    (hU : IsOpen U) (hAU : A ⊆ U) {d : ℕ}
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ P J D : SimplicialComplex ℝ E,
      P.faces.Finite ∧ P.space = K.space ∧ Barycentric.Subdivision.simplicialRefines P K ∧
      (∀ s ∈ P.faces, s.card ≤ d + 1) ∧
      J.faces.Finite ∧ J.faces ⊆ P.faces ∧ J.space = L.space ∧ Barycentric.Subdivision.simplicialRefines J L ∧
      D.faces.Finite ∧ D.faces ⊆ P.faces ∧ D.space ⊆ U ∧ A ⊆ D.space ∧
      (Subtype.val ⁻¹' A : Set P.space) ⊆ interior (Subtype.val ⁻¹' D.space) ∧
      ∀ S C, Expansion.FiniteSimplexExpansionIn K S C → Expansion.FiniteSimplexExpansionIn P S C := by
  obtain ⟨P₀, J₀, D₀, hP₀, hP₀space, hP₀K, hP₀dim,
    hJ₀, hJ₀P₀, hJ₀space, hJ₀L, hD₀, hD₀P₀, hD₀U, hAD₀, hAint₀⟩ :=
    exists_subcomplex_neighborhood_preserving K L hK hLK hA hAK hU hAU hd
  obtain ⟨P, hP, hPspace, hPK, hPP₀, hPdim, hexp⟩ :=
    Stellar.exists_common_refinement_preserving_expansions K P₀ hK hP₀
      hP₀space.symm.subset hd
  let J := Refinement.complexRestriction P J₀
  let D := Refinement.complexRestriction P D₀
  have hPP₀space : P.space = P₀.space := hPspace.trans hP₀space.symm
  have hJspace : J.space = L.space := by
    rw [Refinement.complexRestriction_space_of_refines P P₀ J₀ hPP₀ hPP₀space hJ₀P₀, hJ₀space]
  have hDspace : D.space = D₀.space :=
    Refinement.complexRestriction_space_of_refines P P₀ D₀ hPP₀ hPP₀space hD₀P₀
  refine ⟨P, J, D, hP, hPspace, hPK, hPdim,
    hP.subset (Refinement.complexRestriction_faces_subset P J₀),
    Refinement.complexRestriction_faces_subset P J₀, hJspace,
    (Refinement.complexRestriction_refines_right P J₀).trans hJ₀L,
    hP.subset (Refinement.complexRestriction_faces_subset P D₀),
    Refinement.complexRestriction_faces_subset P D₀, ?_, ?_, ?_, hexp⟩
  · rw [hDspace]
    exact hD₀U
  · rw [hDspace]
    exact hAD₀
  · rw [hDspace, hPspace, ← hP₀space]
    exact hAint₀

end DifferentialGeometry.Topology.SimplicialComplex.Subcomplex
