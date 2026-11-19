/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CommonCircleDerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.CommonCircleNeighborhood.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleNeighborhood

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
def IsCommonAnnularDerivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) (N J S₀ S₁ : Set E) : Prop :=
  ∃ R L P₀ P₁ : Geometry.SimplicialComplex ℝ E,
    R.faces.Finite ∧ L.faces.Finite ∧ P₀.faces.Finite ∧ P₁.faces.Finite ∧
    IsSubdivision R K ∧ L.space = J ∧ P₀.space = S₀ ∧ P₁.space = S₁ ∧
    P₀.faces ⊆ R.faces ∧ P₁.faces ⊆ R.faces ∧
    L.faces ⊆ P₀.faces ∧ L.faces ⊆ P₁.faces ∧
    (derivedNeighborhood R L).space = N ∧ N ∈ nhdsSetWithin J K.space ∧
    N ∩ S₀ = (derivedNeighborhood P₀ L).space ∧
    N ∩ S₁ = (derivedNeighborhood P₁ L).space ∧
    (∃ H : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) (N ∩ S₀)) ∧
    ∃ H : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) (N ∩ S₁)

omit [FiniteDimensional ℝ E] in
theorem CommonAnnularDerivedNeighborhoodData.toIsCommonAnnularDerivedNeighborhood
    (d : CommonAnnularDerivedNeighborhoodData E)
    (hsubdivisionFinite : d.subdivisionFinite) (hcircleFinite : d.circleFinite)
    (hsurfaceFinite₀ : d.surfaceFinite₀) (hsurfaceFinite₁ : d.surfaceFinite₁)
    (hisSubdivision : d.isSubdivision) (hcircleSpaceEq : d.circleSpaceEq)
    (hsurfaceSpaceEq₀ : d.surfaceSpaceEq₀) (hsurfaceSpaceEq₁ : d.surfaceSpaceEq₁)
    (hsurfaceSubcomplex₀ : d.surfaceSubcomplex₀) (hsurfaceSubcomplex₁ : d.surfaceSubcomplex₁)
    (hcircleSubcomplex₀ : d.circleSubcomplex₀) (hcircleSubcomplex₁ : d.circleSubcomplex₁)
    (hderivedNeighborhoodEq : d.derivedNeighborhoodEq) (hisNeighborhood : d.isNeighborhood)
    (hsurfaceTraceEq₀ : d.surfaceTraceEq₀) (hsurfaceTraceEq₁ : d.surfaceTraceEq₁)
    (hannularTrace₀ : d.annularTrace₀) (hannularTrace₁ : d.annularTrace₁) :
    IsCommonAnnularDerivedNeighborhood d.K d.N d.J d.S₀ d.S₁ :=
  ⟨d.R, d.L, d.P₀, d.P₁, hsubdivisionFinite, hcircleFinite, hsurfaceFinite₀, hsurfaceFinite₁,
    hisSubdivision, hcircleSpaceEq, hsurfaceSpaceEq₀, hsurfaceSpaceEq₁, hsurfaceSubcomplex₀,
    hsurfaceSubcomplex₁, hcircleSubcomplex₀, hcircleSubcomplex₁, hderivedNeighborhoodEq,
    hisNeighborhood, hsurfaceTraceEq₀, hsurfaceTraceEq₁, hannularTrace₀, hannularTrace₁⟩

open Classical in
theorem CommonAnnularDerivedNeighborhoodData.isPolyhedron
    (d : CommonAnnularDerivedNeighborhoodData E) (hsubdivisionFinite : d.subdivisionFinite)
    (hderivedNeighborhoodEq : d.derivedNeighborhoodEq) : IsPolyhedron d.N := by
  let _ : Finite d.R.faces := hsubdivisionFinite.to_subtype
  let _ : Finite (derivedNeighborhood d.R d.L).faces :=
    (derivedNeighborhood_faces_finite d.R d.L).to_subtype
  rw [← hderivedNeighborhoodEq]
  exact isPolyhedron_space (derivedNeighborhood d.R d.L)

omit [FiniteDimensional ℝ E] in
open Classical in
theorem CommonAnnularDerivedNeighborhoodData.subset_ambient
    (d : CommonAnnularDerivedNeighborhoodData E) (hisSubdivision : d.isSubdivision)
    (hderivedNeighborhoodEq : d.derivedNeighborhoodEq) : d.N ⊆ d.K.space := by
  rw [← hderivedNeighborhoodEq]
  exact (derivedNeighborhood_space_subset d.R d.L).trans hisSubdivision.space_eq.subset

theorem IsCommonAnnularDerivedNeighborhood.isPolyhedron
    {K : Geometry.SimplicialComplex ℝ E} {N J S₀ S₁ : Set E}
    (h : IsCommonAnnularDerivedNeighborhood K N J S₀ S₁) : IsPolyhedron N := by
  obtain ⟨R, L, P₀, P₁, hRfin, -, -, -, -, -, -, -, -, -, -, -, hN, -⟩ := h
  exact CommonAnnularDerivedNeighborhoodData.isPolyhedron ⟨K, N, J, S₀, S₁, R, L, P₀, P₁⟩
    hRfin hN

omit [FiniteDimensional ℝ E] in
theorem IsCommonAnnularDerivedNeighborhood.subset_ambient
    {K : Geometry.SimplicialComplex ℝ E} {N J S₀ S₁ : Set E}
    (h : IsCommonAnnularDerivedNeighborhood K N J S₀ S₁) : N ⊆ K.space := by
  obtain ⟨R, L, P₀, P₁, -, -, -, -, hRK, -, -, -, -, -, -, -, hN, -⟩ := h
  exact CommonAnnularDerivedNeighborhoodData.subset_ambient ⟨K, N, J, S₀, S₁, R, L, P₀, P₁⟩
    hRK hN

omit [FiniteDimensional ℝ E] in
open Classical in
protected theorem IsCommonAnnularDerivedNeighborhood.mem_nhdsSetWithin
    {K : Geometry.SimplicialComplex ℝ E} {N J S₀ S₁ : Set E}
    (h : IsCommonAnnularDerivedNeighborhood K N J S₀ S₁) :
    N ∈ nhdsSetWithin J K.space := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hN, -⟩ := h
  exact hN

def IsNestedCommonAnnularDerivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) (A B J S₀ S₁ : Set E) : Prop :=
  IsCommonAnnularDerivedNeighborhood K A J S₀ S₁ ∧
  IsCommonAnnularDerivedNeighborhood K B J S₀ S₁ ∧
  ∃ O : Set E, IsOpen O ∧ J ⊆ O ∧ B ⊆ O ∩ K.space ∧ O ∩ K.space ⊆ A

omit [FiniteDimensional ℝ E] in
theorem IsNestedCommonAnnularDerivedNeighborhood.inner_subset_outer
    {K : Geometry.SimplicialComplex ℝ E} {A B J S₀ S₁ : Set E}
    (h : IsNestedCommonAnnularDerivedNeighborhood K A B J S₀ S₁) : B ⊆ A := by
  obtain ⟨-, -, O, -, -, hBO, hOA⟩ := h
  exact hBO.trans hOA

open Classical in
theorem exists_common_annular_derivedNeighborhood_of_isOrientable
    (K S₀ S₁ : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite S₀.faces] [Finite S₁.faces]
    (hS₀ : IsCombinatorialManifoldWithBoundary 2 S₀)
    (hS₁ : IsCombinatorialManifoldWithBoundary 2 S₁)
    (hor₀ : IsOrientable 2 S₀) (hor₁ : IsOrientable 2 S₁)
    {J U : Set E} (hJ : IsPLSphere 1 J)
    (hJK : J ⊆ K.space) (hS₀K : S₀.space ⊆ K.space) (hS₁K : S₁.space ⊆ K.space)
    (hJS₀ : J ⊆ S₀.space) (hJS₁ : J ⊆ S₁.space) (hU : IsOpen U) (hJU : J ⊆ U) :
    ∃ N : Set E,
      IsCommonAnnularDerivedNeighborhood K N J S₀.space S₁.space ∧ N ⊆ U := by
  obtain ⟨R, L, P₀, P₁, hRfin, hLfin, hP₀fin, hP₁fin, hRK, hLspace,
    hP₀space, hP₁space, hP₀R, hP₁R, hLP₀, hLP₁, hNsubU, hNnhds, htrace₀,
    htrace₁⟩ :=
    exists_common_derivedNeighborhood_with_surface_traces K hJ.isPolyhedron
      (isPolyhedron_space S₀) (isPolyhedron_space S₁) hJK hS₀K hS₁K hJS₀ hJS₁ hU hJU
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let _ : Finite P₀.faces := hP₀fin.to_subtype
  let _ : Finite P₁.faces := hP₁fin.to_subtype
  have hL' : IsPLSphere 1 L.space := hLspace.symm ▸ hJ
  have hi₀ : IsPLHomeomorphOn id S₀.space P₀.space := by
    rw [hP₀space]
    exact (isPolyhedron_space S₀).isPLHomeomorphOn_id
  have hi₁ : IsPLHomeomorphOn id S₁.space P₁.space := by
    rw [hP₁space]
    exact (isPolyhedron_space S₁).isPLHomeomorphOn_id
  obtain ⟨H₀, hH₀⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle P₀ L
    (hS₀.of_isPLHomeomorphOn hi₀) hLP₀ hL'.isCombinatorialManifold hL'.isConnected
    ((isOrientable_iff_of_isPLHomeomorphOn hS₀ hi₀).mp hor₀)
  obtain ⟨H₁, hH₁⟩ := exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle P₁ L
    (hS₁.of_isPLHomeomorphOn hi₁) hLP₁ hL'.isCombinatorialManifold hL'.isConnected
    ((isOrientable_iff_of_isPLHomeomorphOn hS₁ hi₁).mp hor₁)
  exact ⟨(derivedNeighborhood R L).space,
    ⟨R, L, P₀, P₁, hRfin, hLfin, hP₀fin, hP₁fin, hRK, hLspace, hP₀space,
      hP₁space, hP₀R, hP₁R, hLP₀, hLP₁, rfl, hNnhds, htrace₀, htrace₁,
      ⟨H₀, htrace₀ ▸ hH₀⟩, H₁, htrace₁ ▸ hH₁⟩,
    hNsubU⟩

open Classical in
theorem exists_common_annular_derivedNeighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J S₀ S₁ U : Set E}
    (hJ : IsPLSphere 1 J) (hS₀ : IsPLSphere 2 S₀) (hS₁ : IsPLSphere 2 S₁)
    (hJK : J ⊆ K.space) (hS₀K : S₀ ⊆ K.space) (hS₁K : S₁ ⊆ K.space)
    (hJS₀ : J ⊆ S₀) (hJS₁ : J ⊆ S₁) (hU : IsOpen U) (hJU : J ⊆ U) :
    ∃ N : Set E, IsCommonAnnularDerivedNeighborhood K N J S₀ S₁ ∧ N ⊆ U := by
  obtain ⟨P₀, hP₀fin, hP₀space⟩ := hS₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨P₁, hP₁fin, hP₁space⟩ := hS₁.isPolyhedron.exists_simplicialComplex
  let _ : Finite P₀.faces := hP₀fin.to_subtype
  let _ : Finite P₁.faces := hP₁fin.to_subtype
  have hP₀ : IsPLSphere 2 P₀.space := hP₀space.symm ▸ hS₀
  have hP₁ : IsPLSphere 2 P₁.space := hP₁space.symm ▸ hS₁
  rw [← hP₀space, ← hP₁space]
  exact exists_common_annular_derivedNeighborhood_of_isOrientable K P₀ P₁
    hP₀.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
    hP₁.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
    (isOrientable_of_isPLSphere hP₀) (isOrientable_of_isPLSphere hP₁) hJ hJK
    (hP₀space.subset.trans hS₀K) (hP₁space.subset.trans hS₁K)
    (hJS₀.trans hP₀space.symm.subset) (hJS₁.trans hP₁space.symm.subset) hU hJU

open Classical in
theorem exists_nested_common_annular_derivedNeighborhoods_of_isOrientable
    (K S₀ S₁ : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite S₀.faces] [Finite S₁.faces]
    (hS₀ : IsCombinatorialManifoldWithBoundary 2 S₀)
    (hS₁ : IsCombinatorialManifoldWithBoundary 2 S₁)
    (hor₀ : IsOrientable 2 S₀) (hor₁ : IsOrientable 2 S₁)
    {J U : Set E} (hJ : IsPLSphere 1 J)
    (hJK : J ⊆ K.space) (hS₀K : S₀.space ⊆ K.space) (hS₁K : S₁.space ⊆ K.space)
    (hJS₀ : J ⊆ S₀.space) (hJS₁ : J ⊆ S₁.space) (hU : IsOpen U) (hJU : J ⊆ U) :
    ∃ A B : Set E, A ⊆ U ∧
      IsNestedCommonAnnularDerivedNeighborhood K A B J S₀.space S₁.space := by
  obtain ⟨A, hA, hAU⟩ := exists_common_annular_derivedNeighborhood_of_isOrientable
    K S₀ S₁ hS₀ hS₁ hor₀ hor₁ hJ hJK hS₀K hS₁K hJS₀ hJS₁ hU hJU
  obtain ⟨O, hOopen, hJO, hOKA⟩ := mem_nhdsSetWithin.mp hA.mem_nhdsSetWithin
  obtain ⟨B, hB, hBO⟩ := exists_common_annular_derivedNeighborhood_of_isOrientable
    K S₀ S₁ hS₀ hS₁ hor₀ hor₁ hJ hJK hS₀K hS₁K hJS₀ hJS₁ hOopen hJO
  exact ⟨A, B, hAU, hA, hB, O, hOopen, hJO,
    fun x hx => ⟨hBO hx, hB.subset_ambient hx⟩, hOKA⟩

open Classical in
theorem exists_nested_common_annular_derivedNeighborhoods
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J S₀ S₁ U : Set E}
    (hJ : IsPLSphere 1 J) (hS₀ : IsPLSphere 2 S₀) (hS₁ : IsPLSphere 2 S₁)
    (hJK : J ⊆ K.space) (hS₀K : S₀ ⊆ K.space) (hS₁K : S₁ ⊆ K.space)
    (hJS₀ : J ⊆ S₀) (hJS₁ : J ⊆ S₁) (hU : IsOpen U) (hJU : J ⊆ U) :
    ∃ A B : Set E,
      A ⊆ U ∧ IsNestedCommonAnnularDerivedNeighborhood K A B J S₀ S₁ := by
  obtain ⟨A, hA, hAU⟩ := exists_common_annular_derivedNeighborhood K hJ hS₀ hS₁
    hJK hS₀K hS₁K hJS₀ hJS₁ hU hJU
  obtain ⟨O, hOopen, hJO, hOKA⟩ := mem_nhdsSetWithin.mp hA.mem_nhdsSetWithin
  obtain ⟨B, hB, hBO⟩ := exists_common_annular_derivedNeighborhood K hJ hS₀ hS₁
    hJK hS₀K hS₁K hJS₀ hJS₁ hOopen hJO
  exact ⟨A, B, hAU, hA, hB, O, hOopen, hJO,
    fun x hx => ⟨hBO hx, hB.subset_ambient hx⟩, hOKA⟩

end DifferentialGeometry.Topology.PiecewiseLinear
