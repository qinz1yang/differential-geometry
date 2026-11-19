/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CommonCircleSolidTorus
public import DifferentialGeometry.Topology.PiecewiseLinear.CommonCircleSolidTorusTransport.Defs

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsParametrizedSolidTorusTransport (g : E → F) (N : Set E) : Prop :=
  ∃ (P : Geometry.SimplicialComplex ℝ E) (P' : Geometry.SimplicialComplex ℝ F)
      (f : (Fin 3 → ℝ) × ℝ → E) (f' : (Fin 3 → ℝ) × ℝ → F),
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).facesFinite ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).imageFacesFinite ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).isCombinatorialManifoldWithBoundary ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).imageIsCombinatorialManifoldWithBoundary ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).spaceEq ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).imageSpaceEq ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).spaceIsTopologicalSolidTorus ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).imageIsTopologicalSolidTorus ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).isCylindricalDiagram ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).imageIsCylindricalDiagram ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).parametrizationEqEnds ∧
    (⟨g, N, P, P', f, f'⟩ : ParametrizedSolidTorusTransportData E F).imageParametrizationEqEnds

namespace ParametrizedSolidTorusTransportData

theorem to_isParametrizedSolidTorusTransport (d : ParametrizedSolidTorusTransportData E F)
    (hfacesFinite : d.facesFinite) (himageFacesFinite : d.imageFacesFinite)
    (hcombinatorialManifold : d.isCombinatorialManifoldWithBoundary)
    (himageCombinatorialManifold : d.imageIsCombinatorialManifoldWithBoundary)
    (hspaceEq : d.spaceEq) (himageSpaceEq : d.imageSpaceEq)
    (hsolid : d.spaceIsTopologicalSolidTorus) (himageSolid : d.imageIsTopologicalSolidTorus)
    (hdiagram : d.isCylindricalDiagram) (himageDiagram : d.imageIsCylindricalDiagram)
    (hends : d.parametrizationEqEnds) (himageEnds : d.imageParametrizationEqEnds) :
    IsParametrizedSolidTorusTransport d.g d.N :=
  ⟨d.P, d.P', d.f, d.f', hfacesFinite, himageFacesFinite, hcombinatorialManifold,
    himageCombinatorialManifold, hspaceEq, himageSpaceEq, hsolid, himageSolid,
    hdiagram, himageDiagram, hends, himageEnds⟩

end ParametrizedSolidTorusTransportData

theorem isParametrizedSolidTorusTransport_iff_exists_data {g : E → F} {N : Set E} :
    IsParametrizedSolidTorusTransport g N ↔
      ∃ d : ParametrizedSolidTorusTransportData E F,
        d.g = g ∧ d.N = N ∧
        d.facesFinite ∧ d.imageFacesFinite ∧
        d.isCombinatorialManifoldWithBoundary ∧
        d.imageIsCombinatorialManifoldWithBoundary ∧
        d.spaceEq ∧ d.imageSpaceEq ∧
        d.spaceIsTopologicalSolidTorus ∧ d.imageIsTopologicalSolidTorus ∧
        d.isCylindricalDiagram ∧ d.imageIsCylindricalDiagram ∧
        d.parametrizationEqEnds ∧ d.imageParametrizationEqEnds := by
  constructor
  · rintro ⟨P, P', f, f', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨⟨g, N, P, P', f, f'⟩, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12⟩
  · rintro ⟨d, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact d.to_isParametrizedSolidTorusTransport h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

theorem IsParametrizedSolidTorusTransport.exists_data_facesFinite
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.facesFinite := by
  obtain ⟨d, hg, hN, hc, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_imageFacesFinite
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.imageFacesFinite := by
  obtain ⟨d, hg, hN, -, hc, -, -, -, -, -, -, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_isCombinatorialManifoldWithBoundary
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.isCombinatorialManifoldWithBoundary := by
  obtain ⟨d, hg, hN, -, -, hc, -, -, -, -, -, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_imageIsCombinatorialManifoldWithBoundary
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.imageIsCombinatorialManifoldWithBoundary := by
  obtain ⟨d, hg, hN, -, -, -, hc, -, -, -, -, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_spaceEq
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.spaceEq := by
  obtain ⟨d, hg, hN, -, -, -, -, hc, -, -, -, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_imageSpaceEq
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.imageSpaceEq := by
  obtain ⟨d, hg, hN, -, -, -, -, -, hc, -, -, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_isCylindricalDiagram
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.isCylindricalDiagram := by
  obtain ⟨d, hg, hN, -, -, -, -, -, -, -, -, hc, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_imageIsCylindricalDiagram
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.imageIsCylindricalDiagram := by
  obtain ⟨d, hg, hN, -, -, -, -, -, -, -, -, -, hc, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_parametrizationEqEnds
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.parametrizationEqEnds := by
  obtain ⟨d, hg, hN, -, -, -, -, -, -, -, -, -, -, hc, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.exists_data_imageParametrizationEqEnds
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    ∃ d : ParametrizedSolidTorusTransportData E F,
      d.g = g ∧ d.N = N ∧ d.imageParametrizationEqEnds := by
  obtain ⟨d, hg, hN, -, -, -, -, -, -, -, -, -, -, -, hc⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  exact ⟨d, hg, hN, hc⟩

theorem IsParametrizedSolidTorusTransport.space_is_topological_solid_torus
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    IsTopologicalSolidTorus N := by
  obtain ⟨d, -, hN, -, -, -, -, -, -, hc, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  change IsTopologicalSolidTorus d.N at hc
  rw [hN] at hc
  exact hc

theorem IsParametrizedSolidTorusTransport.image_is_topological_solid_torus
    {g : E → F} {N : Set E} (h : IsParametrizedSolidTorusTransport g N) :
    IsTopologicalSolidTorus (g '' N) := by
  obtain ⟨d, hg, hN, -, -, -, -, -, -, -, hc, -, -, -, -⟩ :=
    isParametrizedSolidTorusTransport_iff_exists_data.mp h
  change IsTopologicalSolidTorus (d.g '' d.N) at hc
  rw [hg, hN] at hc
  exact hc

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
open Classical in
theorem IsCommonAnnularDerivedNeighborhood.circle_subset_ambient
    {K : Geometry.SimplicialComplex ℝ E} {N J S₀ S₁ : Set E}
    (h : IsCommonAnnularDerivedNeighborhood K N J S₀ S₁) : J ⊆ K.space := by
  obtain ⟨R, L, P₀, -, -, -, -, -, hRK, hLspace, -, -, hP₀R, -, hLP₀, -⟩ := h
  rw [← hLspace, ← hRK.space_eq]
  exact space_mono_of_faces_subset (hLP₀.trans hP₀R)

open Classical in
theorem IsCommonAnnularDerivedNeighborhood.isParametrizedSolidTorusTransport
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Geometry.SimplicialComplex ℝ E} {K' : Geometry.SimplicialComplex ℝ F}
    [Finite K.faces] [Finite K'.faces] {g : E → F}
    {N J S₀ S₁ : Set E} {J' S₀' S₁' : Set F}
    (h : IsCommonAnnularDerivedNeighborhood K N J S₀ S₁)
    (h' : IsCommonAnnularDerivedNeighborhood K' (g '' N) J' S₀' S₁')
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (horK : IsOrientable 3 K)
    (hK' : IsCombinatorialManifoldWithBoundary 3 K') (horK' : IsOrientable 3 K')
    (hJ : IsPLSphere 1 J) (hJ' : IsPLSphere 1 J') :
    IsParametrizedSolidTorusTransport g N := by
  obtain ⟨P, f, hPfin, hP, hPN, hsolid, hf, hends⟩ :=
    h.exists_solid_torus hK horK hJ
  obtain ⟨P', f', hP'fin, hP', hP'N, hsolid', hf', hends'⟩ :=
    h'.exists_solid_torus hK' horK' hJ'
  exact ⟨P, P', f, f', hPfin, hP'fin, hP, hP', hPN, hP'N,
    hsolid, hsolid', hf, hf', hends, hends'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
