/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

@[expose] public section

section PieceRestrict

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsPiecewiseAffineWithinAt.inter_of_isPolyhedron {f : E → F} {s : Set E} {x : E}
    (hf : IsPiecewiseAffineWithinAt f s x) {P : Set E} (hP : IsPolyhedron P) :
    IsPiecewiseAffineWithinAt f (s ∩ P) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hP
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter (hD q.2), ?_, (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  · exact inter_subset_inter ((hC q.1).2.1) (subset_iUnion D q.2)
  · have heq : (⋃ q : ι × κ, C q.1 ∩ D q.2) = (⋃ i, C i) ∩ ⋃ j, D j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, Prod.exists]
      exact ⟨fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
        fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩⟩
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hCx)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_of_isPolyhedron {f : E → F} {s : Set E}
    (hf : IsPiecewiseAffineOn f s) {P : Set E} (hP : IsPolyhedron P) :
    IsPiecewiseAffineOn f (s ∩ P) :=
  fun x hx => (hf x hx.1).inter_of_isPolyhedron hP

theorem IsPiecewiseAffineWithinAt.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} {x : E} (hf : IsPiecewiseAffineWithinAt f s x) {P : Set F}
    (hP : IsPolyhedron P) : IsPiecewiseAffineWithinAt f (s ∩ f ⁻¹' P) x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hP
  have := hι
  have := hκ
  refine ⟨ι × κ, inferInstance, fun q => C q.1 ∩ A q.1 ⁻¹' D q.2, fun q => A q.1,
    fun q => ⟨(hC q.1).1.inter_preimage (hD q.2) _, ?_,
      (hC q.1).2.2.mono inter_subset_left⟩, ?_⟩
  · rintro y ⟨hyC, hyD⟩
    refine ⟨(hC q.1).2.1 hyC, ?_⟩
    rw [mem_preimage, (hC q.1).2.2 hyC]
    exact mem_iUnion.mpr ⟨q.2, hyD⟩
  · have heq : (⋃ q : ι × κ, C q.1 ∩ A q.1 ⁻¹' D q.2) =
        (⋃ i, C i) ∩ f ⁻¹' ⋃ j, D j := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, Prod.exists]
      constructor
      · rintro ⟨i, j, hyC, hyD⟩
        refine ⟨⟨i, hyC⟩, j, ?_⟩
        rwa [(hC i).2.2 hyC]
      · rintro ⟨⟨i, hyC⟩, j, hyD⟩
        refine ⟨i, j, hyC, ?_⟩
        rwa [← (hC i).2.2 hyC]
    rw [heq]
    exact Filter.inter_mem (nhdsWithin_mono x inter_subset_left hCx)
      (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)

theorem IsPiecewiseAffineOn.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) {P : Set F}
    (hP : IsPolyhedron P) : IsPiecewiseAffineOn f (s ∩ f ⁻¹' P) :=
  fun x hx => (hf x hx.1).inter_preimage_of_isPolyhedron hP

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [FiniteDimensional ℝ E]

def PLPieceIn.restrict {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    PLPieceIn E n X (T.map '' L.space) := by
  have hsub : L.space ⊆ T.complex.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
    exact T.complex.convexHull_subset_space (hL hs) hxs
  have hfin : L.faces.Finite := T.finite_faces.subset hL
  have : Finite L.faces := hfin.to_subtype
  have hbij : BijOn T.map L.space (T.map '' L.space) :=
    (T.bijOn.injOn.mono hsub).bijOn_image
  refine ⟨L, hfin, T.map, hbij, T.continuousOn.mono hsub, fun e he => ?_, fun e he => ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).inter_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (T.complex.space ∩ T.map ⁻¹' e.source) ∩ L.space =
        L.space ∩ T.map ⁻¹' e.source := by
      ext x
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩⟩
    rwa [heq] at h
  · have h := (T.isPiecewiseAffineOn_chart_symm e he).inter_preimage_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (e.target ∩ e.symm ⁻¹' Y) ∩
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' L.space =
        e.target ∩ e.symm ⁻¹' (T.map '' L.space) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyY⟩, hyL⟩
        exact ⟨hy, Function.invFunOn T.map T.complex.space (e.symm y), hyL,
          T.bijOn.invOn_invFunOn.2 hyY⟩
      · rintro ⟨hy, z, hz, hzy⟩
        refine ⟨⟨hy, ?_⟩, ?_⟩
        · change e.symm y ∈ Y
          rw [← hzy]
          exact T.bijOn.mapsTo (hsub hz)
        · change Function.invFunOn T.map T.complex.space (e.symm y) ∈ L.space
          rw [← hzy, T.bijOn.invOn_invFunOn.1 (hsub hz)]
          exact hz
    rw [heq] at h
    refine h.congr fun y hy => ?_
    have hmem := hbij.surjOn.mapsTo_invFunOn hy.2
    have hY := (image_mono hsub).trans T.bijOn.mapsTo.image_subset hy.2
    exact T.bijOn.injOn (hsub hmem) (T.bijOn.surjOn.mapsTo_invFunOn hY)
      ((hbij.invOn_invFunOn.2 hy.2).trans (T.bijOn.invOn_invFunOn.2 hY).symm)

theorem PLPieceIn.restrict_complex {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    (T.restrict L hL).complex = L := rfl

theorem PLPieceIn.restrict_map {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ T.complex.faces) :
    (T.restrict L hL).map = T.map := rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end PieceRestrict

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

noncomputable def chartComplex {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
  hC.isPolyhedron.exists_simplicialComplex.choose

theorem chartComplex_faces_finite {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    (chartComplex hC).faces.Finite :=
  hC.isPolyhedron.exists_simplicialComplex.choose_spec.1

theorem chartComplex_space {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) :
    (chartComplex hC).space = C :=
  hC.isPolyhedron.exists_simplicialComplex.choose_spec.2

variable (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
theorem injOn_symm_of_subset_target {C : Set (EuclideanSpace ℝ (Fin n))} (hCe : C ⊆ e.target) :
    InjOn e.symm C :=
  e.symm.injOn.mono (by
    rw [OpenPartialHomeomorph.symm_source]
    exact hCe)

theorem isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPolyhedron C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (e' ∘ e.symm) (C ∩ e.symm ⁻¹' e'.source) := by
  have hpl : IsPiecewiseAffineOn (e.symm ≫ₕ e') (e.target ∩ e.symm ⁻¹' e'.source) := by
    have h := (mem_plGroupoid_iff.mp (StructureGroupoid.compatible (plGroupoid n) he he')).1
    rwa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at h
  have h := hpl.inter_of_isPolyhedron hC
  have hdom : e.target ∩ e.symm ⁻¹' e'.source ∩ C = C ∩ e.symm ⁻¹' e'.source := by
    ext y
    constructor
    · rintro ⟨⟨-, hy⟩, hyC⟩
      exact ⟨hyC, hy⟩
    · rintro ⟨hyC, hy⟩
      exact ⟨⟨hCe hyC, hy⟩, hyC⟩
  rw [hdom] at h
  exact h.congr fun _ _ => rfl

theorem isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPolyhedron C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (Function.invFunOn e.symm C ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (e.symm '' C)) := by
  have hpl : IsPiecewiseAffineOn (e'.symm ≫ₕ e) (e'.target ∩ e'.symm ⁻¹' e.source) := by
    have h := (mem_plGroupoid_iff.mp (StructureGroupoid.compatible (plGroupoid n) he' he)).1
    rwa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at h
  have h := hpl.inter_preimage_of_isPolyhedron hC
  have himg : e.symm '' C = e.source ∩ e ⁻¹' C := e.symm_image_eq_source_inter_preimage hCe
  have hdom : e'.target ∩ e'.symm ⁻¹' e.source ∩ (e'.symm ≫ₕ e) ⁻¹' C =
      e'.target ∩ e'.symm ⁻¹' (e.symm '' C) := by
    rw [himg]
    ext y
    simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply]
    tauto
  rw [hdom] at h
  refine h.congr fun y hy => ?_
  obtain ⟨-, hy⟩ := hy
  rw [mem_preimage, himg] at hy
  change Function.invFunOn e.symm C (e'.symm y) = e (e'.symm y)
  calc
    Function.invFunOn e.symm C (e'.symm y) = Function.invFunOn e.symm C (e.symm (e (e'.symm y))) :=
        by
      rw [e.left_inv hy.1]
    _ = e (e'.symm y) := (injOn_symm_of_subset_target e hCe).leftInvOn_invFunOn hy.2

theorem isPiecewiseAffineOn_chart_symm_chart [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (e' ∘ e.symm) (C ∩ e.symm ⁻¹' e'.source) :=
  isPiecewiseAffineOn_chart_symm_chart_of_isPolyhedron e he hC.isPolyhedron hCe e' he'

theorem isPiecewiseAffineOn_chart_chart_symm [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin
        n)))
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) X) :
    IsPiecewiseAffineOn (Function.invFunOn e.symm C ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (e.symm '' C)) :=
  isPiecewiseAffineOn_chart_chart_symm_of_isPolyhedron e he hC.isPolyhedron hCe e' he'

noncomputable def chartPiece [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    PLPieceIn (EuclideanSpace ℝ (Fin n)) n X (e.symm '' C) where
  complex := chartComplex hC
  finite_faces := chartComplex_faces_finite hC
  map := e.symm
  bijOn := by
    rw [chartComplex_space]
    exact (injOn_symm_of_subset_target e hCe).bijOn_image
  continuousOn := by
    rw [chartComplex_space]
    exact e.continuousOn_symm.mono hCe
  isPiecewiseAffineOn_chart := fun e' he' => by
    rw [chartComplex_space]
    exact isPiecewiseAffineOn_chart_symm_chart e he hC hCe e' he'
  isPiecewiseAffineOn_chart_symm := fun e' he' => by
    rw [chartComplex_space]
    exact isPiecewiseAffineOn_chart_chart_symm e he hC hCe e' he'

theorem chartPiece_map [HasGroupoid X (plGroupoid n)] (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsHPolytope C) (hCe : C ⊆ e.target) :
    (chartPiece e he hC hCe).map = e.symm := rfl

theorem chartPiece_space [HasGroupoid X (plGroupoid n)]
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsHPolytope C) (hCe : C ⊆ e.target) : (chartPiece e he hC hCe).complex.space = C :=
  chartComplex_space hC

theorem exists_isHPolytope_image_symm_mem_nhds (x : X) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), IsHPolytope C ∧
      C ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      (chartAt (EuclideanSpace ℝ (Fin n)) x).symm '' C ∈ 𝓝 x := by
  have hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := mem_chart_source _ x
  obtain ⟨C, hC, hCe, hCnhds⟩ := exists_isHPolytope_subset_mem_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hx))
  refine ⟨C, hC, hCe, ?_⟩
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) x).symm_image_eq_source_inter_preimage hCe]
  exact Filter.inter_mem ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds hx)
    (((chartAt (EuclideanSpace ℝ (Fin n)) x).continuousAt hx).preimage_mem_nhds hCnhds)

end DifferentialGeometry.Topology.PiecewiseLinear
