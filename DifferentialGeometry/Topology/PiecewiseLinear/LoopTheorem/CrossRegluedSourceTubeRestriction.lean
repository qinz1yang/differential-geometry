/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronIn
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceInTopology
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem crossSeamTubeCore_precomp
    {M : Type u} [TopologicalSpace M] {chart : (ℝ × ℝ) × ℝ → M}
    {D S Γ U : Set M}
    (hopen : IsOpen U) (hcont : ContinuousOn chart spliceCylinder)
    (hcinj : InjOn chart spliceCylinder) (hsub : chart '' spliceCylinder ⊆ U)
    (himage : chart '' spliceCore = Γ)
    (hfigure : chart '' crossingFigure = D ∩ chart '' spliceCylinder)
    (hdouble : S ∩ U = Γ)
    {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hf : ContinuousOn f spliceCylinder) (hinj : InjOn f spliceCylinder)
    (hcyl : MapsTo f spliceCylinder spliceCylinder)
    (hcore : f '' spliceCore = spliceCore)
    (hfig : f '' crossingFigure = crossingFigure ∩ f '' spliceCylinder) :
    CrossSeamTubeCore (chart ∘ f) D S Γ U := by
  have hsubf : (chart ∘ f) '' spliceCylinder ⊆ chart '' spliceCylinder := by
    rw [image_comp]
    exact image_mono hcyl.image_subset
  refine ⟨hopen, hcont.comp hf hcyl, hcinj.comp hinj hcyl,
    hsubf.trans hsub, ?_, ?_, hdouble⟩
  · rw [image_comp, hcore, himage]
  · rw [image_comp, hfig]
    have hcross : crossingFigure ⊆ spliceCylinder := by
      intro p hp
      exact ⟨hp.1.elim And.left And.left, hp.2⟩
    rw [hcinj.image_inter hcross hcyl.image_subset]
    rw [hfigure, image_comp]
    exact inter_assoc D (chart '' spliceCylinder) (chart '' (f '' spliceCylinder)) |>.trans
      (congrArg (D ∩ ·) (inter_eq_right.mpr (image_mono hcyl.image_subset)))

theorem PLSeamTubeChart.nonempty_precomp
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {chart : (ℝ × ℝ) × ℝ → M} (C : PLSeamTubeChart M chart)
    {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hf : IsPLHomeomorphOn f spliceCylinder (f '' spliceCylinder))
    (hcyl : MapsTo f spliceCylinder spliceCylinder) :
    Nonempty (PLSeamTubeChart M (chart ∘ f)) := by
  have hpoly := isHPolytope_spliceCylinder.isPolyhedron.image_of_isPiecewiseAffineOn
    hf.isPiecewiseAffineOn hf.bijOn.injOn
  have hsub : f '' spliceCylinder ⊆ C.piece.complex.space := by
    rw [C.space_eq]
    exact hcyl.image_subset
  obtain ⟨P, hPspace, hPmap⟩ := C.piece.exists_restrict_of_isPolyhedron hpoly hsub
  have hparam : IsPLHomeomorphOn f C.piece.complex.space P.complex.space := by
    rw [C.space_eq, hPspace]
    exact hf
  let S := P.precomp C.piece.complex C.piece.finite_faces hparam
  have hmap : S.map = chart ∘ f := by
    change P.map ∘ f = chart ∘ f
    rw [hPmap, C.map_eq]
  have himage : C.piece.map '' (f '' spliceCylinder) = (chart ∘ f) '' spliceCylinder := by
    rw [C.map_eq, image_comp]
  have hbij : BijOn (chart ∘ f) C.piece.complex.space ((chart ∘ f) '' spliceCylinder) := by
    rw [← himage, ← hmap]
    exact S.bijOn
  refine ⟨⟨⟨C.piece.complex, C.piece.finite_faces, chart ∘ f, hbij, ?_, ?_, ?_⟩,
    C.space_eq, rfl⟩⟩
  · rw [← hmap]
    exact S.continuousOn
  · intro e he
    have h := S.isPiecewiseAffineOn_chart e he
    change IsPiecewiseAffineOn (e ∘ S.map)
      (C.piece.complex.space ∩ S.map ⁻¹' e.source) at h
    rwa [hmap] at h
  · intro e he
    have h := S.isPiecewiseAffineOn_chart_symm e he
    change IsPiecewiseAffineOn (Function.invFunOn S.map C.piece.complex.space ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' (C.piece.map '' (f '' spliceCylinder))) at h
    rwa [hmap, himage] at h

end DifferentialGeometry.Topology.PiecewiseLinear
