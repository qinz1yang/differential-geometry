/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolution

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem spliceCore_subset_spliceCylinder : spliceCore ⊆ spliceCylinder := by
  intro p hp
  refine ⟨?_, hp.2⟩
  have h : p.1 = ((0 : ℝ), (0 : ℝ)) := hp.1
  rw [h, mem_spliceSquare]
  norm_num

theorem crossingFigure_subset_spliceCylinder : crossingFigure ⊆ spliceCylinder := by
  rintro p ⟨h | h, ht⟩
  · exact ⟨h.1, ht⟩
  · exact ⟨h.1, ht⟩

theorem spliceFigure_subset_spliceCylinder : spliceFigure ⊆ spliceCylinder := by
  rintro p ⟨h | h, ht⟩
  · exact ⟨h.1, ht⟩
  · exact ⟨h.1, ht⟩

theorem bentFigure_subset_spliceCylinder : bentFigure ⊆ spliceCylinder := by
  rintro p ⟨h | h, ht⟩
  · exact ⟨bentArcPos_subset_spliceSquare h, ht⟩
  · exact ⟨bentArcNeg_subset_spliceSquare h, ht⟩

theorem spliceSquareBoundary_prod_subset_spliceCylinder :
    spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 ⊆ spliceCylinder := by
  rintro p ⟨h, ht⟩
  exact ⟨h.1, ht⟩

structure CrossSeamTubeCore {M : Type u} [TopologicalSpace M] (chart : (ℝ × ℝ) × ℝ → M)
    (figure double branch tube : Set M) : Prop where
  isOpen_tube : IsOpen tube
  continuousOn_chart : ContinuousOn chart spliceCylinder
  injOn_chart : InjOn chart spliceCylinder
  image_subset_tube : chart '' spliceCylinder ⊆ tube
  image_spliceCore : chart '' spliceCore = branch
  image_crossingFigure : chart '' crossingFigure = figure ∩ chart '' spliceCylinder
  double_inter_tube : double ∩ tube = branch

theorem inter_image_spliceCylinder_eq_of_inter_tube_eq {M : Type*} {chart : (ℝ × ℝ) × ℝ → M}
    {double branch tube : Set M} (hsub : chart '' spliceCylinder ⊆ tube)
    (hcore : chart '' spliceCore = branch) (hdouble : double ∩ tube = branch) :
    double ∩ chart '' spliceCylinder = branch := by
  have hbranch : branch ⊆ chart '' spliceCylinder := by
    rw [← hcore]
    exact image_mono spliceCore_subset_spliceCylinder
  rw [← inter_eq_right.mpr hsub, ← inter_assoc, hdouble, inter_eq_left.mpr hbranch]

theorem injOn_comp_crossSeamResolve {M : Type*} {chart : (ℝ × ℝ) × ℝ → M}
    (hinj : InjOn chart spliceCylinder) : InjOn (chart ∘ crossSeamResolve) bentSource := by
  refine hinj.comp injOn_crossSeamResolve fun q hq => spliceFigure_subset_spliceCylinder ?_
  rw [← image_crossSeamResolve]
  exact mem_image_of_mem crossSeamResolve hq

theorem doublePointSet_comp_crossSeamInclude {M : Type*} {chart : (ℝ × ℝ) × ℝ → M}
    (hinj : InjOn chart spliceCylinder) :
    doublePointSet (chart ∘ crossSeamInclude) bentSource = chart '' spliceCore := by
  have h : InjOn chart (crossSeamInclude '' bentSource) := by
    rw [image_crossSeamInclude]
    exact hinj.mono bentFigure_subset_spliceCylinder
  rw [doublePointSet_comp_of_injOn crossSeamInclude chart bentSource h,
    doublePointSet_crossSeamInclude]

theorem inter_image_lateral_eq_image_spliceFigure_inter_image_lateral {M : Type*}
    {chart : (ℝ × ℝ) × ℝ → M} {figure : Set M} (hinj : InjOn chart spliceCylinder)
    (hfig : chart '' crossingFigure = figure ∩ chart '' spliceCylinder) :
    figure ∩ chart '' (spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1) =
      chart '' spliceFigure ∩ chart '' (spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1) := by
  rw [← hinj.image_inter spliceFigure_subset_spliceCylinder
      spliceSquareBoundary_prod_subset_spliceCylinder,
    ← crossingFigure_inter_lateral_eq_spliceFigure_inter_lateral,
    hinj.image_inter crossingFigure_subset_spliceCylinder
      spliceSquareBoundary_prod_subset_spliceCylinder,
    hfig, inter_assoc,
    inter_eq_right.mpr (image_mono (f := chart) spliceSquareBoundary_prod_subset_spliceCylinder)]

end DifferentialGeometry.Topology.PiecewiseLinear
