/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricRealizationHomeomorphism
public import DifferentialGeometry.Topology.SimplicialSet.FiniteRealizationHomology

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u

theorem isZero_singularHomology_geometricSpace_of_card_le
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {k : Type u} [Ring k] (R : ModuleCat.{u} k) (d : ℕ)
    (hd : ∀ s ∈ K.faces, s.card ≤ d) (q : ℕ) (hq : d ≤ q) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) q).obj R).obj (TopCat.of K.space)) := by
  classical
  let _ := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let X := orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let _ : X.HasDimensionLT d := orderedSimplicialSet_hasDimensionLT K.toPreAbstractSimplicialComplex
      d hd
  have hX := X.isZero_homology_of_hasDimensionLT R q d hq
  have hT := hX.of_iso (DifferentialGeometry.Topology.SimplicialSet.SSet.realizationHomologyIso R X q).symm
  exact hT.of_iso (((singularHomologyFunctor (ModuleCat.{u} k) q).obj R).mapIso
    (TopCat.isoOfHomeo (geometricRealizationHomeomorphism K))).symm

end DifferentialGeometry.Topology.SimplicialComplex
