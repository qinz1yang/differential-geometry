/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Algebra.Field.ZMod
import DifferentialGeometry.Topology.Homology.FieldPathCones
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryHomology
import DifferentialGeometry.Topology.Homology.FundamentalClass

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def surfaceModTwoFundamentalChain
    (K : Geometry.SimplicialComplex ℝ E) :
    {s : Finset E // s ∈ K.faces ∧ s.card = 3} → ZMod 2 :=
  fun _ => 1

open Classical in
theorem IsCombinatorialManifold.orderedNormalizedBoundary_surfaceModTwoFundamentalChain
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) :
    let _ := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
    SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex 1 (surfaceModTwoFundamentalChain K) = 0 := by
  dsimp only [surfaceModTwoFundamentalChain]
  exact DifferentialGeometry.Homology.orderedNormalizedBoundary_modTwoTopChain
    (m := 1) K hK

open Classical in
private theorem surfaceModTwoFundamentalChain_ne_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space) :
    surfaceModTwoFundamentalChain K ≠ 0 := by
  intro hzero
  apply DifferentialGeometry.Homology.modTwoTopChain_ne_zero (m := 1) K hK hconn.nonempty
  funext s
  exact congrFun hzero s

open Classical in
theorem IsCombinatorialManifold.bettiNumber_two_pos_mod_two
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space) :
    0 < Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 2 :=
  DifferentialGeometry.Homology.bettiNumber_top_pos_mod_two K hK hconn

open Classical in
theorem IsCombinatorialManifold.isPLSphere_two_of_simplyConnectedSpace
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) [SimplyConnectedSpace K.space] :
    IsPLSphere 2 K.space := by
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hb₀ := bettiNumber_zero_of_isConnected K (ZMod 2) hconn
  let _ : Subsingleton (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of K.space)) :=
    fieldSingularHomology_one_subsingleton (k := ZMod 2) (X := K.space)
  have hb₁ : Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 = 0 :=
    Module.finrank_zero_of_subsingleton
  have hb₂ := hK.bettiNumber_two_pos_mod_two K hconn
  have hEuler := eulerChar_eq_sum_bettiNumber K (ZMod 2) 2
    (fun s hs => hK.card_le K hs)
  have hEulerFormula : eulerChar K = 1 +
      (Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 2 : ℤ) := by
    rw [hEuler]
    norm_num [Finset.sum_range_succ, hb₀, hb₁]
  have hle := hK.faceEulerChar_le_two K hconn
  have hEulerEq : SimplicialComplex.faceEulerChar K.toPreAbstractSimplicialComplex = 2 := by
    change eulerChar K ≤ 2 at hle
    change eulerChar K = 2
    rw [hEulerFormula]
    have hb₂cast : (1 : ℤ) ≤
        (Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 2 : ℤ) := by
      exact_mod_cast hb₂
    omega
  exact hK.isPLSphere_two_of_faceEulerChar_eq_two K hconn hEulerEq

end DifferentialGeometry.Topology.PiecewiseLinear
