/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchNestedDescent

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

structure TwoSidedBranchCollarData where
  J : Set (EuclideanSpace ℝ (Fin 2))
  Q : Set (EuclideanSpace ℝ (Fin 2))
  C : Set (EuclideanSpace ℝ (Fin 2))
  ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)

namespace TwoSidedBranchCollarData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

abbrev branchPreimage (d : TwoSidedBranchCollarData) (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) : Prop :=
  hD.branchPreimage c = d.J

abbrev isPolyhedron (d : TwoSidedBranchCollarData) : Prop :=
  IsPolyhedron d.C

abbrev subsetInterior (d : TwoSidedBranchCollarData) (D : SingularTwoCell M) : Prop :=
  d.C ⊆ interior D.domain

abbrev subsetCollar (d : TwoSidedBranchCollarData) : Prop :=
  d.J ⊆ d.C

abbrev mem_nhds (d : TwoSidedBranchCollarData) : Prop :=
  ∀ x ∈ d.J, d.C ∈ 𝓝 x

abbrev isPLHomeomorphOn (d : TwoSidedBranchCollarData) : Prop :=
  IsPLHomeomorphOn d.ρ (d.J ×ˢ Icc (-1 : ℝ) 1) d.C

abbrev fixesZero (d : TwoSidedBranchCollarData) : Prop :=
  ∀ x ∈ d.J, d.ρ (x, 0) = x

abbrev doublePointPreimageInter (d : TwoSidedBranchCollarData) (D : SingularTwoCell M) : Prop :=
  doublePointPreimage D D.domain ∩ d.C = d.J

abbrev upperImage (d : TwoSidedBranchCollarData) : Prop :=
  d.C ∩ d.Q = d.ρ '' (d.J ×ˢ Icc (0 : ℝ) 1)

abbrev lowerImage (d : TwoSidedBranchCollarData) : Prop :=
  d.C \ interior d.Q = d.ρ '' (d.J ×ˢ Icc (-1 : ℝ) 0)

abbrev isPLHomeomorphOnUpper (d : TwoSidedBranchCollarData) : Prop :=
  IsPLHomeomorphOn d.ρ (d.J ×ˢ Icc (0 : ℝ) 1) (d.C ∩ d.Q)

abbrev isPLHomeomorphOnLower (d : TwoSidedBranchCollarData) : Prop :=
  IsPLHomeomorphOn d.ρ (d.J ×ˢ Icc (-1 : ℝ) 0) (d.C \ interior d.Q)

abbrev branchImage (d : TwoSidedBranchCollarData) (D : SingularTwoCell M) : Prop :=
  D '' (d.C ∩ d.Q) ∩ doublePointSet D D.domain = D '' d.J

end TwoSidedBranchCollarData

end DifferentialGeometry.Topology.PiecewiseLinear
