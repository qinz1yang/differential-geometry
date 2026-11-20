/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCell
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchPreimage
public import DifferentialGeometry.Topology.Schoenflies.CrosscutSeparation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

structure BoundaryBranchCutData (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) where
  A : Set (EuclideanSpace ℝ (Fin 2))
  C : Set (EuclideanSpace ℝ (Fin 2))
  p : EuclideanSpace ℝ (Fin 2)
  q : EuclideanSpace ℝ (Fin 2)
  r : EuclideanSpace ℝ (Fin 2)
  s : EuclideanSpace ℝ (Fin 2)
  g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  D₁ : SingularTwoCell M
  D₂ : SingularTwoCell M
  D₃ : SingularTwoCell M

namespace BoundaryBranchCutData

variable {hD : NormalSingularCellData D BdM B} {c : hD.singularSet.Branch}

def properties (S : BoundaryBranchCutData hD c) : Prop :=
  IsPLBall 1 S.A ∧ IsPLBall 1 S.C ∧ Disjoint S.A S.C ∧
  hD.branchPreimage c = S.A ∪ S.C ∧
  IsPLHomeomorphOn (hD.branchCoordinate c) S.A
    (hD.singularSet.branchComplex c).space ∧
  IsPLHomeomorphOn (hD.branchCoordinate c) S.C
    (hD.singularSet.branchComplex c).space ∧
  IsPLHomeomorphOn S.g S.A S.C ∧ EqOn D (D ∘ S.g) S.A ∧
  S.D₁.domain ∪ S.D₂.domain ∪ S.D₃.domain = D.domain ∧
  S.D₁.domain ∩ S.D₂.domain = S.A ∧
  S.D₂.domain ∩ S.D₃.domain = S.C ∧
  S.A ⊆ frontier S.D₁.domain ∧ S.A ⊆ frontier S.D₂.domain ∧
  S.C ⊆ frontier S.D₂.domain ∧ S.C ⊆ frontier S.D₃.domain ∧
  Disjoint S.D₁.domain S.D₃.domain ∧
  S.D₁.toFun = D.toFun ∧ S.D₂.toFun = D.toFun ∧ S.D₃.toFun = D.toFun ∧
  IsPLBall 1 (S.D₁.domain ∩ frontier D.domain) ∧
  IsPLBall 1 (S.D₃.domain ∩ frontier D.domain) ∧
  Schoenflies.IsCutPair (frontier S.D₁.domain) S.p S.q S.A
    (S.D₁.domain ∩ frontier D.domain) ∧
  Schoenflies.IsCutPair (frontier S.D₃.domain) S.r S.s S.C
    (S.D₃.domain ∩ frontier D.domain)

theorem isPLBall_A (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLBall 1 S.A :=
  h.1

theorem isPLBall_C (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLBall 1 S.C :=
  h.2.1

theorem disjoint_A_C (S : BoundaryBranchCutData hD c) (h : S.properties) :
    Disjoint S.A S.C :=
  h.2.2.1

theorem branchPreimage_eq (S : BoundaryBranchCutData hD c) (h : S.properties) :
    hD.branchPreimage c = S.A ∪ S.C :=
  h.2.2.2.1

theorem isPLHomeomorphOn_branchCoordinate_A (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLHomeomorphOn (hD.branchCoordinate c) S.A
    (hD.singularSet.branchComplex c).space :=
  h.2.2.2.2.1

theorem isPLHomeomorphOn_branchCoordinate_C (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLHomeomorphOn (hD.branchCoordinate c) S.C
    (hD.singularSet.branchComplex c).space :=
  h.2.2.2.2.2.1

theorem isPLHomeomorphOn_g (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLHomeomorphOn S.g S.A S.C :=
  h.2.2.2.2.2.2.1

theorem eqOn_D_comp_g (S : BoundaryBranchCutData hD c) (h : S.properties) :
    EqOn D (D ∘ S.g) S.A :=
  h.2.2.2.2.2.2.2.1

theorem union_domains (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.D₁.domain ∪ S.D₂.domain ∪ S.D₃.domain = D.domain :=
  h.2.2.2.2.2.2.2.2.1

theorem inter_domains₁₂ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.D₁.domain ∩ S.D₂.domain = S.A :=
  h.2.2.2.2.2.2.2.2.2.1

theorem inter_domains₂₃ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.D₂.domain ∩ S.D₃.domain = S.C :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem A_subset_frontier_D₁ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.A ⊆ frontier S.D₁.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

theorem A_subset_frontier_D₂ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.A ⊆ frontier S.D₂.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem C_subset_frontier_D₂ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.C ⊆ frontier S.D₂.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem C_subset_frontier_D₃ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.C ⊆ frontier S.D₃.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem disjoint_domains₁₃ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    Disjoint S.D₁.domain S.D₃.domain :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem toFun_D₁ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.D₁.toFun = D.toFun :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem toFun_D₂ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.D₂.toFun = D.toFun :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem toFun_D₃ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    S.D₃.toFun = D.toFun :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem isPLBall_inter_frontier_D₁ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLBall 1 (S.D₁.domain ∩ frontier D.domain) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem isPLBall_inter_frontier_D₃ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    IsPLBall 1 (S.D₃.domain ∩ frontier D.domain) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem isCutPair_D₁ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    Schoenflies.IsCutPair (frontier S.D₁.domain) S.p S.q S.A
    (S.D₁.domain ∩ frontier D.domain) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem isCutPair_D₃ (S : BoundaryBranchCutData hD c) (h : S.properties) :
    Schoenflies.IsCutPair (frontier S.D₃.domain) S.r S.s S.C
    (S.D₃.domain ∩ frontier D.domain) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end BoundaryBranchCutData

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
