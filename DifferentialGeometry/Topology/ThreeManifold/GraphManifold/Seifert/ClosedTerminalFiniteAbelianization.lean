module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Tactic.Module
public import DifferentialGeometry.Topology.Algebra.Group.LinearRelations

@[expose] public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

private theorem closedTriangleCoefficient_eq (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) :
    (∑ i : Fin 3, q i * (∏ j ∈ Finset.univ.erase i, (p j : ℤ))) =
      q 0 * (p 1 : ℤ) * p 2 + q 1 * (p 0 : ℤ) * p 2 +
        q 2 * (p 0 : ℤ) * p 1 := by
  have h0 : Finset.univ.erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by
    decide
  have h1 : Finset.univ.erase (1 : Fin 3) = ({0, 2} : Finset (Fin 3)) := by
    decide
  have h2 : Finset.univ.erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) := by
    decide
  simp [Fin.sum_univ_succ, h0, h1, h2]
  ring

theorem closedTriangleFibre_zpow_euler_eq_one
    {G : Type u} [CommGroup G] (x : Fin 3 → G) (z : G)
    (p : Fin 3 → ℕ) (q : Fin 3 → ℤ)
    (hboundary : x 0 * x 2 * x 1 = 1)
    (hfill : ∀ i, x i ^ p i * z ^ q i = 1) :
    z ^ (q 0 * (p 1 : ℤ) * p 2 + q 1 * (p 0 : ℤ) * p 2 +
      q 2 * (p 0 : ℤ) * p 1) = 1 := by
  have h := DifferentialGeometry.Topology.Algebra.Group.zpow_euler_eq_one_of_linear_relations
    x z p q 0 (by
      simpa [Fin.prod_univ_three, mul_assoc, mul_comm, mul_left_comm] using hboundary) hfill
  have hcoef : (0 * (∏ i, (p i : ℤ)) -
      ∑ i, q i * (∏ j ∈ Finset.univ.erase i, (p j : ℤ))) =
      -(q 0 * (p 1 : ℤ) * p 2 + q 1 * (p 0 : ℤ) * p 2 +
        q 2 * (p 0 : ℤ) * p 1) := by
    rw [closedTriangleCoefficient_eq]
    ring
  rw [hcoef] at h
  have hneg : z ^ (-(q 0 * (p 1 : ℤ) * p 2 + q 1 * (p 0 : ℤ) * p 2 +
      q 2 * (p 0 : ℤ) * p 1)) = 1 := h
  rw [zpow_neg] at hneg
  simpa using congrArg (fun w : G => w⁻¹) hneg

theorem finite_closedTriangleAbelianGroup
    (G : Type u) [CommGroup G] (x : Fin 3 → G) (z : G)
    (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (hp : ∀ i, 0 < p i)
    (hgen : Subgroup.closure (Set.range x ∪ {z}) = ⊤)
    (hboundary : x 0 * x 2 * x 1 = 1)
    (hfill : ∀ i, x i ^ p i * z ^ q i = 1)
    (heuler : q 0 * (p 1 : ℤ) * p 2 + q 1 * (p 0 : ℤ) * p 2 +
      q 2 * (p 0 : ℤ) * p 1 ≠ 0) : Finite G := by
  refine DifferentialGeometry.Topology.Algebra.Group.finite_commutative_group_of_linear_relations
    x z p q 0 hp hgen ?_ hfill ?_
  · simpa [Fin.prod_univ_three, mul_assoc, mul_comm, mul_left_comm] using hboundary
  · intro hzero
    apply heuler
    have hQ : (∑ i, q i * (∏ j ∈ Finset.univ.erase i, (p j : ℤ))) = 0 := by
      simpa using hzero
    rwa [closedTriangleCoefficient_eq] at hQ

end DifferentialGeometry.Topology.ThreeManifold.Seifert
