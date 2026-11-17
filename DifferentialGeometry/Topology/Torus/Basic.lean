module

public import Mathlib.Analysis.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

noncomputable section
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology

theorem Torus.conj_zpow_neg_two_mul (t : Torus) :
    conj (((t.1 ^ (-2 : ℤ) * t.2 : Circle)) : ℂ) = (t.1 : ℂ) ^ 2 * ((t.2⁻¹ : Circle) : ℂ) := by
  rw [← Circle.coe_inv_eq_conj, mul_inv_rev, zpow_neg, inv_inv, Circle.coe_mul, Circle.coe_zpow,
    mul_comm]
  norm_cast

end DifferentialGeometry.Topology
