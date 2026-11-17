module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

noncomputable section
open Set
open scoped ComplexConjugate Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem Torus.conj_zpow_neg_two_mul (t : Torus) :
    conj (((t.1 ^ (-2 : ℤ) * t.2 : Circle)) : ℂ) = (t.1 : ℂ) ^ 2 * ((t.2⁻¹ : Circle) : ℂ) := by
  rw [← Circle.coe_inv_eq_conj, mul_inv_rev, zpow_neg, inv_inv, Circle.coe_mul, Circle.coe_zpow,
    mul_comm]
  norm_cast

theorem contMDiff_valIcc {ℓ : ℝ} [Fact (0 < ℓ)] :
    ContMDiff (ThreeManifold.torusModel.prod (𝓡∂ 1))
      (ThreeManifold.torusModel.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : Torus × Icc (0 : ℝ) ℓ => (q.1, q.2.1)) :=
  contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

end DifferentialGeometry.Topology
