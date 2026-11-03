module

public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.PrescribedVelocityHomotopy
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Morse.NormalForm.Local
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Metric Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Geometry.Collapse.ZeroModel

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

theorem linearIsometryEquiv_apply_eq_neg_of_involutive_of_fixedPoint_free {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : W ≃ₗᵢ[ℝ] W)
    (hinv : ∀ x : W, ‖x‖ = 1 → e (e x) = x) (hfree : ∀ x : W, ‖x‖ = 1 → e x ≠ x)
    (x : W) (hx : ‖x‖ = 1) : e x = -x := by
  by_contra hne
  have hy0 : x + e x ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
  have hey : e (x + e x) = x + e x := by rw [map_add, hinv x hx, add_comm]
  have hn : ‖(‖x + e x‖⁻¹ • (x + e x))‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  apply hfree _ hn
  rw [map_smul, hey]

end DifferentialGeometry.Geometry.Collapse.ZeroModel
