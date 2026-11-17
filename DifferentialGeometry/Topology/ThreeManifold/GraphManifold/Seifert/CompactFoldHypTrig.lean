module

public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSpec
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace HypFold

open DifferentialGeometry.Geometry.Hyperbolic

section Angles

variable {α β γ : ℝ}

theorem sqrt_sideCos_eq (hα : 0 < α) (hα' : α ≤ Real.pi / 2) (hβ : 0 < β)
    (hβ' : β ≤ Real.pi / 2) (hγ : 0 < γ) (hγ' : γ ≤ Real.pi / 2) (hs : α + β + γ < Real.pi) :
    Real.sqrt ((CompactShape.sideCos α β γ - 1) / (CompactShape.sideCos α β γ + 1)) =
      hTan α β γ := by
  have hsa := Geometry.Euclidean.EuclidShape.sin_pos_aux hα hα'
  have hsb := Geometry.Euclidean.EuclidShape.sin_pos_aux hβ hβ'
  have hD := hTan_den_pos hα hα' hβ hβ' hγ hγ'
  have e : (CompactShape.sideCos α β γ - 1) / (CompactShape.sideCos α β γ + 1) =
      hTan α β γ ^ 2 := by
    rw [hTan_sq hα hα' hβ hβ' hγ hγ' hs, CompactShape.sideCos]
    have hsab : Real.sin α * Real.sin β ≠ 0 := (mul_pos hsa hsb).ne'
    have e1 : (Real.cos γ + Real.cos α * Real.cos β) / (Real.sin α * Real.sin β) - 1 =
        (Real.cos γ + Real.cos (α + β)) / (Real.sin α * Real.sin β) := by
      rw [Real.cos_add, div_sub_one hsab]
      ring_nf
    have e2 : (Real.cos γ + Real.cos α * Real.cos β) / (Real.sin α * Real.sin β) + 1 =
        (Real.cos γ + Real.cos (α - β)) / (Real.sin α * Real.sin β) := by
      rw [Real.cos_sub, div_add_one hsab]
      ring_nf
    rw [e1, e2, div_div_div_cancel_right₀ hsab]
  rw [e, Real.sqrt_sq (hTan_pos hα hα' hβ hβ' hγ hγ' hs).le]

end Angles

end HypFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert
