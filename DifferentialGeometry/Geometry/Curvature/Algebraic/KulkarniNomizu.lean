module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor.Curvature

open DifferentialGeometry.Geometry.Curvature

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def kulkarni {V : Type*} (G S : V → V → ℝ) (u v w z : V) : ℝ :=
  S v w * G u z + S u z * G v w - S u w * G v z - S v z * G u w

theorem kulkarni_isAlgCurvForm (G S : LinearMap.BilinForm ℝ V)
    (hG : G.IsSymm) (hS : S.IsSymm) :
    IsAlgCurvForm (fun u v w z =>
      S v w * G u z + S u z * G v w - S u w * G v z - S v z * G u w) := by
  change IsAlgCurvForm (kulkarni (fun a b => G a b) (fun a b => S a b))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ v w z
    simp only [kulkarni, map_add, LinearMap.add_apply]
    ring
  · intro a u v w z
    simp only [kulkarni, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · intro u v w z
    simp only [kulkarni]
    ring
  · intro u v w z
    simp only [kulkarni]
    ring
  · intro u v w z
    simp only [kulkarni]
    rw [hG.eq w v, hG.eq w u, hG.eq v u, hS.eq w v, hS.eq w u, hS.eq v u]
    ring

end DifferentialGeometry.Tensor.Curvature
