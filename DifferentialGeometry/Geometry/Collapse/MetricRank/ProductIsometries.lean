module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

section Congr

variable {A A' Z Z' : Type*} [MetricSpace A] [MetricSpace A'] [MetricSpace Z] [MetricSpace Z']

def prodCongrLeft (e : A ≃ᵢ A') : WithLp 2 (A × Z) ≃ᵢ WithLp 2 (A' × Z) where
  toFun w := WithLp.toLp 2 (e w.fst, w.snd)
  invFun w := WithLp.toLp 2 (e.symm w.fst, w.snd)
  left_inv w := by
    simp only [IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  right_inv w := by
    simp only [IsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [WithLp.prod_dist_sq_eq_add_sq, WithLp.prod_dist_sq_eq_add_sq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, e.dist_eq]

theorem prodCongrLeft_apply (e : A ≃ᵢ A') (a : A) (z : Z) :
    prodCongrLeft e (WithLp.toLp 2 (a, z)) = WithLp.toLp 2 (e a, z) := rfl

def prodCongrRight (e : Z ≃ᵢ Z') : WithLp 2 (A × Z) ≃ᵢ WithLp 2 (A × Z') where
  toFun w := WithLp.toLp 2 (w.fst, e w.snd)
  invFun w := WithLp.toLp 2 (w.fst, e.symm w.snd)
  left_inv w := by
    simp only [IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  right_inv w := by
    simp only [IsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [WithLp.prod_dist_sq_eq_add_sq, WithLp.prod_dist_sq_eq_add_sq]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, e.dist_eq]

theorem prodCongrRight_apply (e : Z ≃ᵢ Z') (a : A) (z : Z) :
    prodCongrRight (A := A) e (WithLp.toLp 2 (a, z)) = WithLp.toLp 2 (a, e z) := rfl

end Congr

section Assoc

variable {A B Z : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace Z]

def prodAssocIso :
    WithLp 2 (WithLp 2 (A × B) × Z) ≃ᵢ WithLp 2 (A × WithLp 2 (B × Z)) where
  toFun w := WithLp.toLp 2 (w.fst.fst, WithLp.toLp 2 (w.fst.snd, w.snd))
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 (w.fst, w.snd.fst), w.snd.snd)
  left_inv w := rfl
  right_inv w := rfl
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    have h1 := WithLp.prod_dist_sq_eq_add_sq v w
    have h2 := WithLp.prod_dist_sq_eq_add_sq v.fst w.fst
    have h3 := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 (v.fst.fst, WithLp.toLp 2 (v.fst.snd, v.snd)) :
        WithLp 2 (A × WithLp 2 (B × Z)))
      (WithLp.toLp 2 (w.fst.fst, WithLp.toLp 2 (w.fst.snd, w.snd)))
    have h4 := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 (v.fst.snd, v.snd) : WithLp 2 (B × Z))
      (WithLp.toLp 2 (w.fst.snd, w.snd))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h3 h4
    rw [h3, h4, h1, h2]
    ring

end Assoc

section RealLine

noncomputable def realEuclideanOneIso : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun x := !₂[x]
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by
    ext i
    fin_cases i
    simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq]
    simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

theorem realEuclideanOneIso_apply (x : ℝ) : realEuclideanOneIso x = !₂[x] := rfl

end RealLine

end DifferentialGeometry.MetricGeometry
