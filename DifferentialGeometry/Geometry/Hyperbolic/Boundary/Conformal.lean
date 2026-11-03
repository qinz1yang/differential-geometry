module

public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Boundary

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Hyperboloid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem dist_boundaryHomeomorph_sq (e : Hyperboloid E ≃ᵢ Hyperboloid F)
    (ξ η : Metric.sphere (0 : E) 1) :
    dist (boundaryHomeomorph e ξ) (boundaryHomeomorph e η) ^ 2 = dist ξ η ^ 2 /
      ((lorentzExtension e (1, (ξ : E))).1 * (lorentzExtension e (1, (η : E))).1) := by
  have hξ := (lorentzExtension_sphere_time_pos e ξ).ne'
  have hη := (lorentzExtension_sphere_time_pos e η).ne'
  have hform := (lorentzExtension e).map_app (1, (ξ : E)) (1, (η : E))
  simp only [lorentzForm_apply, one_mul] at hform
  rw [← real_inner_comm (lorentzExtension e (1, (η : E))).2
    (lorentzExtension e (1, (ξ : E))).2, ← real_inner_comm (η : E) (ξ : E)] at hform
  simp only [Subtype.dist_eq, dist_eq_norm]
  change ‖(boundaryHomeomorph e ξ : F) - (boundaryHomeomorph e η : F)‖ ^ 2 =
    ‖(ξ : E) - (η : E)‖ ^ 2 /
      ((lorentzExtension e (1, (ξ : E))).1 * (lorentzExtension e (1, (η : E))).1)
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [norm_eq_of_mem_sphere, one_pow]
  rw [boundaryHomeomorph_apply_coe, boundaryHomeomorph_apply_coe,
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hξ, hη]
  nlinarith only [hform]

end DifferentialGeometry.Geometry.Hyperbolic
