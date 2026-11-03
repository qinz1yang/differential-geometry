module

public import DifferentialGeometry.Topology.Manifold.BoundaryOrientationContraction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Module

namespace DifferentialGeometry.Topology.Manifold

theorem normalFirstOrientation_eq_of_pos_smul
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e e' : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F)
    (r : ℝ) (hr : 0 < r) (he : ∀ v, e' v = r • e v)
    (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation e' b o = normalFirstOrientation e b o := by
  induction o using Module.Ray.ind with
  | h form hform =>
    rw [normalFirstOrientation_apply, normalFirstOrientation_apply]
    apply (ray_eq_iff _ _).mpr
    have hscale : normalFirstContraction e' form = (r ^ 3) • normalFirstContraction e form := by
      ext v
      rw [AlternatingMap.smul_apply, normalFirstContraction_apply, normalFirstContraction_apply]
      change form (Matrix.vecCons (e' (1, 0)) (fun i => e' (0, v i))) =
        r ^ 3 • form (Matrix.vecCons (e (1, 0)) (fun i => e (0, v i)))
      simp_rw [he]
      have hv : Matrix.vecCons (r • e (1, 0)) (fun i => r • e (0, v i)) =
          fun i => r • Matrix.vecCons (e (1, 0)) (fun j => e (0, v j)) i := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [hv, AlternatingMap.map_smul_univ]
      simp
    rw [hscale]
    exact SameRay.sameRay_pos_smul_left _ (pow_pos hr 3)

end DifferentialGeometry.Topology.Manifold
