module

public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

local notation "HP" => {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}
local notation "HR" => {t : ℝ // 0 ≤ t}

noncomputable def halfPlaneSplitIso : HP ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 1) × HR) where
  toFun v := WithLp.toLp 2 ((!₂[v.1 0] : EuclideanSpace ℝ (Fin 1)), (⟨v.1 1, v.2⟩ : HR))
  invFun w := ⟨!₂[w.fst 0, w.snd.1], by simpa using w.snd.2⟩
  left_inv v := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv w := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ (Subtype.ext ?_))
    · ext i
      fin_cases i
      simp
    · simp
  isometry_toFun := by
    refine Isometry.of_dist_eq fun v w => ?_
    have h := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 ((!₂[v.1 0] : EuclideanSpace ℝ (Fin 1)), (⟨v.1 1, v.2⟩ : HR)))
      (WithLp.toLp 2 ((!₂[w.1 0] : EuclideanSpace ℝ (Fin 1)), (⟨w.1 1, w.2⟩ : HR)))
    have hv := norm_sq_fin_two (v.1 - w.1)
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
    have h1 : dist (!₂[v.1 0] : EuclideanSpace ℝ (Fin 1))
        (!₂[w.1 0] : EuclideanSpace ℝ (Fin 1)) = dist (v.1 0) (w.1 0) :=
      realEuclideanOneIso.dist_eq _ _
    have h2 : dist (⟨v.1 1, v.2⟩ : HR) ⟨w.1 1, w.2⟩ = dist (v.1 1) (w.1 1) := rfl
    have hd : dist v w = ‖v.1 - w.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [h, h1, h2, hd, hv]
    simp only [Real.dist_eq, sq_abs, PiLp.sub_apply]

noncomputable def halfPlaneNestedIso {Z : Type*} [MetricSpace Z] (a : HP) :
    WithLp 2 (HP × Z) ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 1) × WithLp 2 (HR × Z)) :=
  ((prodCongrLeft (Z := Z) halfPlaneSplitIso).trans prodAssocIso).trans
    (prodCongrLeft (IsometryEquiv.subRight (!₂[a.1 0] : EuclideanSpace ℝ (Fin 1))))

theorem halfPlaneNestedIso_apply_base {Z : Type*} [MetricSpace Z] (a : HP) (z : Z) :
    halfPlaneNestedIso a (WithLp.toLp 2 (a, z)) =
      WithLp.toLp 2 (0, WithLp.toLp 2 ((⟨a.1 1, a.2⟩ : HR), z)) := by
  change WithLp.toLp 2 ((!₂[a.1 0] : EuclideanSpace ℝ (Fin 1)) - !₂[a.1 0],
    WithLp.toLp 2 ((⟨a.1 1, a.2⟩ : HR), z)) = _
  rw [sub_self]

end DifferentialGeometry.Geometry.Metric.Approximation
