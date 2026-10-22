import DifferentialGeometry.Geometry.Collapse.MetricRank.KLRelax
import DifferentialGeometry.Geometry.Collapse.MetricRank.ProductIsometries

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v w

section Transport

variable {X : Type u} {Y : Type v} {Y' : Type w} [MetricSpace X] [MetricSpace Y]
  [MetricSpace Y'] {p : X} {q : Y} {δ : ℝ}

def KleinerLottApprox.transportTo_SMR (f : KleinerLottApprox p q δ) (e : Y ≃ᵢ Y') {q' : Y'}
    (hq : e q = q') : KleinerLottApprox p q' δ where
  error_pos := f.error_pos
  error_lt_one := f.error_lt_one
  toFun x := e (f.toFun x)
  basepoint := by rw [f.basepoint, hq]
  distortion x hx x' hx' := by
    rw [e.dist_eq]
    exact f.distortion x hx x' hx'
  coverage y hy := by
    have hy' : dist (e.symm y) q < δ⁻¹ - δ := by
      have h : dist (e.symm y) (e.symm q') = dist y q' := e.symm.dist_eq y q'
      have hq' : e.symm q' = q := by rw [← hq, e.symm_apply_apply]
      rw [hq'] at h
      rw [h]
      exact hy
    have h := Metric.infDist_image e.isometry (x := e.symm y) (t := f.toFun '' Metric.ball p δ⁻¹)
    rw [e.apply_symm_apply, Set.image_image] at h
    rw [h]
    exact f.coverage (e.symm y) hy'

end Transport

section Splitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ}
  {A : Type*} [MetricSpace A] {Z : Type v} [MetricSpace Z] {a : A} {z : Z}

theorem exists_splitting_of_product_SMR (k : ℕ) (e : A ≃ᵢ EuclideanSpace ℝ (Fin k)) (hea : e a = 0)
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p k β := by
  have h : HasEuclideanSplitting.{u, v} p k δ :=
    ⟨Z, inferInstance, z, ⟨f.transportTo_SMR (prodCongrLeft_SMR e)
      (by rw [prodCongrLeft_apply_SMR, hea])⟩⟩
  exact h.relax_SMR hβ hβ1

theorem exists_splitting_of_thin_product_SMR (k : ℕ) {a : EuclideanSpace ℝ (Fin k)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p k β :=
  exists_splitting_of_product_SMR k (IsometryEquiv.subRight a) (by simp) f hβ hβ1

theorem exists_splitting_of_thin_product_line_SMR {a : ℝ}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p 1 β :=
  exists_splitting_of_product_SMR 1
    ((IsometryEquiv.subRight a).trans realEuclideanOneIso_SMR) (by simp [realEuclideanOneIso_SMR])
    f hβ hβ1

theorem exists_splitting_of_thin_product_plane_SMR {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p 2 β :=
  exists_splitting_of_thin_product_SMR 2 f hβ hβ1

end Splitting

end DifferentialGeometry.MetricGeometry
