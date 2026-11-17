module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottRelaxation
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v w

section Transport

variable {X : Type u} {Y : Type v} {Y' : Type w} [MetricSpace X] [MetricSpace Y]
  [MetricSpace Y'] {p : X} {q : Y} {δ : ℝ}

def KleinerLottApprox.transportTo (f : KleinerLottApprox p q δ) (e : Y ≃ᵢ Y') {q' : Y'}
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

theorem exists_splitting_of_product (k : ℕ) (e : A ≃ᵢ EuclideanSpace ℝ (Fin k)) (hea : e a = 0)
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p k β := by
  have h : HasEuclideanSplitting.{u, v} p k δ :=
    ⟨Z, inferInstance, z, ⟨f.transportTo (prodCongrLeft e)
      (by rw [prodCongrLeft_apply, hea])⟩⟩
  exact h.relax hβ hβ1

theorem exists_splitting_of_product_factor {B : Type w} [MetricSpace B]
    (k : ℕ) (e : A ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × B)) (hea : (e a).fst = 0)
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, max w v} p k β := by
  have h : HasEuclideanSplitting.{u, max w v} p k δ :=
    ⟨WithLp 2 (B × Z), inferInstance, WithLp.toLp 2 ((e a).snd, z),
      ⟨f.transportTo ((prodCongrLeft e).trans prodAssocIso)
        (by
          rw [IsometryEquiv.trans_apply, prodCongrLeft_apply]
          change WithLp.toLp 2 ((e a).fst, WithLp.toLp 2 ((e a).snd, z)) = _
          rw [hea])⟩⟩
  exact h.relax hβ hβ1

end Splitting

section ThinSplitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ} {Z : Type v} [MetricSpace Z] {z : Z}

theorem exists_splitting_of_thin_product (k : ℕ) {a : EuclideanSpace ℝ (Fin k)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p k β :=
  exists_splitting_of_product k (IsometryEquiv.subRight a) (by simp) f hβ hβ1

theorem exists_splitting_of_thin_product_line {a : ℝ}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p 1 β :=
  exists_splitting_of_product 1
    ((IsometryEquiv.subRight a).trans realEuclideanOneIso) (by simp [realEuclideanOneIso])
    f hβ hβ1

theorem exists_splitting_of_thin_product_plane {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    HasEuclideanSplitting.{u, v} p 2 β :=
  exists_splitting_of_thin_product 2 f hβ hβ1

end ThinSplitting

end DifferentialGeometry.MetricGeometry
