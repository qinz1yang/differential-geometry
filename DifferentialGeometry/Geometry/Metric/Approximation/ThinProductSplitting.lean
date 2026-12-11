module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottRelaxation
public import DifferentialGeometry.Geometry.Metric.L2Product

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v w

section Splitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ}
  {A : Type*} [MetricSpace A] {Z : Type v} [MetricSpace Z] {a : A} {z : Z}

theorem exists_splitting_of_product (k : ℕ) (e : A ≃ᵢ EuclideanSpace ℝ (Fin k)) (hea : e a = 0)
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    SplittingRank.HasEuclideanSplitting.{u, v} p k β := by
  have h : SplittingRank.HasEuclideanSplitting.{u, v} p k δ :=
    ⟨Z, inferInstance, z, ⟨f.mapTargetIsometryAt (prodCongrLeft e) _
      (by rw [prodCongrLeft_apply, hea])⟩⟩
  exact h.relax hβ hβ1

theorem exists_splitting_of_product_factor {B : Type w} [MetricSpace B]
    (k : ℕ) (e : A ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × B)) (hea : (e a).fst = 0)
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    SplittingRank.HasEuclideanSplitting.{u, max w v} p k β := by
  have h : SplittingRank.HasEuclideanSplitting.{u, max w v} p k δ :=
    ⟨WithLp 2 (B × Z), inferInstance, WithLp.toLp 2 ((e a).snd, z),
      ⟨f.mapTargetIsometryAt ((prodCongrLeft e).trans prodAssocIso) _
        (by
          rw [IsometryEquiv.trans_apply, prodCongrLeft_apply]
          change WithLp.toLp 2 ((e a).fst, WithLp.toLp 2 ((e a).snd, z)) = _
          rw [hea])⟩⟩
  exact h.relax hβ hβ1

end Splitting

section ThinSplitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ} {Z : Type v} [MetricSpace Z] {z : Z}

theorem exists_splitting_of_thin_product (k : ℕ) {a : EuclideanSpace ℝ (Fin k)}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    SplittingRank.HasEuclideanSplitting.{u, v} p k β :=
  exists_splitting_of_product k (IsometryEquiv.subRight a) (by simp) f hβ hβ1

theorem exists_splitting_of_thin_product_line {a : ℝ}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    SplittingRank.HasEuclideanSplitting.{u, v} p 1 β :=
  exists_splitting_of_product 1
    ((IsometryEquiv.subRight a).trans realEuclideanOneIso) (by simp [realEuclideanOneIso])
    f hβ hβ1

theorem exists_splitting_of_thin_product_plane {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    SplittingRank.HasEuclideanSplitting.{u, v} p 2 β :=
  exists_splitting_of_thin_product 2 f hβ hβ1

end ThinSplitting

end DifferentialGeometry.Geometry.Metric.Approximation
