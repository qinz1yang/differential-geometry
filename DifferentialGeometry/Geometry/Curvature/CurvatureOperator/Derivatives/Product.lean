module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Product

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped _root_.Manifold ContDiff

section RealProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem curvCovDeriv_prod_horizontal
    (h : SmoothRiemannianMetric I M) (gR : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    (m : ℕ) (y : M) (s : ℝ)
    (u : Fin (m + 4) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, s)) :
    curvCovDeriv (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) (h.prod gR) m (y, s) u =
      curvCovDeriv (I := I) (M := M) h m y (fun i => (u i).1) := by
  have hflat : ∀ (t : ℝ) (w : Fin 4 → TangentSpace 𝓘(ℝ, ℝ) t),
      metricRm04At gR t w = 0 := by
    intro t w
    rw [metricRm04At_eq_zero_of_finrank_le_one gR (by simp) t]
    rfl
  exact curvCovDeriv_prod_fst h gR hflat m y s u

theorem curvatureDerivativeNorm_prod_real
    (h : SmoothRiemannianMetric I M) (gR : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    (m : ℕ) (y : M) (s : ℝ) :
    curvDerivNorm (I := I.prod 𝓘(ℝ, ℝ)) m (h.prod gR) (y, s) =
      curvDerivNorm (I := I) m h y := by
  unfold curvDerivNorm curvDerivNormSq
  congr 1
  exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.normSq0S_prod_of_forall_fst (I := I) (J := 𝓘(ℝ, ℝ)) h gR (y, s) (m + 4)
    ((curvCovDeriv (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) (h.prod gR) m) (y, s))
    ((curvCovDeriv (I := I) (M := M) h m) y)
    (fun slots => curvCovDeriv_prod_horizontal (I := I) h gR m y s slots)

end RealProduct

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped _root_.Manifold ContDiff

section RealProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
theorem covStep_prod_horizontal
    (h : SmoothRiemannianMetric I M) (gR : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    {r : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (B : Tensor0SField (𝕜 := ℝ) (E := E × ℝ)
      (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) (n := (∞ : WithTop ℕ∞)) r)
    (hAB : ∀ (y : M) (s : ℝ)
      (u : Fin r → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, s)),
      B (y, s) u = A y (fun i => (u i).1))
    (y : M) (s : ℝ)
    (u : Fin (r + 1) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, s)) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep (I := I) h r A y (fun i => (u i).1) =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covStep (I := I.prod 𝓘(ℝ, ℝ)) (h.prod gR) r B (y, s) u := by
  exact covStep_prod_fst (I := I) (J := 𝓘(ℝ, ℝ)) h gR A B hAB y s u

theorem metricRm04At_prod_real_apply
    (h : SmoothRiemannianMetric I M) (gR : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ)
    (y : M) (s : ℝ)
    (u : Fin 4 → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y, s)) :
    metricRm04At (I := I.prod 𝓘(ℝ, ℝ)) (h.prod gR) (y, s) u =
      metricRm04At (I := I) h y (fun i => (u i).1) := by
  have hflat : ∀ (t : ℝ) (w : Fin 4 → TangentSpace 𝓘(ℝ, ℝ) t),
      metricRm04At gR t w = 0 := by
    intro t w
    rw [metricRm04At_eq_zero_of_finrank_le_one gR (by simp) t]
    rfl
  have hcurv := curvCovDeriv_prod_fst (I := I) (J := 𝓘(ℝ, ℝ)) h gR hflat 0 y s u
  change metricRm04At (h.prod gR) (y, s) u =
    metricRm04At h y (fun i => (u i).1)
  exact hcurv

set_option backward.isDefEq.respectTransparency false in
theorem curvDerivNorm_le_product_real_of_inner_eq
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (b : ℝ) (hb : 0 < b)
    (hproduct : ∀ (y : M) (s : ℝ) (v w : TangentSpace I y) (a c : ℝ),
      gP.inner (y, s) (v, a) (w, c) = h.inner y v w + b * (a * c))
    (m : ℕ) (y : M) (s : ℝ) :
    curvDerivNorm (I := I) m h y ≤
      curvDerivNorm (I := I.prod 𝓘(ℝ, ℝ)) m gP (y, s) := by
  classical
  let gR : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ :=
    scaleMetric b hb (euclideanMetric (E := ℝ))
  have hgR : ∀ (t : ℝ) (a c : ℝ), gR.inner t a c = b * (a * c) := by
    intro t a c
    change (scaleMetric b hb (euclideanMetric (E := ℝ))).inner t a c = b * (a * c)
    rw [scaleMetric_inner, euclideanMetric_inner, Real.inner_apply]
  have heq : gP = h.prod gR := by
    refine SmoothRiemannianMetric.ext_inner (I := I.prod 𝓘(ℝ, ℝ)) ?_
    intro x u w
    obtain ⟨y', s'⟩ := x
    rw [SmoothRiemannianMetric.prod_inner]
    change gP.inner (y', s') u w = h.inner y' u.1 w.1 + gR.inner s' u.2 w.2
    have hu : u = ((u.1, u.2) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y', s')) := rfl
    have hw : w = ((w.1, w.2) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y', s')) := rfl
    rw [hu, hw]
    change gP.inner (y', s') (u.1, u.2) (w.1, w.2) =
      h.inner y' u.1 w.1 + gR.inner s' u.2 w.2
    rw [hproduct y' s' u.1 w.1 u.2 w.2, hgR s' u.2 w.2]
  rw [heq]
  exact curvDerivNorm_le_prod h gR m y s

end RealProduct

end DifferentialGeometry.Geometry.Curvature

end
