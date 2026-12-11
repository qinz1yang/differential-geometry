module

public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Product

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open MeasureTheory
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Curvature

variable [CompleteSpace E]
variable [I.Boundaryless] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
theorem metricRm04At_product_real_of_inner_eq
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hproduct : ∀ (y : M) (s : ℝ) (v w : TangentSpace I y) (a c : ℝ),
      gP.inner (y, s) (v, a) (w, c) = h.inner y v w + a * c)
    (y : M) (s : ℝ) (v : Fin 4 → TangentSpace I y) (a : Fin 4 → ℝ) :
    metricRm04At (I := I.prod 𝓘(ℝ, ℝ)) gP (y, s) (fun i => (v i, a i)) =
      metricRm04At (I := I) h y v := by
  have heq : gP = h.prod (euclideanMetric (E := ℝ)) := by
    refine SmoothRiemannianMetric.ext_inner (I := I.prod 𝓘(ℝ, ℝ)) ?_
    intro x u w
    obtain ⟨y', s'⟩ := x
    rw [SmoothRiemannianMetric.prod_inner]
    change gP.inner (y', s') u w = h.inner y' u.1 w.1 + inner ℝ u.2 w.2
    have hu : u = ((u.1, u.2) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y', s')) := rfl
    have hw : w = ((w.1, w.2) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (y', s')) := rfl
    rw [hu, hw]
    rw [hproduct y' s' u.1 w.1 u.2 w.2]
    simp [inner, mul_comm]
  rw [heq]
  rw [metricRm04At_productMetric_apply]
  rw [metricRm04At_eq_zero_of_finrank_le_one (I := 𝓘(ℝ, ℝ)) (euclideanMetric (E := ℝ))
    (by simp) s]
  simp

end Curvature


section Product

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

theorem normSq0S_iterCov_ricci_prod_of_ricciFlat [BoundarylessManifold I M]
    [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (hflat : ∀ (y : N) (w : Fin 2 → TangentSpace J y), metricRicciAt h y w = 0)
    (m : ℕ) (p : M × N) :
    normSq0S (g.prod h) p (2 + m) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (g.prod h) 2 (metricRicci (g.prod h)) m p) =
      normSq0S g p.1 (2 + m) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov g 2 (metricRicci g) m p.1) :=
  DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.normSq0S_prod_of_forall_fst (I := I) (J := J) g h p (2 + m) _ _
    (fun slots => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_ricci_prod_flat_apply (I := I) (J := J) g h hflat m p slots)

end Product

end DifferentialGeometry.Geometry.Curvature

end
