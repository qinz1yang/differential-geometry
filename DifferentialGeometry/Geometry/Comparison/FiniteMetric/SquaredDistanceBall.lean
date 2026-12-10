module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.SquaredDistance
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftFrame
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteMetric

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem sq_dist_le_point_on_side_ball_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {o : M} {R : ℝ}
    (hsec : ∀ y ∈ Metric.ball o (32 * R), ∀ w₁ w₂ : TangentSpace I y,
      0 ≤ g.sectionalCurvature y w₁ w₂)
    {a b z v : M} (ha : a ∈ Metric.ball o R) (hb : b ∈ Metric.ball o R)
    (hz : z ∈ Metric.ball o R) (hv : v ∈ Metric.ball o R) {t : ℝ} (ht : t ∈ Icc 0 1)
    (haz : dist a z = t * dist a b) (hzb : dist z b = (1 - t) * dist a b) :
    (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a b ^ 2 ≤ dist v z ^ 2 :=
  quadratic_side_comparison_of_fourPointComparison
    (fourPointComparison_zero_ball_finite g (DifferentialGeometry.Geometry.Comparison.FiniteSoul.two_le_coe_add_one hr) hnorm o R hsec)
    ha hb hz hv ht haz hzb

theorem convexOn_sq_sub_sq_dist_ball_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {o : M} {R : ℝ}
    (hsec : ∀ y ∈ Metric.ball o (32 * R), ∀ w₁ w₂ : TangentSpace I y,
      0 ≤ g.sectionalCurvature y w₁ w₂)
    {J : Set ℝ} (hJ : Convex ℝ J) {σ : ℝ → M}
    (hσ : ∀ s ∈ J, ∀ t ∈ J, dist (σ s) (σ t) = |s - t|) (hmem : ∀ t ∈ J, σ t ∈ Metric.ball o R)
    {q : M} (hq : q ∈ Metric.ball o R) :
    ConvexOn ℝ J (fun t => t ^ 2 - dist q (σ t) ^ 2) :=
  convexOn_sq_sub_sq_dist_of_fourPointComparison
    (fourPointComparison_zero_ball_finite g (DifferentialGeometry.Geometry.Comparison.FiniteSoul.two_le_coe_add_one hr) hnorm o R hsec)
    hJ hσ hmem hq

theorem comparisonAngle_expMap_antitone_ball_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {o : M} {R : ℝ}
    (hsec : ∀ y ∈ Metric.ball o (32 * R), ∀ w₁ w₂ : TangentSpace I y,
      0 ≤ g.sectionalCurvature y w₁ w₂)
    (u v : E) {a b : ℝ} (hR : 0 < R) (haR : a < R) (hbR : b < R)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a)
    (hminB : dist o (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) = b) :
    DifferentialGeometry.Toponogov.CoordinatewiseNonincreasingOn a b
      (fun s t => comparisonAngle s t (dist (g.expMap (⟨o, s • u⟩ : TangentBundle I M))
        (g.expMap (⟨o, t • v⟩ : TangentBundle I M)))) := by
  obtain ⟨hγrad, hγmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hu hminA
  obtain ⟨hβrad, hβmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hv hminB
  have h := comparisonAngleNegCurvature_antitone_on_segments le_rfl
    (fourPointComparison_zero_ball_finite g (DifferentialGeometry.Geometry.Comparison.FiniteSoul.two_le_coe_add_one hr) hnorm o R hsec)
    (Metric.mem_ball_self hR)
    (γ := fun s => g.expMap (⟨o, s • u⟩ : TangentBundle I M))
    (β := fun t => g.expMap (⟨o, t • v⟩ : TangentBundle I M))
    (fun s hs => hγrad s (Ioc_subset_Icc_self hs)) (fun t ht => hβrad t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hγmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hβmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun s hs => by
      rw [Metric.mem_ball, dist_comm, hγrad s (Ioc_subset_Icc_self hs)]
      exact hs.2.trans_lt haR)
    (fun t ht => by
      rw [Metric.mem_ball, dist_comm, hβrad t (Ioc_subset_Icc_self ht)]
      exact ht.2.trans_lt hbR)
  simpa only [comparisonAngleNegCurvature_zero] using h

theorem convexOn_sq_sub_sq_dist_expMap_ball_of_three_le
    (g : ContMDiffRiemannianMetric I 3 E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {o : M} {R : ℝ}
    (hsec : ∀ y ∈ Metric.ball o (32 * R), ∀ w₁ w₂ : TangentSpace I y,
      0 ≤ g.sectionalCurvature y w₁ w₂)
    {u : E} {a : ℝ} (haR : a < R) (hu : g.inner o u u = 1)
    (hmin : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a)
    {q : M} (hq : q ∈ Metric.ball o R) :
    ConvexOn ℝ (Icc 0 a)
      (fun t => t ^ 2 - dist q (g.expMap (⟨o, t • u⟩ : TangentBundle I M)) ^ 2) := by
  obtain ⟨hrad, hseg⟩ := g.dist_expMap_smul_eq_of_dist_eq (r := 2) (by norm_num) hnorm hu hmin
  refine convexOn_sq_sub_sq_dist_ball_finite (r := 2) g (by norm_num) hnorm hsec (convex_Icc 0 a)
    (σ := fun t => g.expMap (⟨o, t • u⟩ : TangentBundle I M)) hseg (fun t ht => ?_) hq
  rw [Metric.mem_ball, dist_comm]
  exact (hrad t ht).trans_lt (ht.2.trans_lt haR)

end DifferentialGeometry.Geometry.Comparison.FiniteMetric
