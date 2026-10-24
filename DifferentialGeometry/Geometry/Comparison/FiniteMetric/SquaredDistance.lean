import DifferentialGeometry.Geometry.Comparison.FiniteMetric.RiemannianHinge
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Order.LiminfLimsup

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem convexOn_sq_sub_sq_dist_of_fourPointComparison {X : Type*} [MetricSpace X] {S : Set X}
    (hS : fourPointComparison 0 S) {J : Set ℝ} (hJ : Convex ℝ J) {σ : ℝ → X}
    (hσ : ∀ s ∈ J, ∀ t ∈ J, dist (σ s) (σ t) = |s - t|) (hmem : ∀ t ∈ J, σ t ∈ S)
    {q : X} (hq : q ∈ S) :
    ConvexOn ℝ J (fun t => t ^ 2 - dist q (σ t) ^ 2) := by
  refine ⟨hJ, fun x hx y hy a b ha hb hab => ?_⟩
  have hm : a • x + b • y ∈ J := hJ hx hy ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hxm : dist (σ x) (σ ((1 - b) * x + b * y)) = b * dist (σ x) (σ y) := by
    rw [hσ x hx _ hm, hσ x hx y hy, show x - ((1 - b) * x + b * y) = b * (x - y) by ring,
      abs_mul, abs_of_nonneg hb]
  have hmy : dist (σ ((1 - b) * x + b * y)) (σ y) = (1 - b) * dist (σ x) (σ y) := by
    rw [hσ _ hm y hy, hσ x hx y hy, show (1 - b) * x + b * y - y = (1 - b) * (x - y) by ring,
      abs_mul, abs_of_nonneg ha]
  have hk := quadratic_side_comparison_of_fourPointComparison hS (hmem x hx) (hmem y hy)
    (hmem _ hm) hq ⟨hb, by linarith⟩ hxm hmy
  rw [hσ x hx y hy, sq_abs] at hk
  nlinarith

end DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.FiniteComparison

open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem sq_dist_le_point_on_side_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {a b z v : M} {t : ℝ} (ht : t ∈ Icc 0 1) (haz : dist a z = t * dist a b)
    (hzb : dist z b = (1 - t) * dist a b) :
    (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a b ^ 2 ≤ dist v z ^ 2 := by
  have hn : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
    have h1 : ((1 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ (r : ℕ∞ω) + 1 := by gcongr; simpa using h1
  exact quadratic_side_comparison_of_fourPointComparison
    (fourPointComparison_zero_univ_finite g hn hnorm hsec)
    (mem_univ a) (mem_univ b) (mem_univ z) (mem_univ v) ht haz hzb

theorem convexOn_sq_sub_sq_dist_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {J : Set ℝ} (hJ : Convex ℝ J) {σ : ℝ → M}
    (hσ : ∀ s ∈ J, ∀ t ∈ J, dist (σ s) (σ t) = |s - t|) (q : M) :
    ConvexOn ℝ J (fun t => t ^ 2 - dist q (σ t) ^ 2) := by
  have hn : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
    have h1 : ((1 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ (r : ℕ∞ω) + 1 := by gcongr; simpa using h1
  exact convexOn_sq_sub_sq_dist_of_fourPointComparison
    (fourPointComparison_zero_univ_finite g hn hnorm hsec) hJ hσ (fun _ _ => mem_univ _)
    (mem_univ q)

theorem convexOn_sq_sub_sq_dist_expMap_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {o : M} {u : E} {a : ℝ} (hu : g.inner o u u = 1)
    (hmin : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a) (q : M) :
    ConvexOn ℝ (Icc 0 a)
      (fun t => t ^ 2 - dist q (g.expMap (⟨o, t • u⟩ : TangentBundle I M)) ^ 2) :=
  convexOn_sq_sub_sq_dist_finite g hr hnorm hsec (convex_Icc 0 a)
    (g.dist_expMap_smul_eq_of_dist_eq hr hnorm hu hmin).2 q

theorem sq_dist_expMap_le_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (o : M) (u v : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a)
    (hminB : dist o (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) = b) :
    dist (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) ^ 2
      ≤ a ^ 2 + b ^ 2 - 2 * a * b * g.inner o u v := by
  have h := comparisonAngle_le_arccos_inner_finite g hr hnorm o u v ha hb hu hv hminA hminB hsec
  have hlow := abs_dist_sub_le (g.expMap (⟨o, a • u⟩ : TangentBundle I M))
    (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) o
  rw [dist_comm _ o, dist_comm _ o, hminA, hminB] at hlow
  have hup := dist_triangle (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) o
    (g.expMap (⟨o, b • v⟩ : TangentBundle I M))
  rw [dist_comm _ o, hminA, hminB] at hup
  have hcs := DifferentialGeometry.Geometry.Collapse.abs_finite_inner_le g o u v
  rw [hu, hv, Real.sqrt_one, one_mul] at hcs
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (comparisonAngle_mem_Icc _ _ _).1
    (Real.arccos_le_pi _) h
  rw [Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2, cos_comparisonAngle ha hb hlow hup,
    le_div_iff₀ (by positivity)] at hcos
  linarith

theorem comparisonAngle_expMap_antitone_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (o : M) (u v : E) {a b : ℝ} (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a)
    (hminB : dist o (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) = b) :
    DifferentialGeometry.Toponogov.CoordinatewiseNonincreasingOn a b
      (fun s t => comparisonAngle s t (dist (g.expMap (⟨o, s • u⟩ : TangentBundle I M))
        (g.expMap (⟨o, t • v⟩ : TangentBundle I M)))) := by
  have hn : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
    have h1 : ((1 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ (r : ℕ∞ω) + 1 := by gcongr; simpa using h1
  obtain ⟨hγrad, hγmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hu hminA
  obtain ⟨hβrad, hβmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hv hminB
  have h := comparisonAngleNegCurvature_antitone_on_segments le_rfl
    (fourPointComparison_zero_univ_finite g hn hnorm hsec) (mem_univ o)
    (γ := fun s => g.expMap (⟨o, s • u⟩ : TangentBundle I M))
    (β := fun t => g.expMap (⟨o, t • v⟩ : TangentBundle I M))
    (fun s hs => hγrad s (Ioc_subset_Icc_self hs)) (fun t ht => hβrad t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hγmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hβmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  simpa only [comparisonAngleNegCurvature_zero] using h

end DifferentialGeometry.Geometry.FiniteComparison
