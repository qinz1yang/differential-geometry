module

public import DifferentialGeometry.Geometry.Metric.InnerProductPositivity
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.GlobalComparison
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.RayDistance
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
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

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem germComparisonAngle_expMap_le_arccos
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hcomp : fourPointComparison 0 (univ : Set M))
    (o : M) (u v : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a)
    (hminB : dist o (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) = b) :
    germComparisonAngle 0 (fun s => g.expMap (⟨o, s • u⟩ : TangentBundle I M))
      (fun t => g.expMap (⟨o, t • v⟩ : TangentBundle I M)) ≤ Real.arccos (g.inner o u v) := by
  obtain ⟨hγrad, hγmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hu hminA
  obtain ⟨hβrad, hβmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hv hminB
  set γ : ℝ → M := fun s => g.expMap (⟨o, s • u⟩ : TangentBundle I M) with hγ
  set β : ℝ → M := fun t => g.expMap (⟨o, t • v⟩ : TangentBundle I M) with hβ
  have hjoint := tendsto_limitingComparisonAngle_of_fourPointComparison le_rfl ha hb hcomp
    (mem_univ o) (γ := γ) (β := β)
    (fun s hs => hγrad s (Ioc_subset_Icc_self hs)) (fun t ht => hβrad t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hγmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hβmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  have hα := limitingComparisonAngle_mem_Icc (κ := 0) γ β ha hb
  set α := limitingComparisonAngle 0 a b γ β with hα_def
  rw [germComparisonAngle_eq_of_tendsto hjoint]
  have hlim := dist_div_tendsto_of_joint_comparisonAngle le_rfl ha hb o γ β
    (fun s hs => hγrad s (Ioc_subset_Icc_self hs)) (fun t ht => hβrad t (Ioc_subset_Icc_self ht))
    hjoint one_pos one_pos
  have hle : Real.sqrt (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos α) ≤
      Real.sqrt (g.inner o (u - v) (u - v)) := by
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto hlim ?_
    filter_upwards [g.eventually_dist_expMap_smul_le hr hnorm o u v hε, self_mem_nhdsWithin]
      with t ht htpos
    have ht' : dist (γ t) (β t) ≤ t * (Real.sqrt (g.inner o (u - v) (u - v)) + ε) := ht
    simp only [one_mul]
    rw [div_le_iff₀ (show (0 : ℝ) < t from htpos)]
    linarith
  have key : ∀ x y : TangentSpace I o, g.inner o (x - y) (x - y) =
      g.inner o x x - 2 * g.inner o x y + g.inner o y y := by
    intro x y
    simp only [map_sub, sub_apply]
    rw [g.symm o y x]
    ring
  have hexp : g.inner o (u - v) (u - v) = 2 - 2 * g.inner o u v := by
    have h := key u v
    rw [hu, hv] at h
    exact h.trans (by ring)
  have hnn : 0 ≤ g.inner o (u - v) (u - v) :=
    DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg g o (u - v)
  rw [Real.sqrt_le_sqrt_iff hnn, hexp] at hle
  have hcos : g.inner o u v ≤ Real.cos α := by nlinarith
  calc α = Real.arccos (Real.cos α) := (Real.arccos_cos hα.1 hα.2).symm
    _ ≤ Real.arccos (g.inner o u v) := Real.arccos_le_arccos hcos

theorem comparisonAngle_le_arccos_inner_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 1 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (o : M) (u v : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : dist o (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) = a)
    (hminB : dist o (g.expMap (⟨o, b • v⟩ : TangentBundle I M)) = b)
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) :
    comparisonAngle a b (dist (g.expMap (⟨o, a • u⟩ : TangentBundle I M))
      (g.expMap (⟨o, b • v⟩ : TangentBundle I M))) ≤ Real.arccos (g.inner o u v) := by
  have hn : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) + 1 := by
    have h1 : ((1 : ℕ∞) : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ (r : ℕ∞ω) + 1 := by gcongr; simpa using h1
  obtain ⟨hγrad, hγmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hu hminA
  obtain ⟨hβrad, hβmin⟩ := g.dist_expMap_smul_eq_of_dist_eq hr hnorm hv hminB
  have hhinge := endpointHingeComparison_zero_finite g hn hnorm hsec
    (g.expMap (⟨o, a • u⟩ : TangentBundle I M)) (a + b + 1) o a b
    (fun s => g.expMap (⟨o, s • u⟩ : TangentBundle I M))
    (fun t => g.expMap (⟨o, t • v⟩ : TangentBundle I M)) ha hb (by linarith) rfl
    (fun s hs => hγrad s (Ioc_subset_Icc_self hs)) (fun t ht => hβrad t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hγmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
    (fun s hs t ht => hβmin s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
  rw [comparisonAngleNegCurvature_zero] at hhinge
  exact hhinge.trans (germComparisonAngle_expMap_le_arccos g hr hnorm
    (fourPointComparison_zero_univ_finite g hn hnorm hsec) o u v ha hb hu hv hminA hminB)

end DifferentialGeometry.Geometry.Comparison.FiniteMetric

section RiemannianHingeSmooth

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff ENNReal Topology
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.FiniteMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem sectionalCurvature_nonneg_of_mem_cone
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hsec : ∀ y : M, DifferentialGeometry.Geometry.Curvature.metricRm04At g y ∈
      DifferentialGeometry.tensor04SectionalNonnegativeCone)
    (y : M) (w₁ w₂ : TangentSpace I y) :
    0 ≤ Bundle.ContMDiffRiemannianMetric.sectionalCurvature g y w₁ w₂ := by
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_eq_smooth,
    DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_eq_metricRm04StandardAt_div]
  exact div_nonneg
    ((DifferentialGeometry.Geometry.Curvature.metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      g y).mp (hsec y) w₁ w₂)
    (DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvatureDenominator_nonneg g y w₁ w₂)

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem complete_triangle_angle_of_finite
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g)
    (hsec : ∀ y : M, DifferentialGeometry.Geometry.Curvature.metricRm04At g y ∈
      DifferentialGeometry.tensor04SectionalNonnegativeCone)
    (o : M) (u v : TangentSpace I o) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : g.inner o u u = 1) (hv : g.inner o v v = 1)
    (hminA : (riemannianEDist I o (intrinsicGeodesic g hEnorm o u a)).toReal = a)
    (hminB : (riemannianEDist I o (intrinsicGeodesic g hEnorm o v b)).toReal = b) :
    comparisonAngle (riemannianEDist I o (intrinsicGeodesic g hEnorm o u a)).toReal
      (riemannianEDist I o (intrinsicGeodesic g hEnorm o v b)).toReal
      (riemannianEDist I (intrinsicGeodesic g hEnorm o u a)
        (intrinsicGeodesic g hEnorm o v b)).toReal ≤ Real.arccos (g.inner o u v) := by
  have hd (x y : M) : (riemannianEDist I x y).toReal = dist x y := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hA := Bundle.ContMDiffRiemannianMetric.expMap_smul_eq_intrinsicGeodesic g hEnorm o u a
  have hB := Bundle.ContMDiffRiemannianMetric.expMap_smul_eq_intrinsicGeodesic g hEnorm o v b
  rw [hd, hd, hd] at *
  rw [hminA, hminB, ← hA, ← hB]
  rw [← hA] at hminA
  rw [← hB] at hminB
  exact comparisonAngle_le_arccos_inner_finite (r := ⊤) g le_top hEnorm o u v ha hb hu hv
    hminA hminB (sectionalCurvature_nonneg_of_mem_cone g hsec)

end DifferentialGeometry.Geometry.Comparison.FiniteMetric

end

end RiemannianHingeSmooth
