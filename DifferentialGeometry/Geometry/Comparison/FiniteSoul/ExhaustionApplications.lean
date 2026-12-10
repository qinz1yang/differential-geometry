module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RayExhaustionConvex
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TotallyConvex
public import Mathlib.Order.CompletePartialOrder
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

open Bundle Manifold Set Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

open DifferentialGeometry.Geometry.Comparison.Soul (rayExhaustion lipschitzWith_rayExhaustion)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_isCompact_isTotallyConvexFinite_superset
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : Set M, IsCompact C ∧ IsTotallyConvexFinite g C ∧ K ⊆ C := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨o, -⟩
  · exact ⟨∅, isCompact_empty, isTotallyConvexFinite_empty g, subset_rfl⟩
  obtain ⟨t, ht⟩ := hK.bddAbove_image (lipschitzWith_rayExhaustion o).continuous.continuousOn
  refine ⟨{x | rayExhaustion o x ≤ t},
    (isCompact_isTotallyConvexFinite_rayExhaustion_sublevel g hr hnorm hsec o t).1,
    (isCompact_isTotallyConvexFinite_rayExhaustion_sublevel g hr hnorm hsec o t).2,
    fun x hx => ht (mem_image_of_mem _ hx)⟩

private theorem exists_isCompact_isTotallyConvexFinite_superset_of_contMDiff_three
    (g : ContMDiffRiemannianMetric I (((2 : ℕ∞) : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : Set M, IsCompact C ∧ IsTotallyConvexFinite g C ∧ K ⊆ C :=
  exists_isCompact_isTotallyConvexFinite_superset g le_rfl hnorm hsec hK

omit [SigmaCompactSpace M] in
theorem IsTotallyConvexFinite.isPreconnected_of_finite
    {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hC : IsTotallyConvexFinite g C) : IsPreconnected C := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨u, -, hseg, hend, hmem⟩ := hC.exists_unit_segment_mem hr hnorm hx hy
  refine ⟨(fun s => g.expMap (⟨x, s • u⟩ : TangentBundle I M)) '' Icc 0 (dist x y), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hmem s hs
  · refine ⟨0, left_mem_Icc.2 dist_nonneg, ?_⟩
    change g.expMap (⟨x, (0 : ℝ) • u⟩ : TangentBundle I M) = x
    rw [zero_smul]
    exact g.expMap_zero (one_le_two.trans hr) x
  · exact ⟨dist x y, right_mem_Icc.2 dist_nonneg, hend⟩
  · refine (isPreconnected_Icc).image _ ?_
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε, hε, fun a ha hab => ?_⟩
    exact (hseg a ha b hb).trans_lt (by rw [← Real.dist_eq]; exact hab)

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
