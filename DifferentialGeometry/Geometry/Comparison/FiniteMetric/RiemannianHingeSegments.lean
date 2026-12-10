module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.RiemannianHinge
public import DifferentialGeometry.Geometry.Exponential.FiniteMetric.HopfRinow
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

open Bundle Manifold Set
open scoped Manifold ContDiff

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

theorem comparisonAngle_le_arccos_of_segments_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {o : M} {c₁ c₂ : ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc₁0 : c₁ 0 = o) (hc₂0 : c₂ 0 = o)
    (hc₁ : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, dist (c₁ s) (c₁ t) = |s - t|)
    (hc₂ : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, dist (c₂ s) (c₂ t) = |s - t|) :
    ∃ u v : E, g.inner o u u = 1 ∧ g.inner o v v = 1 ∧
      (∀ t ∈ Icc 0 a, c₁ t = g.expMap (⟨o, t • u⟩ : TangentBundle I M)) ∧
      (∀ t ∈ Icc 0 b, c₂ t = g.expMap (⟨o, t • v⟩ : TangentBundle I M)) ∧
      comparisonAngle a b (dist (c₁ a) (c₂ b)) ≤ Real.arccos (g.inner o u v) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  obtain ⟨u, hu, hcu⟩ := Bundle.ContMDiffRiemannianMetric.exists_expMap_eq_of_segment g hr hnorm hc₁
  obtain ⟨v, hv, hcv⟩ := Bundle.ContMDiffRiemannianMetric.exists_expMap_eq_of_segment g hr hnorm hc₂
  subst hc₁0
  have hA : c₁ a = g.expMap (⟨c₁ 0, a • u⟩ : TangentBundle I M) := (hcu a ⟨ha.le, le_rfl⟩).2
  have hB : c₂ b = g.expMap (⟨c₁ 0, b • v⟩ : TangentBundle I M) := by
    rw [← hc₂0]
    exact (hcv b ⟨hb.le, le_rfl⟩).2
  have hv' : g.inner (c₁ 0) v v = 1 := by
    rw [← hc₂0]
    exact hv
  have hminA : dist (c₁ 0) (g.expMap (⟨c₁ 0, a • u⟩ : TangentBundle I M)) = a := by
    rw [← hA, hc₁ 0 ⟨le_rfl, ha.le⟩ a ⟨ha.le, le_rfl⟩, zero_sub, abs_neg, abs_of_pos ha]
  have hminB : dist (c₁ 0) (g.expMap (⟨c₁ 0, b • v⟩ : TangentBundle I M)) = b := by
    rw [← hB, ← hc₂0, hc₂ 0 ⟨le_rfl, hb.le⟩ b ⟨hb.le, le_rfl⟩, zero_sub, abs_neg, abs_of_pos hb]
  refine ⟨u, v, hu, hv', fun t ht => (hcu t ht).2, fun t ht => ?_, ?_⟩
  · rw [← hc₂0]
    exact (hcv t ht).2
  · rw [hA, hB]
    exact comparisonAngle_le_arccos_inner_finite g hr1 hnorm _ u v ha hb hu hv' hminA hminB hsec

theorem comparisonAngle_le_arccos_of_points_finite
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {o y z : M} (hy : y ≠ o) (hz : z ≠ o) :
    ∃ u v : E, g.inner o u u = 1 ∧ g.inner o v v = 1 ∧
      g.expMap (⟨o, dist o y • u⟩ : TangentBundle I M) = y ∧
      g.expMap (⟨o, dist o z • v⟩ : TangentBundle I M) = z ∧
      comparisonAngle (dist o y) (dist o z) (dist y z) ≤ Real.arccos (g.inner o u v) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  obtain ⟨u, hu, -, hyu⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm o y
  obtain ⟨v, hv, -, hzv⟩ := Bundle.ContMDiffRiemannianMetric.exists_unit_segment_expMap g hr hnorm o z
  have hminA : dist o (g.expMap (⟨o, dist o y • u⟩ : TangentBundle I M)) = dist o y := by
    rw [hyu]
  have hminB : dist o (g.expMap (⟨o, dist o z • v⟩ : TangentBundle I M)) = dist o z := by
    rw [hzv]
  have h := comparisonAngle_le_arccos_inner_finite g hr1 hnorm o u v (dist_pos.mpr hy.symm)
    (dist_pos.mpr hz.symm) hu hv hminA hminB hsec
  rw [hyu, hzv] at h
  exact ⟨u, v, hu, hv, hyu, hzv, h⟩

theorem inner_le_cos_comparisonAngle_of_points_of_three_le
    (g : ContMDiffRiemannianMetric I 3 E (TangentSpace I : M → Type _))
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {o y z : M} (hy : y ≠ o) (hz : z ≠ o) :
    ∃ u v : E, g.inner o u u = 1 ∧ g.inner o v v = 1 ∧
      g.expMap (⟨o, dist o y • u⟩ : TangentBundle I M) = y ∧
      g.expMap (⟨o, dist o z • v⟩ : TangentBundle I M) = z ∧
      g.inner o u v ≤ Real.cos (comparisonAngle (dist o y) (dist o z) (dist y z)) := by
  obtain ⟨u, v, hu, hv, hyu, hzv, h⟩ :=
    comparisonAngle_le_arccos_of_points_finite (r := 2) g le_rfl hnorm hsec hy hz
  refine ⟨u, v, hu, hv, hyu, hzv, ?_⟩
  have hcs := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.abs_finite_inner_le g o u v
  rw [hu, hv, Real.sqrt_one, mul_one] at hcs
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcs
  calc g.inner o u v = Real.cos (Real.arccos (g.inner o u v)) := (Real.cos_arccos hlo hhi).symm
    _ ≤ Real.cos (comparisonAngle (dist o y) (dist o z) (dist y z)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (comparisonAngle_mem_Icc _ _ _).1
        (Real.arccos_le_pi _) h

end DifferentialGeometry.Geometry.Comparison.FiniteMetric
