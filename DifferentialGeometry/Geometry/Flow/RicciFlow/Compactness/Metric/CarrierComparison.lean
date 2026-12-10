module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Geometry.Metric.Family.UniformComparison

public section

set_option autoImplicit false
noncomputable section
open Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Compactness.Metric

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem solution_compact_carrier_metric_curvature_bounds
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hslab : Set.Icc a b ⊆ D.carrier)
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧
      (∀ t ∈ Set.Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
        gRef.inner x v v ≤ L ^ 2 * (S.metric t).inner x v v ∧
        (S.metric t).inner x v v ≤ L ^ 2 * gRef.inner x v v) ∧
      ∀ t ∈ Set.Icc a b, ∀ x ∈ K,
        normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C ^ 2 := by
  obtain ⟨L, hL, heq⟩ := DifferentialGeometry.Geometry.Metric.metricFamily_uniform_comparison_on_compact_carrier
    S.metric hS.smoothMetric isCompact_Icc hslab gRef hK
  let P := {t : ℝ // t ∈ Set.Icc a b} × M
  have hRm : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 4
      (Set.Icc a b) (fun t x => S.rm04 t x) :=
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.mono (I := I) (M := M) hS.rm04Cont hslab
  have hcont := (normSq0S_total_cont (I := I) gRef (s := 4)).comp hRm
  have hcpt : IsCompact (Set.univ ×ˢ K : Set P) := isCompact_univ.prod hK
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  let C := (L ^ 2) ^ 4 * max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨L, C, hL, hC, heq, ?_⟩
  intro t ht x hx
  have hfixedB : |normSq0S (I := I) gRef x 4 (S.rm04 t x)| ≤ B := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using
      hB (⟨t, ht⟩, x) ⟨Set.mem_univ _, hx⟩
  have hfixed : normSq0S (I := I) gRef x 4 (S.rm04 t x) ≤ max B 0 :=
    (le_abs_self _).trans (hfixedB.trans (le_max_left _ _))
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hLpos : 0 < L ^ 2 := lt_of_lt_of_le zero_lt_one hLsq
  have hcompare := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_upper_le_of_equiv (I := I)
    gRef (S.metric t) x 4 hLsq (fun v => ⟨by
      rw [inv_mul_le_iff₀ hLpos]
      exact (heq t ht x hx v).1, (heq t ht x hx v).2⟩) (S.rm04 t x)
  have hbound := hcompare.trans (mul_le_mul_of_nonneg_left hfixed (by positivity))
  have hnonneg : 0 ≤ (L ^ 2) ^ 4 * max B 0 := by positivity
  dsimp [C]
  nlinarith [sq_nonneg ((L ^ 2) ^ 4 * max B 0)]

end DifferentialGeometry.RicciFlow.Compactness.Metric
