module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartFrameBounds
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

public section

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Geometry.Metric.Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem sqrt_inner_sum_le
    (g : SmoothRiemannianMetric I M) (q : M)
    {ι : Type*} (s : Finset ι) (v : ι → TangentSpace I q) :
    Real.sqrt (g.inner q (∑ i ∈ s, v i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, Real.sqrt (g.inner q (v i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (DifferentialGeometry.SmoothRiemannianMetric.gNorm_add_le g q _ _).trans
        (add_le_add le_rfl ih)

theorem exists_pos_sqrt_inner_symmL_le_mul_norm_on_compact
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set M}
    (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) p).baseSet) :
    ∃ B : ℝ, 0 < B ∧ ∀ q ∈ K, ∀ w : E,
      Real.sqrt (g.inner q
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q w)
        ((trivializationAt E (TangentSpace I) p).symmL ℝ q w)) ≤ B * ‖w‖ := by
  classical
  obtain ⟨R, hR, hframe⟩ := exists_pos_bound_chartBasisVec_on_compact g p hK hchart
  let A : ℝ := ∑ i, ‖((Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨R * A + 1, by positivity, ?_⟩
  intro q hq w
  have hdecomp : (trivializationAt E (TangentSpace I) p).symmL ℝ q w =
      ∑ i, (Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i • Coordinates.Frame.chartBasisVecFiber (I := I) p i q := by
    conv_lhs => rw [← (Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr w]
    rw [map_sum]
    simp only [map_smul, Coordinates.Frame.chartBasisVecFiber]
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      |(Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i| ≤
        ‖((Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖ * ‖w‖ :=
    (((Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).le_opNorm w
  rw [hdecomp]
  calc
    _ ≤ ∑ i, Real.sqrt (g.inner q
        ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i • Coordinates.Frame.chartBasisVecFiber (I := I) p i q)
        ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i • Coordinates.Frame.chartBasisVecFiber (I := I) p i q)) :=
      sqrt_inner_sum_le g q Finset.univ _
    _ = ∑ i, |(Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i| *
        Real.sqrt (g.inner q (Coordinates.Frame.chartBasisVecFiber (I := I) p i q)
          (Coordinates.Frame.chartBasisVecFiber (I := I) p i q)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [DifferentialGeometry.SmoothRiemannianMetric.metric_inner_smul_self,
        Real.sqrt_mul (sq_nonneg ((Analysis.Multilinear.Coordinates.chartModelBasis E).repr w i)), Real.sqrt_sq_eq_abs]
    _ ≤ ∑ i, (‖((Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap‖ * ‖w‖) * R := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (hcoord i) (hframe q hq i) (Real.sqrt_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = R * A * ‖w‖ := by
      simp only [A, ← Finset.sum_mul]
      ring
    _ ≤ (R * A + 1) * ‖w‖ := by nlinarith only [norm_nonneg w]

end DifferentialGeometry.Geometry.Metric.Coordinates
