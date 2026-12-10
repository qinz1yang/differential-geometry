module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem iteratedCovGrad_norm_comp_l2
    (g : SmoothRiemannianMetric I M) (r s l m : ℕ) (T : SmoothCcTensor g r s) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + l) m
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l T)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (l + m) T‖ := by
  have hnn1 : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + l) m
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l T)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (l + m) T‖ := norm_nonneg _
  have hsq : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + l) m
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l T)‖ ^ 2 =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (l + m) T‖ ^ 2 := by
    simp only [SmoothCcTensor.norm_def]
    rw [Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r ((s + l) + m),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r (s + (l + m))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact DifferentialGeometry.Analysis.Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp
      (I := I) (M := M) g r s l m T x
  nlinarith [hsq, hnn1, hnn2,
    sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + l) m
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l T)‖ -
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (l + m) T‖)]

theorem exists_forall_sum_norm_iteratedCovGrad_le_l2
    (g : SmoothRiemannianMetric I M) (r s m q : ℕ)
    (hq : Module.finrank ℝ E < 2 * (q - m)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : SmoothCcTensor g r s) (x : M),
        (∑ j ∈ Finset.range m,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T).toSection x))) ≤
          C * ∑ j ∈ Finset.range (q + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T‖ := by
  classical
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  let Cfun : ℕ → ℝ := fun j =>
    Classical.choose
      (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
        (I := I) (M := M) g r (s + j))
  have hCfun_nn : ∀ j : ℕ, 0 ≤ Cfun j := fun j =>
    (Classical.choose_spec
      (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
        (I := I) (M := M) g r (s + j))).1
  have hCfun : ∀ (j : ℕ) (T : SmoothCcTensor g r (s + j)) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g r (s + j) x (T.toSection x) ≤
        (Cfun j) ^ 2 * ∑ i ∈ Finset.range w,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + j) i T‖ ^ 2 := fun j =>
    (Classical.choose_spec
      (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
        (I := I) (M := M) g r (s + j))).2
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, Cfun j :=
    Finset.sum_nonneg (fun j _ => hCfun_nn j)
  refine ⟨(∑ j ∈ Finset.range m, Cfun j) * Real.sqrt (w : ℝ) + 1, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hsum_nn (Real.sqrt_nonneg _)) zero_lt_one
  intro T x
  set S : ℝ := ∑ j ∈ Finset.range (q + 1),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T‖ with hS_def
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hterm : ∀ j ∈ Finset.range m,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T).toSection x)) ≤
        Cfun j * Real.sqrt (w : ℝ) * S := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hb := hCfun j (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T) x
    have hb' : riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T).toSection x) ≤
        (Cfun j * Real.sqrt (w : ℝ) * S) ^ 2 := by
      refine hb.trans ?_
      have hsum_le : (∑ i ∈ Finset.range w,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + j) i
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T)‖ ^ 2) ≤ (w : ℝ) * S ^ 2 := by
        calc (∑ i ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + j) i
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T)‖ ^ 2)
            = (∑ i ∈ Finset.range w,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (j + i) T‖ ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              rw [iteratedCovGrad_norm_comp_l2
                (I := I) (M := M) g r s j i T]
          _ ≤ ∑ _i ∈ Finset.range w, S ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hiw : i < w := Finset.mem_range.mp hi
              have hle : j + i ≤ q := by
                have hdiv : Module.finrank ℝ E / 2 < q - m := by
                  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
                  simpa [Nat.mul_comm] using hq
                rw [hw_def] at hiw
                omega
              have hsingle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (j + i) T‖ ≤ S := by
                rw [hS_def]
                exact Finset.single_le_sum (s := Finset.range (q + 1))
                  (f := fun k => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s k T‖)
                  (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
              exact pow_le_pow_left₀ (norm_nonneg _) hsingle 2
          _ = (w : ℝ) * S ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (Cfun j) ^ 2 * (∑ i ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + j) i
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T)‖ ^ 2)
          ≤ (Cfun j) ^ 2 * ((w : ℝ) * S ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ = (Cfun j * Real.sqrt (w : ℝ) * S) ^ 2 := by
            rw [show (Cfun j * Real.sqrt (w : ℝ) * S) ^ 2 =
              (Cfun j) ^ 2 * (w : ℝ) * S ^ 2 from by
                rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg w)]]
            ring
    have hsq : (Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T).toSection x))) ^ 2 ≤
        (Cfun j * Real.sqrt (w : ℝ) * S) ^ 2 := by
      rw [Real.sq_sqrt (riemannianFiberNormSq_nonneg (I := I) (M := M) g r (s + j) x _)]
      exact hb'
    exact (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (mul_nonneg (hCfun_nn j) (Real.sqrt_nonneg _)) hS_nn)).2
  calc (∑ j ∈ Finset.range m,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j T).toSection x)))
      ≤ ∑ j ∈ Finset.range m, Cfun j * Real.sqrt (w : ℝ) * S := Finset.sum_le_sum hterm
    _ = ((∑ j ∈ Finset.range m, Cfun j) * Real.sqrt (w : ℝ)) * S := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ ((∑ j ∈ Finset.range m, Cfun j) * Real.sqrt (w : ℝ) + 1) * S := by
        nlinarith [hS_nn]

end Sobolev
end Analysis
end DifferentialGeometry
