module

public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative

public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


omit [NeZero (Module.finrank ℝ E)] in
lemma sum_chartInvGramOnE_chartGramOnE_left
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target)
    (m j : Fin (Module.finrank ℝ E)) :
    ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α m l y *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y =
      (if m = j then (1 : ℝ) else 0) := by
  classical
  set z : M := (extChartAt I α).symm y
  have hz_base : z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    have hsource : z ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsource
  have hprod_eq :
      ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α m l y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y =
        (chartInvGramMatrix (I := I) g α z *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α z) m j := by
    simp only [Matrix.mul_apply]
    rfl
  rw [hprod_eq, chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hz_base]
  by_cases hmj : m = j
  · subst hmj; simp
  · rw [ite_eq_right hmj]
    exact Matrix.one_apply_ne hmj

omit [NeZero (Module.finrank ℝ E)] in
lemma sum_chartInvGramOnE_chartGramOnE_right
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target)
    (m j : Fin (Module.finrank ℝ E)) :
    ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α l m y *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y =
      (if m = j then (1 : ℝ) else 0) := by
  classical
  rw [show (∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α l m y *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) =
      ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α m l y *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y from
      Finset.sum_congr rfl (fun l _ => by
        rw [chartInvGramOnE_symm (I := I) g α l m y])]
  exact sum_chartInvGramOnE_chartGramOnE_left (I := I) g α hy m j

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartGramOnE_swap_indices
    (g : SmoothRiemannianMetric I M) (α : M)
    (k a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α b a) y := by
  congr 1
  funext y'
  exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_symm (I := I) g α a b y'

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramOnE_partialDeriv_eq_christoffel_sum_split
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y =
      (∑ l : Fin (Module.finrank ℝ E),
          Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α k i l y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) +
      (∑ l : Fin (Module.finrank ℝ E),
          Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α k j l y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) := by
  classical
  have hytgt : y ∈ (extChartAt I α).target := interior_subset hy
  let S : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → ℝ :=
    fun a b c =>
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α c b) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α c a) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) y
  have hS : ∀ a b c, S a b c =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α c b) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α c a) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a b) y := fun _ _ _ => rfl
  have hsubst :
      (∑ l : Fin (Module.finrank ℝ E),
          Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α k i l y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) +
        (∑ l : Fin (Module.finrank ℝ E),
            Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α k j l y *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) =
      (∑ l : Fin (Module.finrank ℝ E),
          ((1 / 2 : ℝ) * ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y * S k i m) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) +
      (∑ l : Fin (Module.finrank ℝ E),
          ((1 / 2 : ℝ) * ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y * S k j m) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) := rfl
  rw [hsubst]
  have hT1 :
      (∑ l : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ m : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α l m y * S k i m) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) =
      (1 / 2 : ℝ) *
        ∑ m : Fin (Module.finrank ℝ E), S k i m *
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) := by
    have hreshape :
        (∑ l : Fin (Module.finrank ℝ E),
          ((1 / 2 : ℝ) * ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y * S k i m) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) =
        ∑ l : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (1 / 2 : ℝ) *
            (chartInvGramOnE (I := I) g α l m y * S k i m *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    rw [hreshape, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have hT2 :
      (∑ l : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ m : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α l m y * S k j m) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) =
      (1 / 2 : ℝ) *
        ∑ m : Fin (Module.finrank ℝ E), S k j m *
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) := by
    have hreshape :
        (∑ l : Fin (Module.finrank ℝ E),
          ((1 / 2 : ℝ) * ∑ m : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y * S k j m) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) =
        ∑ l : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (1 / 2 : ℝ) *
            (chartInvGramOnE (I := I) g α l m y * S k j m *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    rw [hreshape, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hT1, hT2]
  have hcollapse1 : ∀ m : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α l m y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y) =
        (if m = j then (1 : ℝ) else 0) := by
    intro m
    exact sum_chartInvGramOnE_chartGramOnE_right (I := I) g α hytgt m j
  have hcollapse2 : ∀ m : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α l m y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) =
        (if m = i then (1 : ℝ) else 0) := by
    intro m
    exact sum_chartInvGramOnE_chartGramOnE_right (I := I) g α hytgt m i
  rw [show
      ((1 / 2 : ℝ) *
        ∑ m : Fin (Module.finrank ℝ E), S k i m *
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y)) +
      ((1 / 2 : ℝ) *
        ∑ m : Fin (Module.finrank ℝ E), S k j m *
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α l m y *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y)) =
      ((1 / 2 : ℝ) *
        ∑ m : Fin (Module.finrank ℝ E),
          S k i m * (if m = j then (1 : ℝ) else 0)) +
      ((1 / 2 : ℝ) *
        ∑ m : Fin (Module.finrank ℝ E),
          S k j m * (if m = i then (1 : ℝ) else 0)) from by
    congr 2
    · refine Finset.sum_congr rfl (fun m _ => ?_); rw [hcollapse1 m]
    · refine Finset.sum_congr rfl (fun m _ => ?_); rw [hcollapse2 m]]
  rw [show
      (∑ m : Fin (Module.finrank ℝ E),
          S k i m * (if m = j then (1 : ℝ) else 0)) =
        S k i j from by
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      simp [hmj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj]
  rw [show
      (∑ m : Fin (Module.finrank ℝ E),
          S k j m * (if m = i then (1 : ℝ) else 0)) =
        S k j i from by
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi]
  rw [hS k i j, hS k j i]
  rw [partialDeriv_chartGramOnE_swap_indices (I := I) g α k j i y,
      partialDeriv_chartGramOnE_swap_indices (I := I) g α i j k y,
      partialDeriv_chartGramOnE_swap_indices (I := I) g α j k i y,
      partialDeriv_chartGramOnE_swap_indices (I := I) g α j i k y,
      partialDeriv_chartGramOnE_swap_indices (I := I) g α i k j y]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramOnE_partialDeriv_eq_christoffel_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i j) y =
      ∑ l : Fin (Module.finrank ℝ E),
        (Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α k i l y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j y +
          Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α k j l y *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l i y) := by
  classical
  rw [DifferentialGeometry.Geometry.chartGramOnE_partialDeriv_eq_christoffel_sum_split (I := I) g α i j k hy]
  rw [← Finset.sum_add_distrib]

end Geometry
end DifferentialGeometry
