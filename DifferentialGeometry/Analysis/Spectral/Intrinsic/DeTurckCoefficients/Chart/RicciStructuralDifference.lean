module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import DifferentialGeometry.Analysis.Calculus.Manifold.RicciChartDifference

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem invGramOnE_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartInvGramOnE (I := I) g₁ α k l y - chartInvGramOnE (I := I) g₂ α k l y =
      ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₁ α k p y *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α p q y - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α p q y) *
          chartInvGramOnE (I := I) g₂ α q l y := by
  classical
  set x : M := (extChartAt I α).symm y with hx_def
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    Christoffel.symm_mem_baseSet_of_mem_interior_target (I := I) α hy
  have hA_unit : IsUnit (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) g₁ α hx_base))
  have hB_unit : IsUnit (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_det_pos (I := I) g₂ α hx_base))
  have hAB : IsUnit (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) ↔
      IsUnit (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x) := ⟨fun _ => hB_unit, fun _ => hA_unit⟩
  have h_id : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ - (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ =
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ *
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) *
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ := Matrix.inv_sub_inv hAB
  have h_entry :
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k l - (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ k l =
        ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹) k l := by
    have := congrArg (fun X : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ =>
      X k l) h_id
    simpa using this
  have h_expand :
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) *
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹) k l =
        ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k p *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) p q *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ q l := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul]
  have hkey :
      chartInvGramOnE (I := I) g₁ α k l y - chartInvGramOnE (I := I) g₂ α k l y =
        ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k p *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x) p q *
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ q l := by
    rw [show chartInvGramOnE (I := I) g₁ α k l y = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k l from rfl,
      show chartInvGramOnE (I := I) g₂ α k l y = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ k l from rfl,
      h_entry, h_expand]
  rw [hkey]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [show chartInvGramOnE (I := I) g₁ α k p y = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k p from rfl,
    show chartInvGramOnE (I := I) g₂ α q l y = (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ q l from rfl,
    show DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α p q y = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₂ α x p q from rfl,
    show DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α p q y = DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x p q from rfl,
    Matrix.sub_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracket_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j l : Fin (Module.finrank ℝ E)) (y : E) :
    chartChristoffelBracket (I := I) g₁ α i j l y - chartChristoffelBracket (I := I) g₂ α i j l y =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l j) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l j) y) +
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l i) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l i) y) -
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j) y) := by
  unfold chartChristoffelBracket
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketDeriv_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) (y : E) :
    chartChristoffelBracketDeriv (I := I) g₁ α m i j l y - chartChristoffelBracketDeriv (I := I) g₂ α m i j l y =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l j)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l j)) y) +
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l i)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l i)) y) -
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j)) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j)) y) := by
  unfold chartChristoffelBracketDeriv
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k y - ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((chartInvGramOnE (I := I) g₁ α k l y - chartInvGramOnE (I := I) g₂ α k l y) *
            chartChristoffelBracket (I := I) g₁ α i j l y +
          chartInvGramOnE (I := I) g₂ α k l y *
            (chartChristoffelBracket (I := I) g₁ α i j l y - chartChristoffelBracket (I := I) g₂ α i j l y)) := by
  classical
  rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket, chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_chartChristoffel_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k) y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l) y) *
            chartChristoffelBracket (I := I) g₁ α i j l y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l) y *
            (chartChristoffelBracket (I := I) g₁ α i j l y - chartChristoffelBracket (I := I) g₂ α i j l y) +
          ((chartInvGramOnE (I := I) g₁ α k l y - chartInvGramOnE (I := I) g₂ α k l y) *
              chartChristoffelBracketDeriv (I := I) g₁ α m i j l y +
            chartInvGramOnE (I := I) g₂ α k l y *
              (chartChristoffelBracketDeriv (I := I) g₁ α m i j l y -
                chartChristoffelBracketDeriv (I := I) g₂ α m i j l y))) := by
  classical
  rw [partialDeriv_chartChristoffel_eq (I := I) g₁ α m i j k hy,
    partialDeriv_chartChristoffel_eq (I := I) g₂ α m i j k hy,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderTerm_sub_eq_christoffelDerivDiff
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    Calculus.Manifold.chartRicciSecondOrderTerm (I := I) g₁ α i k y -
        Calculus.Manifold.chartRicciSecondOrderTerm (I := I) g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k j) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k j) y) -
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j j) y)) := by
  classical
  rw [Calculus.Manifold.chartRicciSecondOrderTerm, Calculus.Manifold.chartRicciSecondOrderTerm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciFirstOrderTerm_sub_eq_christoffelDiff
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    Calculus.Manifold.chartRicciFirstOrderTerm (I := I) g₁ α i k y -
        Calculus.Manifold.chartRicciFirstOrderTerm (I := I) g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        (((ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y) *
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y +
            ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y)) -
          ((ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y) *
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y +
            ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y))) := by
  classical
  rw [Calculus.Manifold.chartRicciFirstOrderTerm, Calculus.Manifold.chartRicciFirstOrderTerm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_sub_eq_christoffelDiff
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
      (∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k j) y -
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k j) y) -
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j j) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j j) y))) +
        (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (((ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y) *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y +
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y)) -
            ((ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y) *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y +
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y)))) := by
  rw [Calculus.Manifold.chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₁ α i k y,
    Calculus.Manifold.chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₂ α i k y]
  rw [show Calculus.Manifold.chartRicciSecondOrderTerm (I := I) g₁ α i k y +
            Calculus.Manifold.chartRicciFirstOrderTerm (I := I) g₁ α i k y -
          (Calculus.Manifold.chartRicciSecondOrderTerm (I := I) g₂ α i k y +
            Calculus.Manifold.chartRicciFirstOrderTerm (I := I) g₂ α i k y) =
        (Calculus.Manifold.chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            Calculus.Manifold.chartRicciSecondOrderTerm (I := I) g₂ α i k y) +
          (Calculus.Manifold.chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            Calculus.Manifold.chartRicciFirstOrderTerm (I := I) g₂ α i k y) from by ring]
  rw [chartRicciSecondOrderTerm_sub_eq_christoffelDerivDiff (I := I) g₁ g₂ α i k y,
    chartRicciFirstOrderTerm_sub_eq_christoffelDiff (I := I) g₁ g₂ α i k y]




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart

end
