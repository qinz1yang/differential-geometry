import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Ricci.AffineDifference
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization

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
          (chartGramOnE (I := I) g₂ α p q y - chartGramOnE (I := I) g₁ α p q y) *
          chartInvGramOnE (I := I) g₂ α q l y := by
  classical
  set x : M := (extChartAt I α).symm y with hx_def
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    symm_mem_baseSet_of_mem_interior_target (I := I) α hy
  have hA_unit : IsUnit (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) g₁ α hx_base))
  have hB_unit : IsUnit (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) g₂ α hx_base))
  have hAB : IsUnit (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) ↔
      IsUnit (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x) := ⟨fun _ => hB_unit, fun _ => hA_unit⟩
  have h_id : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ - (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ =
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ *
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) *
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ := Matrix.inv_sub_inv hAB
  have h_entry :
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k l - (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ k l =
        ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ *
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) *
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹) k l := by
    have := congrArg (fun X : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ =>
      X k l) h_id
    simpa using this
  have h_expand :
      ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ *
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) *
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹) k l =
        ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k p *
            (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) p q *
            (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ q l := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul]
  have hkey :
      chartInvGramOnE (I := I) g₁ α k l y - chartInvGramOnE (I := I) g₂ α k l y =
        ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k p *
            (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x - DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x) p q *
            (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ q l := by
    rw [show chartInvGramOnE (I := I) g₁ α k l y = (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k l from rfl,
      show chartInvGramOnE (I := I) g₂ α k l y = (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ k l from rfl,
      h_entry, h_expand]
  rw [hkey]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [show chartInvGramOnE (I := I) g₁ α k p y = (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x)⁻¹ k p from rfl,
    show chartInvGramOnE (I := I) g₂ α q l y = (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x)⁻¹ q l from rfl,
    show chartGramOnE (I := I) g₂ α p q y = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₂ α x p q from rfl,
    show chartGramOnE (I := I) g₁ α p q y = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g₁ α x p q from rfl,
    Matrix.sub_apply]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracket_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j l : Fin (Module.finrank ℝ E)) (y : E) :
    chartChristoffelBracket (I := I) g₁ α i j l y - chartChristoffelBracket (I := I) g₂ α i j l y =
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₁ α l j) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₂ α l j) y) +
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₁ α l i) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₂ α l i) y) -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₁ α i j) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₂ α i j) y) := by
  unfold chartChristoffelBracket
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketDeriv_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) (y : E) :
    chartChristoffelBracketDeriv (I := I) g₁ α m i j l y - chartChristoffelBracketDeriv (I := I) g₂ α m i j l y =
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₁ α l j)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₂ α l j)) y) +
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₁ α l i)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₂ α l i)) y) -
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₁ α i j)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₂ α i j)) y) := by
  unfold chartChristoffelBracketDeriv
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_sub_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartChristoffel (I := I) g₁ α i j k y - chartChristoffel (I := I) g₂ α i j k y =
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
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α i j k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α i j k) y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α k l) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l) y) *
            chartChristoffelBracket (I := I) g₁ α i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α k l) y *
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
    chartRicciSecondOrderTerm (I := I) g₁ α i k y -
        chartRicciSecondOrderTerm (I := I) g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₁ α i k j) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₂ α i k j) y) -
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₁ α i j j) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₂ α i j j) y)) := by
  classical
  rw [chartRicciSecondOrderTerm, chartRicciSecondOrderTerm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciFirstOrderTerm_sub_eq_christoffelDiff
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderTerm (I := I) g₁ α i k y -
        chartRicciFirstOrderTerm (I := I) g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        (((chartChristoffel (I := I) g₁ α j m j y -
                chartChristoffel (I := I) g₂ α j m j y) *
              chartChristoffel (I := I) g₁ α i k m y +
            chartChristoffel (I := I) g₂ α j m j y *
              (chartChristoffel (I := I) g₁ α i k m y -
                chartChristoffel (I := I) g₂ α i k m y)) -
          ((chartChristoffel (I := I) g₁ α k m j y -
                chartChristoffel (I := I) g₂ α k m j y) *
              chartChristoffel (I := I) g₁ α i j m y +
            chartChristoffel (I := I) g₂ α k m j y *
              (chartChristoffel (I := I) g₁ α i j m y -
                chartChristoffel (I := I) g₂ α i j m y))) := by
  classical
  rw [chartRicciFirstOrderTerm, chartRicciFirstOrderTerm, ← Finset.sum_sub_distrib]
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
          ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₁ α i k j) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₂ α i k j) y) -
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₁ α i j j) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₂ α i j j) y))) +
        (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (((chartChristoffel (I := I) g₁ α j m j y -
                  chartChristoffel (I := I) g₂ α j m j y) *
                chartChristoffel (I := I) g₁ α i k m y +
              chartChristoffel (I := I) g₂ α j m j y *
                (chartChristoffel (I := I) g₁ α i k m y -
                  chartChristoffel (I := I) g₂ α i k m y)) -
            ((chartChristoffel (I := I) g₁ α k m j y -
                  chartChristoffel (I := I) g₂ α k m j y) *
                chartChristoffel (I := I) g₁ α i j m y +
              chartChristoffel (I := I) g₂ α k m j y *
                (chartChristoffel (I := I) g₁ α i j m y -
                  chartChristoffel (I := I) g₂ α i j m y)))) := by
  rw [chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₁ α i k y,
    chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₂ α i k y]
  rw [show chartRicciSecondOrderTerm (I := I) g₁ α i k y +
            chartRicciFirstOrderTerm (I := I) g₁ α i k y -
          (chartRicciSecondOrderTerm (I := I) g₂ α i k y +
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) =
        (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y) +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) from by ring]
  rw [chartRicciSecondOrderTerm_sub_eq_christoffelDerivDiff (I := I) g₁ g₂ α i k y,
    chartRicciFirstOrderTerm_sub_eq_christoffelDiff (I := I) g₁ g₂ α i k y]

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
