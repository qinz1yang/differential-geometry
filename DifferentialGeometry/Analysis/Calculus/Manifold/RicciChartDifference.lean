module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
public import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Calculus.Manifold

attribute [local instance] Fintype.ofFinite Classical.propDecidable




open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + (-b)| := by ring_nf
    _ ≤ |a| + |(-b)| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

def chartRicciSecondOrderTerm (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g α i k j) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j j) y)

def chartRicciFirstOrderTerm (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    ∑ m : Fin (Module.finrank ℝ E),
      (ChartBridge.Christoffel.chartChristoffel (I := I) g α j m j y *
          ChartBridge.Christoffel.chartChristoffel (I := I) g α i k m y -
        ChartBridge.Christoffel.chartChristoffel (I := I) g α k m j y *
          ChartBridge.Christoffel.chartChristoffel (I := I) g α i j m y)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_eq_secondOrder_add_firstOrder
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciTensor (I := I) g α i k y =
      chartRicciSecondOrderTerm (I := I) g α i k y +
        chartRicciFirstOrderTerm (I := I) g α i k y := by
  classical
  rw [chartRicciTensor_def, chartRicciSecondOrderTerm, chartRicciFirstOrderTerm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [chartRiemannTensor_def]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderTerm_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderTerm (I := I) g α i k y =
      chartRicciSecondOrderTerm (I := I) g α k i y := by
  classical
  rw [chartRicciSecondOrderTerm, chartRicciSecondOrderTerm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hT1 : (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g α i k j) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g α k i j) y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsym : ChartBridge.Christoffel.chartChristoffel (I := I) g α i k j =
        ChartBridge.Christoffel.chartChristoffel (I := I) g α k i j :=
      funext (fun y' => ChartBridge.chartChristoffel_symm (I := I) g α i k j y')
    rw [hsym]
  have hT2 : (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j j) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (ChartBridge.Christoffel.chartChristoffel (I := I) g α k j j) y) := by
    rw [sum_partialDeriv_eq_partialDeriv_sum_christ (I := I) g α i k hy,
        sum_partialDeriv_eq_partialDeriv_sum_christ (I := I) g α k i hy]
    exact partialDeriv_contractedChristoffel_swap (I := I) g α i k hy
  rw [hT1, hT2]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciFirstOrderTerm_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderTerm (I := I) g α i k y =
      chartRicciFirstOrderTerm (I := I) g α k i y := by
  classical
  rw [chartRicciFirstOrderTerm, chartRicciFirstOrderTerm]
  simp only [Finset.sum_sub_distrib]
  have hT3 : (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α j m j y *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i k m y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α j m j y *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α k i m y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [ChartBridge.chartChristoffel_symm (I := I) g α i k m]
  have hT4 : (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α k m j y *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j m y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ m : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α i m j y *
            ChartBridge.Christoffel.chartChristoffel (I := I) g α k j m y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun m _ => ?_)
    ring
  rw [hT3, hT4]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_diff_symm
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
      chartRicciTensor (I := I) g₁ α k i y - chartRicciTensor (I := I) g₂ α k i y := by
  rw [chartRicciTensor_symm (I := I) g₁ α i k hy,
      chartRicciTensor_symm (I := I) g₂ α i k hy]

def ricciDiffPrincipalSymbol (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₂ α j l y *
          (chartChristoffelBracketDeriv (I := I) g₁ α j i k l y -
            chartChristoffelBracketDeriv (I := I) g₂ α j i k l y) -
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₂ α j l y *
          (chartChristoffelBracketDeriv (I := I) g₁ α k i j l y -
            chartChristoffelBracketDeriv (I := I) g₂ α k i j l y))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ricciDiffPrincipalSymbol_def
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              (chartChristoffelBracketDeriv (I := I) g₁ α j i k l y -
                chartChristoffelBracketDeriv (I := I) g₂ α j i k l y) -
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              (chartChristoffelBracketDeriv (I := I) g₁ α k i j l y -
                chartChristoffelBracketDeriv (I := I) g₂ α k i j l y)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciDiffPrincipalSymbol_eq_invGram_weighted_d2_gram_diff
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l k)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l k)) y) +
               (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l i)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l i)) y) -
               (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i k)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i k)) y)) -
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₂ α j l y *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l j)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l j)) y) +
               (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α l i)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α l i)) y) -
               (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₁ α i j)) y -
                 DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₂ α i j)) y))) := by
  classical
  rw [ricciDiffPrincipalSymbol_def]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    simp only [chartChristoffelBracketDeriv]
    ring
  · congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    simp only [chartChristoffelBracketDeriv]
    ring

def chartRicciDiffFirstOrderRemainder (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
      chartRicciSecondOrderTerm (I := I) g₂ α i k y) -
    ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderTerm_sub_eq_principalSymbol_add_remainder
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderTerm (I := I) g₁ α i k y -
        chartRicciSecondOrderTerm (I := I) g₂ α i k y =
      ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y +
        chartRicciDiffFirstOrderRemainder (I := I) g₁ g₂ α i k y := by
  rw [chartRicciDiffFirstOrderRemainder]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciTensor_sub_eq_principalSymbol_add_lowerOrder
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
      ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y +
        (chartRicciDiffFirstOrderRemainder (I := I) g₁ g₂ α i k y +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y)) := by
  rw [chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₁ α i k y,
      chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₂ α i k y]
  have hsplit := chartRicciSecondOrderTerm_sub_eq_principalSymbol_add_remainder
    (I := I) g₁ g₂ α i k y
  rw [show chartRicciSecondOrderTerm (I := I) g₁ α i k y +
            chartRicciFirstOrderTerm (I := I) g₁ α i k y -
          (chartRicciSecondOrderTerm (I := I) g₂ α i k y +
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) =
        (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y) +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) from by ring]
  rw [hsplit]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderTerm_sub_abs_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    {Cdiff : ℝ}
    (hCdiff : ∀ m i j k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k) y| ≤
        Cdiff * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (i k : Fin (Module.finrank ℝ E)) :
    |chartRicciSecondOrderTerm (I := I) g₁ α i k y -
        chartRicciSecondOrderTerm (I := I) g₂ α i k y| ≤
      2 * (Module.finrank ℝ E : ℝ) * Cdiff *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  rw [chartRicciSecondOrderTerm, chartRicciSecondOrderTerm, ← Finset.sum_sub_distrib]
  set jet2 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hjet2_def
  have : 0 ≤ jet2 := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum
    (g := fun _ : Fin (Module.finrank ℝ E) => 2 * Cdiff * jet2) (fun j _ => ?_)) ?_
  · have hjk :
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j j) y) -
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j j) y) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k j) y) -
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j j) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j j) y) := by ring
    rw [hjk]
    refine (abs_sub_le_abs_add_abs _ _).trans ?_
    have h1 := hCdiff j i k j
    have h2 := hCdiff k i j j
    calc |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k j) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k j) y| +
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j j) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j j) y|
        ≤ Cdiff * jet2 + Cdiff * jet2 := add_le_add h1 h2
      _ = 2 * Cdiff * jet2 := by ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show 2 * (Module.finrank ℝ E : ℝ) * Cdiff * jet2 =
          (Module.finrank ℝ E : ℝ) * (2 * Cdiff * jet2) by ring]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciFirstOrderTerm_sub_abs_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    {Clip Mg : ℝ} (hClip_nn : 0 ≤ Clip) (hMg_nn : 0 ≤ Mg)
    (hClip : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k y| ≤
        Clip * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hMg1 : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k y| ≤ Mg)
    (hMg2 : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k y| ≤ Mg)
    (i k : Fin (Module.finrank ℝ E)) :
    |chartRicciFirstOrderTerm (I := I) g₁ α i k y -
        chartRicciFirstOrderTerm (I := I) g₂ α i k y| ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg *
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  rw [chartRicciFirstOrderTerm, chartRicciFirstOrderTerm, ← Finset.sum_sub_distrib]
  set jet1 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y with hjet1_def
  have hjet1_nn : 0 ≤ jet1 := DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_nonneg _ _ _ _
  have hprod : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a₁ a₂ a₃ y *
            ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a₄ a₅ a₆ y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a₁ a₂ a₃ y *
            ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a₄ a₅ a₆ y| ≤
        2 * Clip * Mg * jet1 := by
    intro a₁ a₂ a₃ a₄ a₅ a₆
    set A₁ := ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a₁ a₂ a₃ y
    set A₂ := ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a₁ a₂ a₃ y
    set B₁ := ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α a₄ a₅ a₆ y
    set B₂ := ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α a₄ a₅ a₆ y
    have hsplit : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hA : |A₁ - A₂| ≤ Clip * jet1 := hClip a₁ a₂ a₃
    have hB : |B₁ - B₂| ≤ Clip * jet1 := hClip a₄ a₅ a₆
    have hB₁ : |B₁| ≤ Mg := hMg1 a₄ a₅ a₆
    have hA₂ : |A₂| ≤ Mg := hMg2 a₁ a₂ a₃
    calc |(A₁ - A₂) * B₁| + |A₂ * (B₁ - B₂)|
        = |A₁ - A₂| * |B₁| + |A₂| * |B₁ - B₂| := by rw [abs_mul, abs_mul]
      _ ≤ (Clip * jet1) * Mg + Mg * (Clip * jet1) :=
          add_le_add (mul_le_mul hA hB₁ (abs_nonneg _) (mul_nonneg hClip_nn hjet1_nn))
            (mul_le_mul hA₂ hB (abs_nonneg _) hMg_nn)
      _ = 2 * Clip * Mg * jet1 := by ring
  have hinner : ∀ j : Fin (Module.finrank ℝ E),
      |∑ m : Fin (Module.finrank ℝ E),
          ((ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y) -
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y))| ≤
        (Module.finrank ℝ E : ℝ) * (4 * Clip * Mg * jet1) := by
    intro j
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum
      (g := fun _ : Fin (Module.finrank ℝ E) => 4 * Clip * Mg * jet1) (fun m _ => ?_)) ?_
    · have hrearr :
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y) -
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y) =
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y) -
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y) := by ring
      rw [hrearr]
      refine (abs_sub_le_abs_add_abs _ _).trans ?_
      have h1 := hprod j m j i k m
      have h2 := hprod k m j i j m
      calc |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y| +
            |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y|
          ≤ 2 * Clip * Mg * jet1 + 2 * Clip * Mg * jet1 := add_le_add h1 h2
        _ = 4 * Clip * Mg * jet1 := by ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum
    (g := fun _ : Fin (Module.finrank ℝ E) =>
      (Module.finrank ℝ E : ℝ) * (4 * Clip * Mg * jet1)) (fun j _ => ?_)) ?_
  · have hreorg : ∀ j : Fin (Module.finrank ℝ E),
        ((∑ m : Fin (Module.finrank ℝ E),
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y)) -
          (∑ m : Fin (Module.finrank ℝ E),
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y))) =
          ∑ m : Fin (Module.finrank ℝ E),
            ((ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y) -
              (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y)) := by
      intro j
      exact (Finset.sum_sub_distrib
        (f := fun m : Fin (Module.finrank ℝ E) =>
          ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α j m j y *
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i k m y -
            ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k m j y *
              ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j m y)
        (g := fun m : Fin (Module.finrank ℝ E) =>
          ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α j m j y *
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i k m y -
            ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α k m j y *
              ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j m y)).symm
    rw [hreorg j]
    exact hinner j
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show 4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet1 =
          (Module.finrank ℝ E : ℝ) *
            ((Module.finrank ℝ E : ℝ) * (4 * Clip * Mg * jet1)) by ring]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicci_pou_lip
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ : ℝ) (hQ₁_nn : 0 ≤ Q₁)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (Q₂ : ℝ) (hQ₂_nn : 0 ≤ Q₂)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ c m a q : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gSeq k) α a q)) (extChartAt I α b)| ≤ Q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ i k : Fin (Module.finrank ℝ E),
            |chartRicciTensor (I := I) (gSeq k₁) α i k (extChartAt I α b) -
              chartRicciTensor (I := I) (gSeq k₂) α i k (extChartAt I α b)| ≤
                C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
                  (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨Clip, hClip_pos, hClip⟩ :=
    Spectral.Intrinsic.DeTurckCoefficients.Christoffel.christoffel_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  obtain ⟨Cdiff, hCdiff_pos, hCdiff⟩ :=
    Spectral.Intrinsic.DeTurckCoefficients.Christoffel.christoffelD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁ Q₂ hQ₂_nn hQ₂
  obtain ⟨Mg, hMg_nn, hMg⟩ :=
    Spectral.Intrinsic.DeTurckCoefficients.Christoffel.christoffel_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ hQ₁_nn hQ₁
  let C : ℝ := 2 * (Module.finrank ℝ E : ℝ) * Cdiff +
    4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb i k
  have : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le_jet2 : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)
  have hCdiff' : ∀ m i j k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α i j k) (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α i j k) (extChartAt I α b)| ≤
        Cdiff * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    fun m i j k => hCdiff α hα k₁ k₂ b hb m i j k
  have hClip' : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α i j k (extChartAt I α b) -
        ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α i j k (extChartAt I α b)| ≤
        Clip * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
    fun i j k => hClip α hα k₁ k₂ b hb i j k
  have hMg1 : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₁) α i j k (extChartAt I α b)| ≤ Mg :=
    fun i j k => hMg α hα k₁ b hb i j k
  have hMg2 : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) (gSeq k₂) α i j k (extChartAt I α b)| ≤ Mg :=
    fun i j k => hMg α hα k₂ b hb i j k
  have h2nd := chartRicciSecondOrderTerm_sub_abs_le (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) α hCdiff' i k
  have h1st := chartRicciFirstOrderTerm_sub_abs_le (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) α hClip_pos.le hMg_nn hClip' hMg1 hMg2 i k
  have hsplit :
      chartRicciTensor (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciTensor (I := I) (gSeq k₂) α i k (extChartAt I α b) =
        (chartRicciSecondOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciSecondOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)) +
        (chartRicciFirstOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciFirstOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)) := by
    rw [chartRicciTensor_eq_secondOrder_add_firstOrder
        (I := I) (gSeq k₁) α i k (extChartAt I α b),
      chartRicciTensor_eq_secondOrder_add_firstOrder
        (I := I) (gSeq k₂) α i k (extChartAt I α b)]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  set jet2 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
    (gSeq k₁) (gSeq k₂) α (extChartAt I α b) with hjet2_def
  have h1st' :
      |chartRicciFirstOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
        chartRicciFirstOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)| ≤
        4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 := by
    refine h1st.trans ?_
    refine mul_le_mul_of_nonneg_left hjet1_le_jet2 ?_
    positivity
  calc
    |chartRicciSecondOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciSecondOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)| +
        |chartRicciFirstOrderTerm (I := I) (gSeq k₁) α i k (extChartAt I α b) -
          chartRicciFirstOrderTerm (I := I) (gSeq k₂) α i k (extChartAt I α b)|
      ≤ 2 * (Module.finrank ℝ E : ℝ) * Cdiff * jet2 +
          4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 :=
        add_le_add h2nd h1st'
    _ ≤ C * jet2 := by
      dsimp [C]
      rw [add_mul, add_mul, one_mul]
      linarith

theorem exists_chartRicciTensor_lipschitz_on_compact
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK : IsCompact K)
    (hKsub : K ⊆ interior (extChartAt I α).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i k : Fin (Module.finrank ℝ E),
      |chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y| ≤
        C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  obtain ⟨Clip, hClip_pos, hClip⟩ :=
    Spectral.Intrinsic.DeTurckCoefficients.Christoffel.exists_chartChristoffel_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α hK hKsub
  have hCdiff_each : ∀ m : Fin (Module.finrank ℝ E),
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K, ∀ i j k : Fin (Module.finrank ℝ E),
        |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k) y -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k) y| ≤
          C * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := fun m =>
    Spectral.Intrinsic.DeTurckCoefficients.Christoffel.exists_chartChristoffelDeriv_lipschitz_on_compact (I := I) (M := M) g₁ g₂ α m hK hKsub
  choose Cm hCm_pos hCm using hCdiff_each
  set Cdiff : ℝ := Finset.univ.sup' Finset.univ_nonempty Cm with hCdiff_def
  have : 0 ≤ Cdiff :=
    le_trans (hCm_pos (Classical.arbitrary _)).le
      (Finset.le_sup' Cm (Finset.mem_univ (Classical.arbitrary _)))
  obtain ⟨Mg1, hMg1_nn, hMg1⟩ := Spectral.Tensor.Estimates.ChristoffelCorrection.chartChristoffel_bdd_on_compact (I := I) g₁ α hK hKsub
  obtain ⟨Mg2, hMg2_nn, hMg2⟩ := Spectral.Tensor.Estimates.ChristoffelCorrection.chartChristoffel_bdd_on_compact (I := I) g₂ α hK hKsub
  set Mg : ℝ := max Mg1 Mg2 with hMg_def
  have hMg_nn : 0 ≤ Mg := le_max_of_le_left hMg1_nn
  refine ⟨2 * (Module.finrank ℝ E : ℝ) * Cdiff +
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg + 1, ?_, ?_⟩
  · have h1 : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) * Cdiff := by positivity
    have : 0 ≤ 4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg := by
      have : 0 ≤ Clip := hClip_pos.le
      positivity
    linarith
  intro y hy i k
  have hjet2_nn : 0 ≤ DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _
  have hjet1_le_jet2 : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y
  have hCdiff : ∀ m i j k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k) y| ≤
        Cdiff * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y := by
    intro m i' j' k'
    refine (hCm m y hy i' j' k').trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' Cm (Finset.mem_univ m)) hjet2_nn
  have hClip' : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k y| ≤
        Clip * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
    fun i' j' k' => hClip y hy i' j' k'
  have hMg1' : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α i j k y| ≤ Mg :=
    fun i' j' k' => (hMg1 y hy i' j' k').trans (le_max_left _ _)
  have hMg2' : ∀ i j k : Fin (Module.finrank ℝ E),
      |ChartBridge.Christoffel.chartChristoffel (I := I) g₂ α i j k y| ≤ Mg :=
    fun i' j' k' => (hMg2 y hy i' j' k').trans (le_max_right _ _)
  have h2nd := chartRicciSecondOrderTerm_sub_abs_le (I := I) (M := M) g₁ g₂ α
    hCdiff i k
  have h1st := chartRicciFirstOrderTerm_sub_abs_le (I := I) (M := M) g₁ g₂ α
    hClip_pos.le hMg_nn hClip' hMg1' hMg2' i k
  have hsplit :
      chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y =
        (chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y) +
          (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y) := by
    rw [chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₁ α i k y,
        chartRicciTensor_eq_secondOrder_add_firstOrder (I := I) g₂ α i k y]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  set jet2 : ℝ := DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y with hjet2_def
  have h1st' : |chartRicciFirstOrderTerm (I := I) g₁ α i k y -
        chartRicciFirstOrderTerm (I := I) g₂ α i k y| ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 := by
    refine h1st.trans ?_
    refine mul_le_mul_of_nonneg_left hjet1_le_jet2 ?_
    have : 0 ≤ Clip := hClip_pos.le
    positivity
  calc |chartRicciSecondOrderTerm (I := I) g₁ α i k y -
            chartRicciSecondOrderTerm (I := I) g₂ α i k y| +
          |chartRicciFirstOrderTerm (I := I) g₁ α i k y -
            chartRicciFirstOrderTerm (I := I) g₂ α i k y|
      ≤ 2 * (Module.finrank ℝ E : ℝ) * Cdiff * jet2 +
          4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg * jet2 := add_le_add h2nd h1st'
    _ ≤ (2 * (Module.finrank ℝ E : ℝ) * Cdiff +
          4 * (Module.finrank ℝ E : ℝ) ^ 2 * Clip * Mg + 1) * jet2 := by
        rw [add_mul, add_mul, one_mul]
        have : 0 ≤ jet2 := hjet2_nn
        linarith




end DifferentialGeometry.Analysis.Calculus.Manifold

end
