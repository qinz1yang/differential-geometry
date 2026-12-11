module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily.ChartLinearization
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.SecondDerivative

@[expose] public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
open Set Function
open scoped Topology ContDiff Matrix Manifold BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.LieDerivative


open DifferentialGeometry.Analysis.Calculus.PartialDerivative
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_invGramCoeff_split
    (g₀ : SmoothRiemannianMetric I M) (α : M) (h : RicciLinearization.Variation.ChartMetricPerturbation E)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
      (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
          chartInvGramOnE (I := I) g₀ α q b y')) y
    = -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))
      + -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
          chartInvGramOnE (I := I) g₀ α q b y) := by
  classical
  have hdiff : ∀ q r : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q b y') y :=
    fun q r => ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a r hy).mul
      (h.differentiableAt r q y)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  rw [show (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
          chartInvGramOnE (I := I) g₀ α q b y')) =
      (fun y' => (-1 : ℝ) * ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
          chartInvGramOnE (I := I) g₀ α q b y') from by funext y'; exact (neg_one_mul _).symm]
  rw [partialDeriv_const_mul (E := E) (-1 : ℝ) _
        (DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => hdiff q p)))]
  rw [partialDeriv_sum Finset.univ _ (fun q _ => DifferentiableAt.fun_sum (fun p _ => hdiff q p))]
  have hinner : ∀ q : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
          chartInvGramOnE (I := I) g₀ α q b y') y
      = ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y) := by
    intro q
    rw [partialDeriv_sum Finset.univ _ (fun p _ => hdiff q p)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [partialDeriv_mul (E := E) (fun y' => chartInvGramOnE (I := I) g₀ α a p y' * h p q y')
          (chartInvGramOnE (I := I) g₀ α q b)
          ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
            (h.differentiableAt p q y))
          (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)]
    rw [partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a p) (h p q)
          (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy)
          (h.differentiableAt p q y)]
    ring
  have hstep : ∑ q : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
          chartInvGramOnE (I := I) g₀ α q b y') y
      = ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y) :=
    Finset.sum_congr rfl (fun q _ => hinner q)
  rw [hstep]
  have hsplit : ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y)
      = (∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
              chartInvGramOnE (I := I) g₀ α q b y +
            chartInvGramOnE (I := I) g₀ α a p y * h p q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))
        + (∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
            chartInvGramOnE (I := I) g₀ α q b y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact add_right_comm _ _ _
  rw [hsplit, neg_one_mul, neg_add]

def deTurckVFFirstOrderCorrectionDeriv1 (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : RicciLinearization.Variation.ChartMetricPerturbation E) (m k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      chartInvGramOnE (I := I) g₀ α a b y *
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α a b l y))

def deTurckVFFirstOrderCorrectionDeriv0 (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : RicciLinearization.Variation.ChartMetricPerturbation E) (m k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
              chartInvGramOnE (I := I) g₀ α q b y +
            chartInvGramOnE (I := I) g₀ α a p y * h p q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))) *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a b) y *
        MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y +
      chartInvGramOnE (I := I) g₀ α a b y *
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * h p q y *
                    chartInvGramOnE (I := I) g₀ α q l y +
                  chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
              chartChristoffelBracket (I := I) g₀ α a b l y +
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                  chartInvGramOnE (I := I) g₀ α q l y)) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_christoffelFirstOrderCorrection_split
    (g₀ : SmoothRiemannianMetric I M) (α : M) (h : RicciLinearization.Variation.ChartMetricPerturbation E)
    (m a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y
    = ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * h p q y *
                  chartInvGramOnE (I := I) g₀ α q l y +
                chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
            chartChristoffelBracket (I := I) g₀ α a b l y +
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y))
      + ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α a b l y) := by
  classical
  have hCdiff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => -(∑ q : Fin (Module.finrank ℝ E),
        ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
          chartInvGramOnE (I := I) g₀ α q l y')) y := by
    intro l
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k p hy).mul
      (h.differentiableAt p q y)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  have hgBdiff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffelBracket (I := I) g₀ α a b l) y := by
    intro l
    unfold chartChristoffelBracket
    exact ((differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α a l b hy).add
      (differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α b l a hy)).sub
      (differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α l a b hy)
  rw [show (fun y' => MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') =
      (fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') from by funext y'; rw [MetricFamily.christoffelFirstOrderCorrection]]
  rw [partialDeriv_const_mul (E := E) (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
                chartInvGramOnE (I := I) g₀ α q l y')) *
            chartChristoffelBracket (I := I) g₀ α a b l y')
        (DifferentiableAt.fun_sum (fun l _ => (hCdiff l).mul (hgBdiff l)))]
  rw [partialDeriv_sum Finset.univ
        (fun l y' => (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y')
        (fun l _ => (hCdiff l).mul (hgBdiff l))]
  have hl : ∀ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' =>
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') y
      = ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * h p q y *
                  chartInvGramOnE (I := I) g₀ α q l y +
                chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
            chartChristoffelBracket (I := I) g₀ α a b l y +
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)
        + (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
              chartInvGramOnE (I := I) g₀ α q l y)) *
          chartChristoffelBracket (I := I) g₀ α a b l y := by
    intro l
    rw [partialDeriv_mul (E := E)
          (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q l y'))
          (chartChristoffelBracket (I := I) g₀ α a b l) (hCdiff l) (hgBdiff l)]
    rw [partialDeriv_invGramCoeff_split (I := I) g₀ α h m k l hy]
    ring
  have hstep : ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' =>
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') y
      = ∑ l : Fin (Module.finrank ℝ E),
        (((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * h p q y *
                    chartInvGramOnE (I := I) g₀ α q l y +
                  chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
              chartChristoffelBracket (I := I) g₀ α a b l y +
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                  chartInvGramOnE (I := I) g₀ α q l y)) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)
          + (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α a b l y) :=
    Finset.sum_congr rfl (fun l _ => hl l)
  rw [hstep, Finset.sum_add_distrib, mul_add]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_deTurckVFFirstOrderCorrection_cell
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M) (h : RicciLinearization.Variation.ChartMetricPerturbation E)
    (m k a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' =>
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q b y')) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
        chartInvGramOnE (I := I) g₀ α a b y' *
          MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y
    = ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * h p q y *
                chartInvGramOnE (I := I) g₀ α q b y +
              chartInvGramOnE (I := I) g₀ α a p y * h p q y *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y * h p q y *
              chartInvGramOnE (I := I) g₀ α q b y)) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a b) y *
          MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y +
        chartInvGramOnE (I := I) g₀ α a b y *
          ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * h p q y *
                      chartInvGramOnE (I := I) g₀ α q l y +
                    chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
                chartChristoffelBracket (I := I) g₀ α a b l y +
              (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                    chartInvGramOnE (I := I) g₀ α q l y)) *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)))
      + ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
              chartInvGramOnE (I := I) g₀ α q b y)) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
        chartInvGramOnE (I := I) g₀ α a b y *
          ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (h p q) y *
                  chartInvGramOnE (I := I) g₀ α q l y)) *
              chartChristoffelBracket (I := I) g₀ α a b l y)) := by
  classical
  have hCdiff : DifferentiableAt ℝ (fun y' => -(∑ q : Fin (Module.finrank ℝ E),
      ∑ p : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
        chartInvGramOnE (I := I) g₀ α q b y')) y := by
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
      (h.differentiableAt p q y)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  have hΓdiff : DifferentiableAt ℝ (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
      ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y :=
    (MetricFamily.chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
      (MetricFamily.chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
  have hiGdiff : DifferentiableAt ℝ (chartInvGramOnE (I := I) g₀ α a b) y :=
    RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy
  have hcfocdiff : DifferentiableAt ℝ
      (fun y' => MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y :=
    MetricFamily.christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy
  rw [partialDeriv_add (E := E)
        (fun y' => (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q b y')) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y'))
        (fun y' => chartInvGramOnE (I := I) g₀ α a b y' *
          MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')
        (hCdiff.mul hΓdiff) (hiGdiff.mul hcfocdiff)]
  rw [partialDeriv_mul (E := E)
        (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
            chartInvGramOnE (I := I) g₀ α q b y'))
        (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') hCdiff hΓdiff]
  rw [partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a b)
        (fun y' => MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') hiGdiff hcfocdiff]
  rw [partialDeriv_invGramCoeff_split (I := I) g₀ α h m a b hy]
  rw [partialDeriv_christoffelFirstOrderCorrection_split (I := I) g₀ α h m a b k hy]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_deTurckVFFirstOrderCorrection
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M) (h : RicciLinearization.Variation.ChartMetricPerturbation E)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y
    = deTurckVFFirstOrderCorrectionDeriv0 (I := I) g₀ g_bg α h m k y +
      deTurckVFFirstOrderCorrectionDeriv1 (I := I) g₀ g_bg α h m k y := by
  classical
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' =>
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
              chartInvGramOnE (I := I) g₀ α q b y')) *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y := by
    intro a b
    refine DifferentiableAt.add (DifferentiableAt.mul ?_ ?_) ?_
    · refine DifferentiableAt.neg ?_
      refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
      exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
        (h.differentiableAt p q y)).mul
        (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
    · exact (MetricFamily.chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
        (MetricFamily.chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
    · exact (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul
        (MetricFamily.christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy)
  rw [show (fun y' => MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') =
      (fun y' => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a p y' * h p q y' *
                chartInvGramOnE (I := I) g₀ α q b y')) *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            MetricFamily.christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')) from by
        funext y'; rw [MetricFamily.deTurckVFFirstOrderCorrection]]
  rw [partialDeriv_sum Finset.univ _
        (fun a _ => DifferentiableAt.fun_sum (fun b _ => hsummand_diff a b))]
  rw [deTurckVFFirstOrderCorrectionDeriv0, deTurckVFFirstOrderCorrectionDeriv1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [partialDeriv_sum Finset.univ _ (fun b _ => hsummand_diff a b)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact partialDeriv_deTurckVFFirstOrderCorrection_cell (I := I) g₀ g_bg α h m k a b hy

def order0Part (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : RicciLinearization.Variation.ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y) +
  (∑ k : Fin (Module.finrank ℝ E),
      h k j y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y) +
  (∑ k : Fin (Module.finrank ℝ E),
      h i k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
        deTurckVFFirstOrderCorrectionDeriv0 (I := I) g₀ g_bg α h i k y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
        deTurckVFFirstOrderCorrectionDeriv0 (I := I) g₀ g_bg α h j k y)

def order1Part (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : RicciLinearization.Variation.ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h i j) y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
        deTurckVFFirstOrderCorrectionDeriv1 (I := I) g₀ g_bg α h i k y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
        deTurckVFFirstOrderCorrectionDeriv1 (I := I) g₀ g_bg α h j k y)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieDerivFirstOrderRemainder_eq_order0_add_order1
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M) (h : RicciLinearization.Variation.ChartMetricPerturbation E)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    MetricFamily.lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y
    = order0Part (I := I) g₀ g_bg α h i j y + order1Part (I := I) g₀ g_bg α h i j y := by
  classical
  rw [MetricFamily.lieDerivFirstOrderRemainder]
  have hA : (∑ k : Fin (Module.finrank ℝ E),
        ((PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
              MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y +
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h i j) y))
      = (∑ k : Fin (Module.finrank ℝ E),
          PrincipalSymbol.chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
          MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (h i j) y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hB : (∑ k : Fin (Module.finrank ℝ E),
        (h k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y' => MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y))
      = (∑ k : Fin (Module.finrank ℝ E),
          h k j y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y')
            y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            deTurckVFFirstOrderCorrectionDeriv0 (I := I) g₀ g_bg α h i k y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            deTurckVFFirstOrderCorrectionDeriv1 (I := I) g₀ g_bg α h i k y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [partialDeriv_deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h i k hy]
    ring
  have hC : (∑ k : Fin (Module.finrank ℝ E),
        (h i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (fun y' => MetricFamily.deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y))
      = (∑ k : Fin (Module.finrank ℝ E),
          h i k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y')
            y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            deTurckVFFirstOrderCorrectionDeriv0 (I := I) g₀ g_bg α h j k y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            deTurckVFFirstOrderCorrectionDeriv1 (I := I) g₀ g_bg α h j k y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [partialDeriv_deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h j k hy]
    ring
  rw [hA, hB, hC, order0Part, order1Part]
  ring

def christoffelFirstOrderCorrectionRaw (g₀ : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α k p y * f p q y *
          chartInvGramOnE (I := I) g₀ α q l y)) *
      chartChristoffelBracket (I := I) g₀ α i j l y

def chartLinearizedChristoffelPrincipalRaw (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α k l y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (f l j) y +
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (f l i) y -
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f i j) y)

def chartLinearizedDeTurckVFPrincipalRaw (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α a b y *
      chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y

def deTurckVFFirstOrderCorrectionRaw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * f p q y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      chartInvGramOnE (I := I) g₀ α a b y *
        christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y)

def deTurckVFDerivRaw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  chartLinearizedDeTurckVFPrincipalRaw (I := I) g₀ α f k y +
    deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y

def deTurckVFFirstOrderCorrectionDeriv1Raw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (m k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      chartInvGramOnE (I := I) g₀ α a b y *
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α a b l y))

def deTurckVFFirstOrderCorrectionDeriv0Raw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (m k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
              chartInvGramOnE (I := I) g₀ α q b y +
            chartInvGramOnE (I := I) g₀ α a p y * f p q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))) *
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * f p q y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a b) y *
        christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y +
      chartInvGramOnE (I := I) g₀ α a b y *
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * f p q y *
                    chartInvGramOnE (I := I) g₀ α q l y +
                  chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
              chartChristoffelBracket (I := I) g₀ α a b l y +
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                  chartInvGramOnE (I := I) g₀ α q l y)) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)))

def chartDeTurckCorrectionHessBlockRaw (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (d a b k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α k l y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b)) y +
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a)) y -
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b)) y)

def chartDeTurckCorrectionGramDerivBlockRaw (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (d a b k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y)

def chartDeTurckCorrectionPrincipalSymbolExprRaw (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlockRaw (I := I) g α f i a b k y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlockRaw (I := I) g α f j a b k y)

def chartDeTurckCorrectionFirstOrderRemainderRaw (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y) +
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlockRaw (I := I) g α f i a b k y))) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y) +
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlockRaw (I := I) g α f j a b k y)))

def order0PartRaw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y) +
  (∑ k : Fin (Module.finrank ℝ E),
      f k j y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y) +
  (∑ k : Fin (Module.finrank ℝ E),
      f i k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
        deTurckVFFirstOrderCorrectionDeriv0Raw (I := I) g₀ g_bg α f i k y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
        deTurckVFFirstOrderCorrectionDeriv0Raw (I := I) g₀ g_bg α f j k y)

def order1PartRaw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartLinearizedDeTurckVFPrincipalRaw (I := I) g₀ α f k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (f i j) y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
        deTurckVFFirstOrderCorrectionDeriv1Raw (I := I) g₀ g_bg α f i k y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
        deTurckVFFirstOrderCorrectionDeriv1Raw (I := I) g₀ g_bg α f j k y)

def lieDeTurckOrder1Raw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  chartDeTurckCorrectionFirstOrderRemainderRaw (I := I) g₀ α f i j y +
    order1PartRaw (I := I) g₀ g_bg α f i j y

def lieDeTurckSlopeExprRaw (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      (deTurckVFDerivRaw (I := I) g₀ g_bg α f k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y +
        DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (f i j) y)) +
  (∑ k : Fin (Module.finrank ℝ E),
      (f k j y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (deTurckVFDerivRaw (I := I) g₀ g_bg α f k) y)) +
  (∑ k : Fin (Module.finrank ℝ E),
      (f i k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (deTurckVFDerivRaw (I := I) g₀ g_bg α f k) y))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma christoffelFirstOrderCorrectionRaw_differentiableAt'
    (g₀ : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (a b k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target)
    (hf : ∀ p q : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (f p q) y₀) :
    DifferentiableAt ℝ
      (fun y => christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y) y₀ := by
  classical
  unfold christoffelFirstOrderCorrectionRaw
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum (fun l _ => ?_)
  refine DifferentiableAt.mul ?_ ?_
  · refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => ?_)
    refine DifferentiableAt.fun_sum (fun p _ => ?_)
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k p hy).mul
      (hf p q)).mul (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  · unfold chartChristoffelBracket
    exact ((differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α a l b hy).add
      (differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α b l a hy)).sub
      (differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α l a b hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_invGramCoeff_splitRaw
    (g₀ : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf : ∀ p q : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (f p q) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
      (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
          chartInvGramOnE (I := I) g₀ α q b y')) y
    = -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * f p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))
      + -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
          chartInvGramOnE (I := I) g₀ α q b y) := by
  classical
  have hdiff : ∀ q r : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => chartInvGramOnE (I := I) g₀ α a r y' * f r q y' *
        chartInvGramOnE (I := I) g₀ α q b y') y :=
    fun q r => ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a r hy).mul
      (hf r q)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  rw [show (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
          chartInvGramOnE (I := I) g₀ α q b y')) =
      (fun y' => (-1 : ℝ) * ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
          chartInvGramOnE (I := I) g₀ α q b y') from by funext y'; exact (neg_one_mul _).symm]
  rw [partialDeriv_const_mul (E := E) (-1 : ℝ) _
        (DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => hdiff q p)))]
  rw [partialDeriv_sum Finset.univ _ (fun q _ => DifferentiableAt.fun_sum (fun p _ => hdiff q p))]
  have hinner : ∀ q : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
          chartInvGramOnE (I := I) g₀ α q b y') y
      = ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * f p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y) := by
    intro q
    rw [partialDeriv_sum Finset.univ _ (fun p _ => hdiff q p)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [partialDeriv_mul (E := E) (fun y' => chartInvGramOnE (I := I) g₀ α a p y' * f p q y')
          (chartInvGramOnE (I := I) g₀ α q b)
          ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
            (hf p q))
          (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)]
    rw [partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a p) (f p q)
          (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy)
          (hf p q)]
    ring
  have hstep : ∑ q : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
          chartInvGramOnE (I := I) g₀ α q b y') y
      = ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * f p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y) :=
    Finset.sum_congr rfl (fun q _ => hinner q)
  rw [hstep]
  have hsplit : ∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
            chartInvGramOnE (I := I) g₀ α q b y +
          chartInvGramOnE (I := I) g₀ α a p y * f p q y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y)
      = (∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
              chartInvGramOnE (I := I) g₀ α q b y +
            chartInvGramOnE (I := I) g₀ α a p y * f p q y *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))
        + (∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
            chartInvGramOnE (I := I) g₀ α q b y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact add_right_comm _ _ _
  rw [hsplit, neg_one_mul, neg_add]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_christoffelFirstOrderCorrectionRaw_split
    (g₀ : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (m a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf : ∀ p q : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (f p q) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y') y
    = ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * f p q y *
                  chartInvGramOnE (I := I) g₀ α q l y +
                chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
            chartChristoffelBracket (I := I) g₀ α a b l y +
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y))
      + ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α a b l y) := by
  classical
  have hCdiff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => -(∑ q : Fin (Module.finrank ℝ E),
        ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
          chartInvGramOnE (I := I) g₀ α q l y')) y := by
    intro l
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k p hy).mul
      (hf p q)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  have hgBdiff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffelBracket (I := I) g₀ α a b l) y := by
    intro l
    unfold chartChristoffelBracket
    exact ((differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α a l b hy).add
      (differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α b l a hy)).sub
      (differentiableAt_partialDeriv_chartGramOnE (I := I) g₀ α l a b hy)
  rw [show (fun y' => christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y') =
      (fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') from by
        funext y'; rw [christoffelFirstOrderCorrectionRaw]]
  rw [partialDeriv_const_mul (E := E) (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
                chartInvGramOnE (I := I) g₀ α q l y')) *
            chartChristoffelBracket (I := I) g₀ α a b l y')
        (DifferentiableAt.fun_sum (fun l _ => (hCdiff l).mul (hgBdiff l)))]
  rw [partialDeriv_sum Finset.univ
        (fun l y' => (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y')
        (fun l _ => (hCdiff l).mul (hgBdiff l))]
  have hl : ∀ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' =>
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') y
      = ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * f p q y *
                  chartInvGramOnE (I := I) g₀ α q l y +
                chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                  DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
            chartChristoffelBracket (I := I) g₀ α a b l y +
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)
        + (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
              chartInvGramOnE (I := I) g₀ α q l y)) *
          chartChristoffelBracket (I := I) g₀ α a b l y := by
    intro l
    rw [partialDeriv_mul (E := E)
          (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q l y'))
          (chartChristoffelBracket (I := I) g₀ α a b l) (hCdiff l) (hgBdiff l)]
    rw [partialDeriv_invGramCoeff_splitRaw (I := I) g₀ α f m k l hy hf]
    ring
  have hstep : ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' =>
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') y
      = ∑ l : Fin (Module.finrank ℝ E),
        (((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * f p q y *
                    chartInvGramOnE (I := I) g₀ α q l y +
                  chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
              chartChristoffelBracket (I := I) g₀ α a b l y +
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                  chartInvGramOnE (I := I) g₀ α q l y)) *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)
          + (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α a b l y) :=
    Finset.sum_congr rfl (fun l _ => hl l)
  rw [hstep, Finset.sum_add_distrib, mul_add]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_deTurckVFFirstOrderCorrectionRaw_cell
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (m k a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf : ∀ p q : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (f p q) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' =>
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q b y')) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
        chartInvGramOnE (I := I) g₀ α a b y' *
          christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y') y
    = ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a p) y * f p q y *
                chartInvGramOnE (I := I) g₀ α q b y +
              chartInvGramOnE (I := I) g₀ α a p y * f p q y *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q b) y))) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y * f p q y *
              chartInvGramOnE (I := I) g₀ α q b y)) *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α a b) y *
          christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y +
        chartInvGramOnE (I := I) g₀ α a b y *
          ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                  (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α k p) y * f p q y *
                      chartInvGramOnE (I := I) g₀ α q l y +
                    chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₀ α q l) y))) *
                chartChristoffelBracket (I := I) g₀ α a b l y +
              (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g₀ α k p y * f p q y *
                    chartInvGramOnE (I := I) g₀ α q l y)) *
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartChristoffelBracket (I := I) g₀ α a b l) y)))
      + ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
              chartInvGramOnE (I := I) g₀ α q b y)) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y - ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y) +
        chartInvGramOnE (I := I) g₀ α a b y *
          ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α k p y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q) y *
                  chartInvGramOnE (I := I) g₀ α q l y)) *
              chartChristoffelBracket (I := I) g₀ α a b l y)) := by
  classical
  have hCdiff : DifferentiableAt ℝ (fun y' => -(∑ q : Fin (Module.finrank ℝ E),
      ∑ p : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
        chartInvGramOnE (I := I) g₀ α q b y')) y := by
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
    exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
      (hf p q)).mul
      (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  have hΓdiff : DifferentiableAt ℝ (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
      ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') y :=
    (MetricFamily.chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
      (MetricFamily.chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
  have hiGdiff : DifferentiableAt ℝ (chartInvGramOnE (I := I) g₀ α a b) y :=
    RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy
  have hcfocdiff : DifferentiableAt ℝ
      (fun y' => christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y') y :=
    christoffelFirstOrderCorrectionRaw_differentiableAt' (I := I) g₀ α f a b k hy hf
  rw [partialDeriv_add (E := E)
        (fun y' => (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q b y')) *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
            ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y'))
        (fun y' => chartInvGramOnE (I := I) g₀ α a b y' *
          christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y')
        (hCdiff.mul hΓdiff) (hiGdiff.mul hcfocdiff)]
  rw [partialDeriv_mul (E := E)
        (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
            chartInvGramOnE (I := I) g₀ α q b y'))
        (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
          ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') hCdiff hΓdiff]
  rw [partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a b)
        (fun y' => christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y') hiGdiff hcfocdiff]
  rw [partialDeriv_invGramCoeff_splitRaw (I := I) g₀ α f m a b hy hf]
  rw [partialDeriv_christoffelFirstOrderCorrectionRaw_split (I := I) g₀ α f m a b k hy hf]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_deTurckVFFirstOrderCorrectionRaw
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf : ∀ p q : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (f p q) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (fun y' => deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y') y
    = deTurckVFFirstOrderCorrectionDeriv0Raw (I := I) g₀ g_bg α f m k y +
      deTurckVFFirstOrderCorrectionDeriv1Raw (I := I) g₀ g_bg α f m k y := by
  classical
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' =>
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
              chartInvGramOnE (I := I) g₀ α q b y')) *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y') y := by
    intro a b
    refine DifferentiableAt.add (DifferentiableAt.mul ?_ ?_) ?_
    · refine DifferentiableAt.neg ?_
      refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
      exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
        (hf p q)).mul
        (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
    · exact (MetricFamily.chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
        (MetricFamily.chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
    · exact (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul
        (christoffelFirstOrderCorrectionRaw_differentiableAt' (I := I) g₀ α f a b k hy hf)
  rw [show (fun y' => deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y') =
      (fun y' => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a p y' * f p q y' *
                chartInvGramOnE (I := I) g₀ α q b y')) *
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α a b k y' -
              ChartBridge.Christoffel.chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            christoffelFirstOrderCorrectionRaw (I := I) g₀ α f a b k y')) from by
        funext y'; rw [deTurckVFFirstOrderCorrectionRaw]]
  rw [partialDeriv_sum Finset.univ _
        (fun a _ => DifferentiableAt.fun_sum (fun b _ => hsummand_diff a b))]
  rw [deTurckVFFirstOrderCorrectionDeriv0Raw, deTurckVFFirstOrderCorrectionDeriv1Raw]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [partialDeriv_sum Finset.univ _ (fun b _ => hsummand_diff a b)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  exact partialDeriv_deTurckVFFirstOrderCorrectionRaw_cell (I := I) g₀ g_bg α f m k a b hy hf

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLinearizedChristoffelPrincipalRaw_differentiableAt'
    (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (a b k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target)
    (hf1 : ∀ m p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q)) y₀) :
    DifferentiableAt ℝ
      (fun y => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y) y₀ := by
  classical
  unfold chartLinearizedChristoffelPrincipalRaw
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum (fun l _ => ?_)
  refine DifferentiableAt.mul
    (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g α k l hy) ?_
  exact ((hf1 a l b).add (hf1 b l a)).sub (hf1 l a b)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedChristoffelPrincipalRaw
    (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (a b j d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf1 : ∀ m p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q)) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b j y') y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b)) y +
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a)) y -
             DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b)) y)) := by
  classical
  set S : Fin (Module.finrank ℝ E) → E → ℝ := fun l y' =>
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y' +
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y' -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y' with hS
  have hS_diff : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (S l) y :=
    fun l => ((hf1 a l b).add (hf1 b l a)).sub (hf1 l a b)
  have hG_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α j l) y :=
    fun l => RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g α j l hy
  have hsummand_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartInvGramOnE (I := I) g α j l y' * S l y') y :=
    fun l => (hG_diff l).mul (hS_diff l)
  have hrewrite : (fun y' => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b j y') =
      fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α j l y' * S l y' := by
    funext y'
    rw [chartLinearizedChristoffelPrincipalRaw]
  rw [hrewrite]
  rw [partialDeriv_const_mul (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y' * S l y')
        (DifferentiableAt.fun_sum (fun l _ => hsummand_diff l))]
  congr 1
  rw [partialDeriv_sum Finset.univ
        (fun l y' => chartInvGramOnE (I := I) g α j l y' * S l y')
        (fun l _ => hsummand_diff l)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_mul (chartInvGramOnE (I := I) g α j l) (S l)
        (hG_diff l) (hS_diff l)]
  have hSderiv : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (S l) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b)) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b)) y := by
    rw [hS]
    rw [partialDeriv_sub (E := E)
          (fun y' => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y' +
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y')
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b)) ((hf1 a l b).add (hf1 b l a)) (hf1 l a b)]
    rw [partialDeriv_add (E := E)
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b)) (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a))
          (hf1 a l b) (hf1 b l a)]
  rw [hSderiv, hS]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLinearizedDeTurckVFPrincipalRaw_differentiableAt'
    (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target)
    (hf1 : ∀ m p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q)) y₀) :
    DifferentiableAt ℝ
      (fun y => chartLinearizedDeTurckVFPrincipalRaw (I := I) g α f k y) y₀ := by
  classical
  unfold chartLinearizedDeTurckVFPrincipalRaw
  refine DifferentiableAt.fun_sum (fun a _ => ?_)
  refine DifferentiableAt.fun_sum (fun b _ => ?_)
  exact (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g α a b hy).mul
    (chartLinearizedChristoffelPrincipalRaw_differentiableAt' (I := I) g α f a b k hy hf1)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedDeTurckVFPrincipalRaw
    (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (k d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf1 : ∀ m p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q)) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipalRaw (I := I) g α f k y') y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y +
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y')
              y) := by
  classical
  set Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ :=
    fun a b y' => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y' with hΓ
  have hΓ_diff : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (Γ a b) y :=
    fun a b =>
      chartLinearizedChristoffelPrincipalRaw_differentiableAt' (I := I) g α f a b k hy hf1
  have hG_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y :=
    fun a b => RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g α a b hy
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartInvGramOnE (I := I) g α a b y' * Γ a b y') y :=
    fun a b => (hG_diff a b).mul (hΓ_diff a b)
  have hrewrite :
      (fun y' => chartLinearizedDeTurckVFPrincipalRaw (I := I) g α f k y') =
        fun y' => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y' * Γ a b y' := by
    funext y'
    rw [chartLinearizedDeTurckVFPrincipalRaw]
  rw [hrewrite]
  rw [partialDeriv_sum Finset.univ
        (fun a y' => ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y' * Γ a b y')
        (fun a _ => DifferentiableAt.fun_sum (fun b _ => hsummand_diff a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [partialDeriv_sum Finset.univ
        (fun b y' => chartInvGramOnE (I := I) g α a b y' * Γ a b y')
        (fun b _ => hsummand_diff a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [partialDeriv_mul (chartInvGramOnE (I := I) g α a b) (Γ a b)
        (hG_diff a b) (hΓ_diff a b)]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedDeTurckVFPrincipalRaw_expanded
    (g : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (k d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf1 : ∀ m p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q)) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipalRaw (I := I) g α f k y') y =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y) +
      ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionGramDerivBlockRaw (I := I) g α f d a b k y) +
       (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlockRaw (I := I) g α f d a b k y)) := by
  classical
  rw [partialDeriv_chartLinearizedDeTurckVFPrincipalRaw (I := I) g α f k d hy hf1]
  rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y +
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y')
              y)) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y) +
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k y')
              y) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [partialDeriv_chartLinearizedChristoffelPrincipalRaw (I := I) g α f a b k d hy hf1,
    chartDeTurckCorrectionGramDerivBlockRaw, chartDeTurckCorrectionHessBlockRaw]
  rw [show ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y) +
            chartInvGramOnE (I := I) g α k l y *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b)) y +
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a)) y -
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b)) y))) =
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b) y +
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a) y -
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b) y)) +
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α k l y *
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (f l b)) y +
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) b (f l a)) y -
               DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (f a b)) y)) from by
    rw [Finset.sum_add_distrib, mul_add]]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieDeTurckSlopeExprRaw_eq_orderSplit
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hf : ∀ p q : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (f p q) y)
    (hf1 : ∀ m p q : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (f p q)) y) :
    lieDeTurckSlopeExprRaw (I := I) g₀ g_bg α f i j y =
      chartDeTurckCorrectionPrincipalSymbolExprRaw (I := I) g₀ α f i j y +
        lieDeTurckOrder1Raw (I := I) g₀ g_bg α f i j y +
        order0PartRaw (I := I) g₀ g_bg α f i j y := by
  classical
  have hPdiff : ∀ k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartLinearizedDeTurckVFPrincipalRaw (I := I) g₀ α f k y') y :=
    fun k =>
      chartLinearizedDeTurckVFPrincipalRaw_differentiableAt' (I := I) g₀ α f k hy hf1
  have hCdiff : ∀ k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y') y := by
    intro k
    unfold deTurckVFFirstOrderCorrectionRaw
    refine DifferentiableAt.fun_sum (fun a _ => ?_)
    refine DifferentiableAt.fun_sum (fun b _ => ?_)
    refine DifferentiableAt.add (DifferentiableAt.mul ?_ ?_) ?_
    · refine DifferentiableAt.neg ?_
      refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun p _ => ?_))
      exact ((RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
        (hf p q)).mul
        (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
    · exact (MetricFamily.chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
        (MetricFamily.chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
    · exact (RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul
        (christoffelFirstOrderCorrectionRaw_differentiableAt' (I := I) g₀ α f a b k hy hf)
  have hVFsplit : ∀ d k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (deTurckVFDerivRaw (I := I) g₀ g_bg α f k) y =
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g₀ α a b) y *
              chartLinearizedChristoffelPrincipalRaw (I := I) g₀ α f a b k y) +
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a b y *
                chartDeTurckCorrectionGramDerivBlockRaw (I := I) g₀ α f d a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a b y *
                chartDeTurckCorrectionHessBlockRaw (I := I) g₀ α f d a b k y)))
        + (deTurckVFFirstOrderCorrectionDeriv0Raw (I := I) g₀ g_bg α f d k y +
            deTurckVFFirstOrderCorrectionDeriv1Raw (I := I) g₀ g_bg α f d k y) := by
    intro d k
    have hfun : (deTurckVFDerivRaw (I := I) g₀ g_bg α f k) =
        (fun y' => chartLinearizedDeTurckVFPrincipalRaw (I := I) g₀ α f k y' +
          deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y') := by
      funext y'; rw [deTurckVFDerivRaw]
    rw [hfun]
    rw [partialDeriv_add (E := E)
          (fun y' => chartLinearizedDeTurckVFPrincipalRaw (I := I) g₀ α f k y')
          (fun y' => deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y')
          (hPdiff k) (hCdiff k)]
    rw [partialDeriv_chartLinearizedDeTurckVFPrincipalRaw_expanded
          (I := I) g₀ α f k d hy hf1]
    rw [partialDeriv_deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f d k hy hf]
  have hA : (∑ k : Fin (Module.finrank ℝ E),
        (deTurckVFDerivRaw (I := I) g₀ g_bg α f k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y +
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (f i j) y))
      = (∑ k : Fin (Module.finrank ℝ E),
          chartLinearizedDeTurckVFPrincipalRaw (I := I) g₀ α f k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
          deTurckVFFirstOrderCorrectionRaw (I := I) g₀ g_bg α f k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (f i j) y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [deTurckVFDerivRaw]
    ring
  have hB : (∑ k : Fin (Module.finrank ℝ E),
        (f k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (deTurckVFDerivRaw (I := I) g₀ g_bg α f k) y))
      = (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a b y *
                chartDeTurckCorrectionHessBlockRaw (I := I) g₀ α f i a b k y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g₀ α a b) y *
                  chartLinearizedChristoffelPrincipalRaw (I := I) g₀ α f a b k y) +
              (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α a b y *
                  chartDeTurckCorrectionGramDerivBlockRaw (I := I) g₀ α f i a b k y)))
        + (∑ k : Fin (Module.finrank ℝ E),
          f k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            deTurckVFFirstOrderCorrectionDeriv0Raw (I := I) g₀ g_bg α f i k y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α k j y *
            deTurckVFFirstOrderCorrectionDeriv1Raw (I := I) g₀ g_bg α f i k y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hVFsplit i k]
    ring
  have hC : (∑ k : Fin (Module.finrank ℝ E),
        (f i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (deTurckVFDerivRaw (I := I) g₀ g_bg α f k) y))
      = (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a b y *
                chartDeTurckCorrectionHessBlockRaw (I := I) g₀ α f j a b k y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g₀ α a b) y *
                  chartLinearizedChristoffelPrincipalRaw (I := I) g₀ α f a b k y) +
              (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α a b y *
                  chartDeTurckCorrectionGramDerivBlockRaw (I := I) g₀ α f j a b k y)))
        + (∑ k : Fin (Module.finrank ℝ E),
          f i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (fun y' => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I) g₀ g_bg α k y') y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            deTurckVFFirstOrderCorrectionDeriv0Raw (I := I) g₀ g_bg α f j k y)
        + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g₀ α i k y *
            deTurckVFFirstOrderCorrectionDeriv1Raw (I := I) g₀ g_bg α f j k y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hVFsplit j k]
    ring
  rw [lieDeTurckSlopeExprRaw, hA, hB, hC, chartDeTurckCorrectionPrincipalSymbolExprRaw,
    lieDeTurckOrder1Raw, chartDeTurckCorrectionFirstOrderRemainderRaw, order1PartRaw, order0PartRaw]
  ring



end DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.LieDerivative
end
