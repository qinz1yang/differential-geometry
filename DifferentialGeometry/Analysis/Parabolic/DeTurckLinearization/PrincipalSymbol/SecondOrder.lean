module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Symbol.SecondOrderPart
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.Christoffel

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol



open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def chartLinearizedDeTurckVFPrincipal (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α a b y *
      chartLinearizedChristoffelPrincipal (I := I) g α h a b k y

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartLinearizedDeTurckVFPrincipal_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α h k y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b y *
          chartLinearizedChristoffelPrincipal (I := I) g α h a b k y := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedDeTurckVFPrincipal_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α
      (0 : ChartMetricPerturbation E) k y = 0 := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def]
  calc
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b y *
          chartLinearizedChristoffelPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) a b k y
        = ∑ _a : Fin (Module.finrank ℝ E), ∑ _b : Fin (Module.finrank ℝ E),
            (0 : ℝ) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [chartLinearizedChristoffelPrincipal_zero, mul_zero]
    _ = 0 := by simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedDeTurckVFPrincipal_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y =
      chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y +
        chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def, chartLinearizedDeTurckVFPrincipal_def,
    chartLinearizedDeTurckVFPrincipal_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [chartLinearizedChristoffelPrincipal_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedDeTurckVFPrincipal_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y =
      c • chartLinearizedDeTurckVFPrincipal (I := I) g α h k y := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def, chartLinearizedDeTurckVFPrincipal_def,
    smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [chartLinearizedChristoffelPrincipal_smul, smul_eq_mul]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedDeTurckVFPrincipal_contDiffOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k)
      (interior (extChartAt I α).target) := by
  classical
  have hrewrite : chartLinearizedDeTurckVFPrincipal (I := I) g α h k =
      fun y : E =>
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y := by
    funext y
    rw [chartLinearizedDeTurckVFPrincipal_def]
  rw [hrewrite]
  refine ContDiffOn.sum (fun a _ => ?_)
  refine ContDiffOn.sum (fun b _ => ?_)
  refine ContDiffOn.mul ?_ ?_
  · exact (chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset
  · exact (chartLinearizedChristoffelPrincipal_contDiffOn (I := I) g α h a b k).mono
      interior_subset

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedDeTurckVFPrincipal_differentiableOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) :
    DifferentiableOn ℝ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k)
      (interior (extChartAt I α).target) :=
  (chartLinearizedDeTurckVFPrincipal_contDiffOn_interior (I := I) g α h k).differentiableOn
    (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedDeTurckVFPrincipal_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k) y := by
  have hcd : ContDiffOn ℝ ∞ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k)
      (interior (extChartAt I α).target) :=
    chartLinearizedDeTurckVFPrincipal_contDiffOn_interior (I := I) g α h k
  exact (hcd.differentiableOn (by simp)).differentiableAt
    (isOpen_interior.mem_nhds hy)



end DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol

end

end

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol



open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Differentiability

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartLinearizedDeTurckVFPrincipal_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
  have hcd : ContDiffOn ℝ ∞
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y')
      (interior (extChartAt I α).target) :=
    chartLinearizedDeTurckVFPrincipal_contDiffOn_interior (I := I) g α h k
  have hat : ContDiffAt ℝ ∞
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

end Differentiability

def chartDeTurckCorrectionSecondOrderPart (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) +
  (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckCorrectionSecondOrderPart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α h i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
              (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) +
      (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
              (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) :=
  rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedDeTurckVFPrincipal
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y +
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y')
              y) := by
  classical
  set Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ :=
    fun a b y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y' with hΓ
  have hΓ_diff : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (Γ a b) y :=
    fun a b => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Symbol.chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h a b k hy
  have hG_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y :=
    fun a b => DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Symbol.chartInvGramOnE_differentiableAt_interior (I := I) g α a b hy
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartInvGramOnE (I := I) g α a b y' * Γ a b y') y :=
    fun a b => (hG_diff a b).mul (hΓ_diff a b)
  have hrewrite :
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') =
        fun y' => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y' * Γ a b y' := by
    funext y'
    rw [chartLinearizedDeTurckVFPrincipal_def]
  rw [hrewrite]
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ
        (fun a y' => ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y' * Γ a b y')
        (fun a _ => DifferentiableAt.fun_sum (fun b _ => hsummand_diff a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Calculus.PartialDerivative.partialDeriv_sum Finset.univ
        (fun b y' => chartInvGramOnE (I := I) g α a b y' * Γ a b y')
        (fun b _ => hsummand_diff a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Calculus.PartialDerivative.partialDeriv_mul (chartInvGramOnE (I := I) g α a b) (Γ a b)
        (hG_diff a b) (hΓ_diff a b)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionSecondOrderPart_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α
      (0 : ChartMetricPerturbation E) i j y = 0 := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def]
  have hpd : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
          (0 : ChartMetricPerturbation E) k y') y = 0 := by
    intro d k
    have heq : (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
        (0 : ChartMetricPerturbation E) k y') = fun _ : E => (0 : ℝ) := by
      funext y'; rw [chartLinearizedDeTurckVFPrincipal_zero]
    rw [heq, Calculus.PartialDerivative.partialDeriv_const]
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) k y') y) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hpd i k, mul_zero]
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) k y') y) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hpd j k, mul_zero]
  rw [hsum1, hsum2, add_zero]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckCorrectionSecondOrderPart_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α (h₁ + h₂) i j y =
      chartDeTurckCorrectionSecondOrderPart (I := I) g α h₁ i j y +
        chartDeTurckCorrectionSecondOrderPart (I := I) g α h₂ i j y := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def, chartDeTurckCorrectionSecondOrderPart_def,
    chartDeTurckCorrectionSecondOrderPart_def]
  have hadd : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y')
          y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y') y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y') y := by
    intro d k
    have heq : (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
          (h₁ + h₂) k y') =
        fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y' +
          chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y' := by
      funext y'; rw [chartLinearizedDeTurckVFPrincipal_add]
    rw [heq, Calculus.PartialDerivative.partialDeriv_add (E := E)
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y')
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y')
          (chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g α h₁ k hy)
          (chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g α h₂ k hy)]
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y')
            y) =
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y') y) +
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y') y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hadd i k]; ring
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y')
            y) =
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y') y) +
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y') y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hadd j k]; ring
  rw [hsum1, hsum2]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckCorrectionSecondOrderPart_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α (c • h) i j y =
      c • chartDeTurckCorrectionSecondOrderPart (I := I) g α h i j y := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def, chartDeTurckCorrectionSecondOrderPart_def,
    smul_eq_mul]
  have hsmul : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y') y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
    intro d k
    have heq : (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
          (c • h) k y') =
        fun y' => c • chartLinearizedDeTurckVFPrincipal (I := I) g α h k y' := by
      funext y'; rw [chartLinearizedDeTurckVFPrincipal_smul]
    rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul (E := E) c
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y')
          (chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g α h k hy),
      smul_eq_mul]
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y')
            y) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsmul i k]; ring
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y')
            y) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsmul j k]; ring
  rw [hsum1, hsum2]
  ring



end DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol
