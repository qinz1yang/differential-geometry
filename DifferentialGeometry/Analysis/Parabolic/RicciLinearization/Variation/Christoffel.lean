module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

namespace ChartMetricPerturbation

instance : Add (ChartMetricPerturbation E) :=
  ⟨fun h₁ h₂ =>
    { toFun := fun i j y => h₁ i j y + h₂ i j y
      symmetric := fun i j y => by
        simp only [ChartMetricPerturbation.symmetric h₁ i j y, ChartMetricPerturbation.symmetric h₂ i j y]
      contDiff := fun i j => (h₁.contDiff i j).add (h₂.contDiff i j) }⟩

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] in
@[simp] protected lemma add_apply (h₁ h₂ : ChartMetricPerturbation E)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (h₁ + h₂) i j y = h₁ i j y + h₂ i j y := rfl

instance : SMul ℝ (ChartMetricPerturbation E) :=
  ⟨fun c h =>
    { toFun := fun i j y => c • h i j y
      symmetric := fun i j y => by
        simp only [ChartMetricPerturbation.symmetric h i j y]
      contDiff := fun i j => (h.contDiff i j).const_smul c }⟩

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] in
@[simp] protected lemma smul_apply (c : ℝ) (h : ChartMetricPerturbation E)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (c • h) i j y = c • h i j y := rfl

end ChartMetricPerturbation

def chartLinearizedChristoffelPrincipal (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α k l y *
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
       DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartLinearizedChristoffelPrincipal_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedChristoffelPrincipal (I := I) g α h i j k y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedChristoffelPrincipal_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedChristoffelPrincipal (I := I) g α h i j k y =
      chartLinearizedChristoffelPrincipal (I := I) g α h j i k y := by
  classical
  rw [chartLinearizedChristoffelPrincipal_def, chartLinearizedChristoffelPrincipal_def]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  congr 1
  rw [show DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h j i) y from by rw [h.symm_fun i j]]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartLinearizedChristoffelPrincipal_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedChristoffelPrincipal (I := I) g α
      (0 : ChartMetricPerturbation E) i j k y = 0 := by
  classical
  rw [chartLinearizedChristoffelPrincipal_def]
  have hzero : ∀ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α k l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((0 : ChartMetricPerturbation E) l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((0 : ChartMetricPerturbation E) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((0 : ChartMetricPerturbation E) i j) y) = 0 := by
    intro l
    have hlj : ((0 : ChartMetricPerturbation E) l j) = fun _ : E => (0 : ℝ) := rfl
    have hli : ((0 : ChartMetricPerturbation E) l i) = fun _ : E => (0 : ℝ) := rfl
    have hij : ((0 : ChartMetricPerturbation E) i j) = fun _ : E => (0 : ℝ) := rfl
    rw [hlj, hli, hij, Calculus.PartialDerivative.partialDeriv_const, Calculus.PartialDerivative.partialDeriv_const, Calculus.PartialDerivative.partialDeriv_const]
    ring
  rw [Finset.sum_congr rfl (fun l _ => hzero l), Finset.sum_const_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedChristoffelPrincipal_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) i j k y =
      chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j k y +
        chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j k y := by
  classical
  rw [chartLinearizedChristoffelPrincipal_def, chartLinearizedChristoffelPrincipal_def,
    chartLinearizedChristoffelPrincipal_def]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hi : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l j) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₁ l j) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h₂ l j) y := by
    have heq : ((h₁ + h₂) l j) = fun y => h₁ l j y + h₂ l j y := rfl
    rw [heq, Calculus.PartialDerivative.partialDeriv_add _ _ (h₁.differentiableAt l j y) (h₂.differentiableAt l j y)]
  have hj : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((h₁ + h₂) l i) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h₁ l i) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h₂ l i) y := by
    have heq : ((h₁ + h₂) l i) = fun y => h₁ l i y + h₂ l i y := rfl
    rw [heq, Calculus.PartialDerivative.partialDeriv_add _ _ (h₁.differentiableAt l i y) (h₂.differentiableAt l i y)]
  have hl : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i j) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₁ i j) y + DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h₂ i j) y := by
    have heq : ((h₁ + h₂) i j) = fun y => h₁ i j y + h₂ i j y := rfl
    rw [heq, Calculus.PartialDerivative.partialDeriv_add _ _ (h₁.differentiableAt i j y) (h₂.differentiableAt i j y)]
  rw [hi, hj, hl]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedChristoffelPrincipal_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedChristoffelPrincipal (I := I) g α (c • h) i j k y =
      c • chartLinearizedChristoffelPrincipal (I := I) g α h i j k y := by
  classical
  rw [chartLinearizedChristoffelPrincipal_def, chartLinearizedChristoffelPrincipal_def,
    smul_eq_mul]
  have hsummand : ∀ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α k l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((c • h) l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i j) y) =
      c * (chartInvGramOnE (I := I) g α k l y *
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
         DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y)) := by
    intro l
    have hi : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i ((c • h) l j) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y := by
      have heq : ((c • h) l j) = fun y => c • h l j y := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul c _ (h.differentiableAt l j y), smul_eq_mul]
    have hj : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j ((c • h) l i) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y := by
      have heq : ((c • h) l i) = fun y => c • h l i y := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul c _ (h.differentiableAt l i y), smul_eq_mul]
    have hl : DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l ((c • h) i j) y =
        c * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y := by
      have heq : ((c • h) i j) = fun y => c • h i j y := rfl
      rw [heq, Calculus.PartialDerivative.partialDeriv_const_smul c _ (h.differentiableAt i j y), smul_eq_mul]
    rw [hi, hj, hl]
    ring
  rw [Finset.sum_congr rfl (fun l _ => hsummand l), ← Finset.mul_sum]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_contDiff_of_contDiff
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u) := by
  have hfderiv : ContDiff ℝ ∞ (fderiv ℝ u) :=
    hu.fderiv_right (by rw [ENat.coe_top_add_one])
  unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
  exact hfderiv.clm_apply contDiff_const

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_perturbation_contDiff
    (h : ChartMetricPerturbation E) (i a b : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h a b)) :=
  partialDeriv_contDiff_of_contDiff (h.contDiff a b) i

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedChristoffelPrincipal_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y => chartLinearizedChristoffelPrincipal (I := I) g α h i j k y)
      (extChartAt I α).target := by
  classical
  have hsummand : ∀ l : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun y => chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y))
        (extChartAt I α).target := by
    intro l
    have hG : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α k l)
        (extChartAt I α).target :=
      chartInvGramOnE_contDiffOn (I := I) g α k l
    have hdi : ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j))
        (extChartAt I α).target :=
      (partialDeriv_perturbation_contDiff h i l j).contDiffOn
    have hdj : ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i))
        (extChartAt I α).target :=
      (partialDeriv_perturbation_contDiff h j l i).contDiffOn
    have hdl : ContDiffOn ℝ ∞ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j))
        (extChartAt I α).target :=
      (partialDeriv_perturbation_contDiff h l i j).contDiffOn
    exact hG.mul ((hdi.add hdj).sub hdl)
  have hsum : ContDiffOn ℝ ∞
      (fun y => ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y))
      (extChartAt I α).target :=
    ContDiffOn.sum (fun l _ => hsummand l)
  have hresult : ContDiffOn ℝ ∞
      (fun y => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (h l j) y +
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (h l i) y -
           DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (h i j) y))
      (extChartAt I α).target :=
    contDiffOn_const.mul hsum
  refine hresult.congr (fun y _ => ?_)
  rw [chartLinearizedChristoffelPrincipal_def]



end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation
