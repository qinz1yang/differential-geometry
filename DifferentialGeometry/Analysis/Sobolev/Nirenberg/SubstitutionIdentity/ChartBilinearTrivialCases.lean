module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.ChartBilinearDischarge.SubstitutionIBPExpand
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmoothChartBilinear

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionChartBilinearTrivialCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeIBPExpand
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private lemma principalTerm_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    principalTermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  simp only [principalTermChartBilinear, DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma cross_1_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cross1TermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  simp only [cross1TermChartBilinear, DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma cross_2_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cross2TermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  simp only [cross2TermChartBilinear, DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma cross_3_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cross3TermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  simp only [cross3TermChartBilinear, DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma c_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cTermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  simp only [cTermChartBilinear, nirenbergTestFunction_zero_h, Pi.zero_apply,
    mul_zero, integral_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma f_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    fTermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  simp only [fTermChartBilinear, nirenbergTestFunction_zero_h, Pi.zero_apply,
    mul_zero, integral_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartBilinear_substitution_identity_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k 0 =
    chartBilinearRHS (I := I) (M := M) D K_0 η k 0 := by
  unfold chartBilinearLHS chartBilinearRHS
  rw [principalTerm_chartBilinear_zero_h, cross_1_term_chartBilinear_zero_h,
    cross_2_term_chartBilinear_zero_h, cross_3_term_chartBilinear_zero_h,
    f_term_chartBilinear_zero_h, c_term_chartBilinear_zero_h]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartBilinear_substitution_identity_K_0_empty
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_empty : K_0 = ∅)
    (η : EuclN → ℝ)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k h =
    chartBilinearRHS (I := I) (M := M) D K_0 η k h := by
  have hη_zero : η = 0 := by
    funext x
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hx' := hη_support_in_K_0 hx
    rw [hK_0_empty] at hx'
    exact hx'
  rw [hη_zero]
  unfold chartBilinearLHS chartBilinearRHS
  unfold principalTermChartBilinear cross1TermChartBilinear
    cross2TermChartBilinear cross3TermChartBilinear
    cTermChartBilinear fTermChartBilinear
  rw [hK_0_empty]
  simp only [Measure.restrict_empty, integral_zero_measure, Finset.sum_const,
    Finset.card_univ, smul_zero, zero_add]
  have h_cthick_empty : Metric.cthickening |h| (∅ : Set EuclN) = ∅ :=
    Metric.cthickening_empty |h|
  rw [h_cthick_empty]
  simp [Measure.restrict_empty, integral_zero_measure]

omit [NeZero (Module.finrank ℝ E)] in
theorem chart_bilinear_substitution_identity_of_nonzero_nonempty
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) {h : ℝ}
    (h_substitution_identity_holds :
      h ≠ 0 → K_0 ≠ ∅ →
      chartBilinearLHS (I := I) (M := M) D K_0 η k h =
      chartBilinearRHS (I := I) (M := M) D K_0 η k h) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k h =
    chartBilinearRHS (I := I) (M := M) D K_0 η k h := by
  classical
  by_cases hh : h = 0
  · rw [hh]
    exact chartBilinear_substitution_identity_zero_h (I := I) (M := M)
      D K_0 η k
  · by_cases hK_0_empty : K_0 = ∅
    · exact chartBilinear_substitution_identity_K_0_empty (I := I) (M := M)
        D hK_0_empty η hη_support_in_K_0 k h
    · exact h_substitution_identity_holds hh hK_0_empty

end SubstitutionChartBilinearTrivialCases
end Sobolev
end Analysis
end DifferentialGeometry
