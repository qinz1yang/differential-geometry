module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.LinearMapComposition

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] in
theorem chartPushedRaw_sq_eq_compositionSq
    (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u y) ^ 2 =
      (u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
    (I := I) (M := M) α u hy]

omit [IsManifold I ∞ M] in
theorem fderiv_chartPushedRaw_sq_le_compFderivSq
    [I.Boundaryless]
    (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ‖fderiv ℝ
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u) y‖
      ^ 2 ≤
      ‖((toEuclidean (E := E)).symm : EuclN ≃L[ℝ] E).toContinuousLinearMap‖
          ^ 2 *
      ‖fderiv ℝ (u ∘ (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
  classical
  set L : EuclN ≃L[ℝ] E := (toEuclidean (E := E)).symm with hL_def
  set f : E → ℝ := u ∘ (extChartAt I α).symm with hf_def
  have h_open : IsOpen (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have h_nhds_y : DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α ∈ nhds y := h_open.mem_nhds hy
  have h_eventuallyEq :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u =ᶠ[nhds y]
        (f ∘ (L : EuclN → E)) := by
    filter_upwards [h_nhds_y] with z hz
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α u hz]
    rfl
  have h_fderiv_eq :
      fderiv ℝ
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u) y =
        fderiv ℝ (f ∘ (L : EuclN → E)) y :=
    Filter.EventuallyEq.fderiv_eq h_eventuallyEq
  rw [h_fderiv_eq]
  have hcomp := norm_iteratedFDeriv_comp_continuousLinearEquiv_le L f 1 y
  rw [norm_iteratedFDeriv_one, pow_one] at hcomp
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
  have hsq' : ‖fderiv ℝ (f ∘ (L : EuclN → E)) y‖ ^ 2 ≤
      ‖(L : EuclN →L[ℝ] E)‖ ^ 2 * ‖fderiv ℝ f (L y)‖ ^ 2 := by
    calc
      ‖fderiv ℝ (f ∘ (L : EuclN → E)) y‖ ^ 2 ≤
          (‖iteratedFDeriv ℝ 1 f (L y)‖ * ‖(L : EuclN →L[ℝ] E)‖) ^ 2 := hsq
      _ = ‖(L : EuclN →L[ℝ] E)‖ ^ 2 * ‖fderiv ℝ f (L y)‖ ^ 2 := by
        rw [norm_iteratedFDeriv_one]
        ring
  simpa only [hf_def, hL_def] using hsq'

omit [IsManifold I ∞ M] in
theorem iteratedFDeriv_two_chartPushedRaw_sq_le_compIterSq
    [I.Boundaryless]
    (α : M) (u : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ‖iteratedFDeriv ℝ 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u) y‖
      ^ 2 ≤
      ‖((toEuclidean (E := E)).symm : EuclN ≃L[ℝ] E).toContinuousLinearMap‖
          ^ 4 *
      ‖iteratedFDeriv ℝ 2 (u ∘ (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
  classical
  set L : EuclN ≃L[ℝ] E := (toEuclidean (E := E)).symm with hL_def
  set f : E → ℝ := u ∘ (extChartAt I α).symm with hf_def
  have h_open_target : IsOpen
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have h_nhds_y : DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α ∈ nhds y := h_open_target.mem_nhds hy
  have h_eventuallyEq :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u =ᶠ[nhds y]
        (f ∘ (L : EuclN → E)) := by
    filter_upwards [h_nhds_y] with z hz
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α u hz]
    rfl
  have h_iter_eq :
      iteratedFDeriv ℝ 2
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α u) y =
        iteratedFDeriv ℝ 2 (f ∘ (L : EuclN → E)) y :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ h_eventuallyEq 2).eq_of_nhds
  rw [h_iter_eq]
  have hcomp := norm_iteratedFDeriv_comp_continuousLinearEquiv_le L f 2 y
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcomp 2
  have hsq' : ‖iteratedFDeriv ℝ 2 (f ∘ (L : EuclN → E)) y‖ ^ 2 ≤
      ‖(L : EuclN →L[ℝ] E)‖ ^ 4 * ‖iteratedFDeriv ℝ 2 f (L y)‖ ^ 2 := by
    calc
      ‖iteratedFDeriv ℝ 2 (f ∘ (L : EuclN → E)) y‖ ^ 2 ≤
          (‖iteratedFDeriv ℝ 2 f (L y)‖ * ‖(L : EuclN →L[ℝ] E)‖ ^ 2) ^ 2 := hsq
      _ = ‖(L : EuclN →L[ℝ] E)‖ ^ 4 * ‖iteratedFDeriv ℝ 2 f (L y)‖ ^ 2 := by ring
  simpa only [hf_def, hL_def] using hsq'

end Elliptic
end Analysis
end DifferentialGeometry

end
