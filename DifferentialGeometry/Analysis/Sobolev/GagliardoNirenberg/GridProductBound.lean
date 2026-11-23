module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.UniformClass
public import DifferentialGeometry.Geometry.Metric.Volume.UniformComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.Volume
open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def gridRSClassC
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (k : ℕ) : ℝ :=
  (k + 1) ^ 2 *
    (1 + ∑ m ∈ Finset.range (k + 1),
      gnClassC (E := E) (I := I) (M := M) gBase Λ m *
        gnClassC (E := E) (I := I) (M := M) gBase Λ m)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem gridRSClassC_nonneg
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (k : ℕ) :
    0 ≤ gridRSClassC (E := E) (I := I) (M := M) gBase Λ k := by
  unfold gridRSClassC
  apply mul_nonneg
  · positivity
  · exact add_nonneg zero_le_one (Finset.sum_nonneg (fun m _ =>
      mul_nonneg
        (gnClassC_nonneg (E := E) (I := I) (M := M) gBase Λ m)
        (gnClassC_nonneg (E := E) (I := I) (M := M) gBase Λ m)))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
private lemma gnGridCoeff_le
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ) (m : ℕ) :
    gnGridCoeff (I := I) (M := M) g m ≤
      gnClassC (E := E) (I := I) (M := M) gBase Λ m := by
  by_cases hm : 1 ≤ m
  · simpa only [gnGridCoeff, ite_eq_left hm, metricVolRadius] using
      (gnClassC_spec (I := I) (M := M) gBase g hEq m)
  · simpa only [gnGridCoeff, ite_eq_right hm] using
      (gnClassC_nonneg (E := E) (I := I) (M := M) gBase Λ m)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem grid_rs_const_le
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ}
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ) (k : ℕ) :
    gridRsConst (I := I) (M := M) g k ≤
      gridRSClassC (E := E) (I := I) (M := M) gBase Λ k := by
  unfold gridRsConst gridRSClassC
  apply mul_le_mul_of_nonneg_left
  · apply add_le_add (le_refl 1)
    apply Finset.sum_le_sum
    intro m hm
    have hcoeff := gnGridCoeff_le (I := I) (M := M) gBase g hEq m
    exact mul_le_mul hcoeff hcoeff
      (gnGridCoeff_nonneg (I := I) (M := M) g m)
      (gnClassC_nonneg (E := E) (I := I) (M := M) gBase Λ m)
  · positivity

end DifferentialGeometry.Analysis.Sobolev
