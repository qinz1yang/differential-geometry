import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates
import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Locality
import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.RawNorm

open DifferentialGeometry.Analysis.Elliptic

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensorChartComp_eq_zero_of_notMem_finset
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    {α : M} (hα : α ∉ chartAtlasPOUFinset (I := I) (M := M))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComp (I := I) (M := M) g r s S α Idx Jdx = (fun _ => (0 : ℝ)) := by
  exact DifferentialGeometry.Analysis.Sobolev.Tensor.tensorChartComp_eq_zero_of_notMem_chartAtlasPOU_finset
    (I := I) (M := M) g r s S hα Idx Jdx

private lemma wtwokTwoNorm_zero_rawTensorConnLap_eq_finset_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g 0
        (rawTensorConnLapSmooth (I := I) g r s T) =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 0 2
              (tensorChartComp (I := I) (M := M) g r s
                (rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α) := by
  simpa only [Nat.mul_zero] using
    DifferentialGeometry.Analysis.Sobolev.Tensor.wtwokTwoNorm_eq_finsum_chartAtlasPOU
      (I := I) (M := M) (r := r) (s := s) g 0
      (rawTensorConnLapSmooth (I := I) g r s T)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma wkpNorm_zero_eq_eLpNorm
    (u : EuclN → ℝ) (Ω : Set EuclN) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 0 2 u Ω =
      eLpNorm u 2 ((volume : Measure EuclN).restrict Ω) :=
  wkpNorm_zero (d := Module.finrank ℝ E) 2 u Ω

end Elliptic
end Analysis
end DifferentialGeometry

end
