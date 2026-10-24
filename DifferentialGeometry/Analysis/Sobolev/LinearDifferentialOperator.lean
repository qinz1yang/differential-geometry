import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Defs
import DifferentialGeometry.Analysis.Sobolev.Chart.Defs
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure SmoothLinearDifferentialOperator (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (F : Type*) (m : ℕ) where
  g : SmoothRiemannianMetric I M
  r : ℕ
  s : ℕ
  r' : ℕ
  s' : ℕ
  order : ℕ
  order_le : order ≤ m
  toFun : SmoothCcTensor g r s → SmoothCcTensor g r' s'
  chart_expansion : ∀ (α : M)
      (Idx : Fin r' → Fin (Module.finrank ℝ E))
      (Jdx : Fin s' → Fin (Module.finrank ℝ E)),
    ∃ (C2 : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
      (C1 : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) →
        Fin (Module.finrank ℝ E) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
      (C0 : (Fin r → Fin (Module.finrank ℝ E)) →
        (Fin s → Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ I' J' k l, ContDiffOn ℝ ∞ (C2 I' J' k l)
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J' k, ContDiffOn ℝ ∞ (C1 I' J' k)
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (C0 I' J')
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T : SmoothCcTensor g r s)
        (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        y ∈ chartTargetEuclid (I := I) (M := M) α →
        chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r' s' (toFun T) α Idx Jdx) y =
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              C2 I' J' k l y *
                euclidPartial (E := E) l
                  (euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s T α I' J'))) y) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              C1 I' J' k y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α I' J')) y) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              C0 I' J' y *
                chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α I' J') y)

end DifferentialGeometry.Analysis.Sobolev

end
