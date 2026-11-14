module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.HolderNorm
public import DifferentialGeometry.Analysis.Sobolev.Tensor.MetricDifference
public import DifferentialGeometry.Analysis.Calculus.HolderInterpolation

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff NNReal ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Calculus

open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

local instance iterFDerivTargetNormedAddCommGroup (m : ℕ) :
    NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclN) ℝ) :=
  ContinuousMultilinearMap.normedAddCommGroup

private local instance iterFDerivTargetNormedSpace (m : ℕ) :
    NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclN) ℝ) :=
  ContinuousMultilinearMap.normedSpace

omit [BoundarylessManifold I M] in
theorem metricDifference_c2_holder_half_uniform_bound
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ Cα : ℝ≥0,
      ∀ (α : M) (k : ι) (Jdx : Fin 2 → Fin (Module.finrank ℝ E)),
          (∀ j : ℕ, j ≤ 2 → ∀ y : EuclN,
            ‖iteratedFDeriv ℝ j
              (tensorChartComp (I := I) (M := M) gBase 0 2
                (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
                α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx) y‖ ≤ C₀) ∧
          HolderWith Cα (1 / 2 : ℝ≥0)
            (iteratedFDeriv ℝ 2
              (tensorChartComp (I := I) (M := M) gBase 0 2
                (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
                α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx)) := by
  classical
  obtain ⟨Cjet, hCjet, hjet⟩ :=
    DifferentialGeometry.Analysis.Sobolev.metricDifference_chart_derivative_uniform_bound
      (I := I) (M := M) gBase gSeq B hbdd
  let Cα : ℝ≥0 := max (2 * ⟨Cjet, hCjet⟩) ⟨Cjet, hCjet⟩
  refine ⟨Cjet, hCjet, Cα, ?_⟩
  intro α k Jdx
  let u : EuclN → ℝ :=
    tensorChartComp (I := I) (M := M) gBase 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
      α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    dsimp only [u]
    exact tensorChartComp_contDiff (I := I) (M := M) gBase 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
      α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx
  have hu3 : ContDiff ℝ (2 + 1) u := hu.of_le (by simp)
  have hholder :=
    DifferentialGeometry.Analysis.Calculus.holderWith_iteratedFDeriv_of_norm_le
      (m := 2) hu3 (C := ⟨Cjet, hCjet⟩) (M := ⟨Cjet, hCjet⟩)
      (α := (1 / 2 : ℝ≥0))
      (fun y => by
        change ‖iteratedFDeriv ℝ 3 u y‖ ≤ Cjet
        simpa only [u] using hjet α k Jdx 3 (by omega) y)
      (fun y => by
        change ‖iteratedFDeriv ℝ 2 u y‖ ≤ Cjet
        simpa only [u] using hjet α k Jdx 2 (by omega) y)
      (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro j hj y
    simpa only [u] using hjet α k Jdx j (hj.trans (by omega)) y
  · simpa only [Cα, u] using hholder

end DifferentialGeometry.Analysis.Calculus
