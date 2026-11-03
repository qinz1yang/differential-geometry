module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGramContinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local instance ChartGramContinuity.instIsManifoldRealOfNatWithTopENat_differentialGeometry : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

theorem tensor0SFamilyContinuousOnSet.continuousOn_chartGram
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => chartGramMatrix (g q.1) α q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  let A : ℝ → (x : M) → Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) 2 x := fun t x => metricTensorField (g t) x
  have hA : tensor0SFamilyContinuousOnSet 2 J A := hg
  have h := DifferentialGeometry.Geometry.continuousOn_chartGramMatrix_of_tensor0SFamily
    (I := I) (M := M) (A := A) hA α i j
  refine h.congr ?_
  intro q _
  simp only [A, metricTensorField_apply, chartGramMatrix_apply]
  congr 1

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.SolutionOn

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

local instance ChartGramContinuity.instIsManifoldRealOfNatWithTopENat : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace M] in
theorem continuousOn_chartGram (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M => chartGramMatrix (S.family.metric q.1) α q.2 i j)
      (D.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
  hS.smoothMetric.metricTensor_cont.continuousOn_chartGram α i j

end DifferentialGeometry.RicciFlow.SolutionOn
