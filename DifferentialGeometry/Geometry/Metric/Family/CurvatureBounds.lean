module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciNorm
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

theorem rm04_compContinuousLinearMap_isAlgCurvForm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (x : M)
    (ι : V x ≃L[ℝ] TangentSpace I x) :
    IsAlgCurvForm (fun a b c d =>
      (S.base.rm04 t x).compContinuousLinearMap
        (fun _ => ι.toContinuousLinearMap) ![a, b, c, d]) := by
  have hT := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) x)
  change IsAlgCurvForm (fun a b c d => S.base.rm04 t x ![a, b, c, d]) at hT
  exact hT.compContinuousLinearMap ι.toContinuousLinearMap

end Pullback

section Solution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [BoundarylessManifold I M] [T2Space M]

theorem ric_quad_le_of_solution
    {alpha omega : ℝ} {hαω : alpha < omega}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen alpha omega hαω)}
    {Rm04 : ℝ → Tensor04Section (I := I) (M := M)}
    (hRm : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (Rm04 t))
    {K' : ℝ}
    (hbound : ∀ t : ℝ, ∀ x : M, alpha ≤ t → t < omega →
      normSq0S (I := I) (S.base.metric t) x 4 ((Rm04 t) x) ≤ K') :
    ∀ t ∈ Set.Ico alpha omega, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (I := I) (S.base.metric t) x v v|
        ≤ ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K') * (S.base.metric t).inner x v v := by
  intro t ht x v
  have h := abs_ricci_le_of_normSq_rm_le (I := I) (S.base.metric t) x (Rm04 t) (hRm t ht)
    (hbound t x ht.1 ht.2) v
  rwa [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at h

end Solution

end DifferentialGeometry.RicciFlow

end
