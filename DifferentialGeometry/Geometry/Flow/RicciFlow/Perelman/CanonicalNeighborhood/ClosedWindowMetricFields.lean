module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowTimeJets

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Multilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem metricTensor_contDiffOn_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (x : M) :
    ContDiffOn ℝ ∞ (fun t => metricTensorField (S.base.metric t) x) (Icc c b) :=
  metricTensorField_contDiffOn_time S.base.metric (Icc c b)
    (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hslab hreg) x

theorem exists_closedWindow_metric_time_fields
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ∃ B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2,
      (∀ t, B 0 t = metricTensorField (S.base.metric t)) ∧
      ∀ q t, t ∈ Icc c b → ∀ x,
        B q t x = iteratedDerivWithin q
          (fun s => metricTensorField (S.base.metric s) x) (Icc c b) t ∧
        HasDerivWithinAt (fun s => B q s x) (B (q + 1) t x) (Icc c b) t :=
  Geometry.Metric.exists_time_derivative_fields
    (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hslab hreg) hcb

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
