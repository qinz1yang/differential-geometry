module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Geometry.Comparison.Splitting.ZeroFactorDistance

public section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold WithLp MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Metric.Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E H M F Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace Y] [NeZero (Module.finrank ℝ E)] {r : ℕ∞}

local notation "P" => Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ
local notation "IZ" => 𝓘(ℝ, P)

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem real_splittingFactor_geometry [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (ℝ × Y)) :
    letI := splittingFactorChartedSpace g hr hnorm e
    letI := splittingFactor_isManifold_one g hr hnorm e
    letI : RiemannianBundle
        (TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) :
          {x : M // (e x).fst = 0} → Type _) :=
      ⟨(inducedMetric g hr hnorm e).toRiemannianMetric⟩
    CompleteSpace {x : M // (e x).fst = 0} ∧
      ConnectedSpace {x : M // (e x).fst = 0} ∧
      IsRiemannianManifold 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ)
        {x : M // (e x).fst = 0} :=
  ⟨completeSpace_splittingFactor e, connectedSpace_splittingFactor e,
    Comparison.Splitting.zero_isRiemannianManifold_inducedMetric g hr hnorm e⟩

end DifferentialGeometry.Geometry.Metric.Splitting
