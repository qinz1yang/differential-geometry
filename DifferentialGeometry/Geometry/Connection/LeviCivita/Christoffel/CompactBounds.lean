module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
public import DifferentialGeometry.Analysis.Calculus.CompactBounds

public section

noncomputable section

open Manifold Set
open scoped ContDiff Manifold BigOperators

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_norm_chartChristoffel_le_of_isCompact
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ i j k,
      ‖ChartBridge.Christoffel.chartChristoffel g p i j k x‖ ≤ C := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    DifferentialGeometry.Analysis.exists_forall_norm_le_of_isCompact (K := K) hK
      (f := fun q : ((Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) ×
          (Fin (Module.finrank ℝ E)) =>
        ChartBridge.Christoffel.chartChristoffel g p q.1.1 q.1.2 q.2)
      (fun q => ((chartChristoffel_contDiffOn_interior g p q.1.1 q.1.2 q.2).continuousOn).mono hKt)
  exact ⟨C, hC_nn, fun x hx i j k => hC x hx ((i, j), k)⟩

end DifferentialGeometry.Geometry.Connection
