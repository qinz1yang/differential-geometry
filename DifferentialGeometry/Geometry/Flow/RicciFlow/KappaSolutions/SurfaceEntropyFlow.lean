import Mathlib.Analysis.Calculus.Deriv.MeanValue
import DifferentialGeometry.Analysis.Elliptic.CompactPoisson
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.Bochner
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Geometry.Metric.Family.Basic

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates

noncomputable section

open Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem surfaceFlow_chartGram_continuousOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × M => chartGramMatrix (I := I) (S.family.metric p.1) x₀ p.2 i j)
      (D.carrier ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  let U := D.carrier ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
  let b : U → M := fun p => p.1.2
  let v : Fin 2 → (p : U) → TangentSpace I (b p) :=
    fun a p => chartBasisVecFiber (I := I) x₀ (if a = 0 then i else j) p.1.2
  have hb : Continuous b := continuous_snd.comp continuous_subtype_val
  have hv : ∀ a : Fin 2, Continuous (fun p : U =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b p) (v a p)) := by
    intro a
    exact (chartBasisVec_contMDiffOn (I := I) x₀
      (if a = 0 then i else j)).continuousOn.comp_continuous
      hb (fun p => p.2.2)
  have heval := hS.smoothMetric.metricTensor_cont.eval_continuous
    (P := U) (τ := fun p => p.1.1) (b := b)
    (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1) hb hv
  rw [continuousOn_iff_continuous_domRestrict]
  refine heval.congr ?_
  intro p
  change metricTensorField (I := I) (S.family.metric p.1.1) (b p)
      (fun a : Fin 2 => v a p) =
    chartGramMatrix (I := I) (S.family.metric p.1.1) x₀ p.1.2 i j
  rw [metricTensorField_apply, chartGramMatrix_apply]
  simp [v, b]

section FlowContinuity

variable [Nonempty M]

end FlowContinuity

section ConservedQuantities

variable [I.Boundaryless] [Nonempty M]

end ConservedQuantities

section EntropyFlow

variable [I.Boundaryless] [ConnectedSpace M]

variable [NeZero (Module.finrank ℝ E)]

end EntropyFlow

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
