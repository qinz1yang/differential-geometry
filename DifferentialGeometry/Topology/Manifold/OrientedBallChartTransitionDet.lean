import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import DifferentialGeometry.Topology.Manifold.Reconstruction
import DifferentialGeometry.Topology.Manifold.AffineBallIsotopy
import DifferentialGeometry.Topology.Manifold.BallChart.Defs
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import DifferentialGeometry.Topology.Manifold.OrientedChartTransition

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)
open DifferentialGeometry.Topology.Manifold
  (exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset)

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private def modelBasisOrientation (x : ThreeSpace) :
    Orientation ℝ (TangentSpace ThreeModel x) (Fin 3) :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation

private theorem modelBasisOrientation_eq (x y : ThreeSpace) :
    modelBasisOrientation x = modelBasisOrientation y := by
  have hx : modelBasisOrientation x =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).orientation := by
    rw [modelBasisOrientation]
    congr 1
  have hy : modelBasisOrientation y =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).orientation := by
    rw [modelBasisOrientation]
    congr 1
  rw [hx, hy]

theorem OrientedBallEmbedding.transition_fderiv_det_pos {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (b b' : OrientedBallEmbedding U o)
    (h0t : b.chart 0 ∈ b'.chart.target) :
    0 < (fderiv ℝ (fun x : ThreeSpace => b'.chart.symm (b.chart x)) 0).det := by
  refine DifferentialGeometry.Topology.Manifold.det_fderiv_symm_comp_pos
    (E := ThreeSpace) (M := U) (n := 3) o (modelBasisOrientation 0)
    (Φ := b.chart) (Ψ := b'.chart) ?_ ?_ ?_
  · intro x hx
    rw [modelBasisOrientation_eq]
    exact b.preserves_orientation x hx
  · intro x hx
    rw [modelBasisOrientation_eq]
    exact b'.preserves_orientation x hx
  · change (0 : ThreeSpace) ∈
      (b.chart.toPartialEquiv.trans b'.chart.symm.toPartialEquiv).source
    rw [PartialEquiv.trans_source]
    exact ⟨b.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num)), h0t⟩

theorem OrientedBallEmbedding.transition_fderiv_det_pos_self {U : Type u} [TopologicalSpace U]
    [ChartedSpace ThreeSpace U] [IsManifold ThreeModel ∞ U]
    {o : ManifoldOrientation ThreeModel U 3} (b : OrientedBallEmbedding U o) :
    0 < (fderiv ℝ (fun x : ThreeSpace => b.chart.symm (b.chart x)) 0).det :=
  b.transition_fderiv_det_pos b (by
    have h0 : (0 : ThreeSpace) ∈ b.chart.source :=
      b.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
    simpa using PartialEquiv.map_source b.chart.toPartialEquiv h0)

end DifferentialGeometry.RicciFlow.Surgery.Topology
