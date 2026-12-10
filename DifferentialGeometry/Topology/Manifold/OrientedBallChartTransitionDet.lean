module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.Manifold.Reconstruction
public import DifferentialGeometry.Topology.Manifold.AffineBallIsotopy
public import DifferentialGeometry.Topology.Manifold.BallChart.Defs
public import DifferentialGeometry.Topology.Manifold.OrientedChartTransition

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology (BallChart)
open DifferentialGeometry.Topology.Manifold
  (exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset)

namespace DifferentialGeometry.Topology.Manifold

universe u

private def modelBasisOrientation (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    Orientation ℝ (TangentSpace Background.ThreeModel x) (Fin 3) :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation

private theorem modelBasisOrientation_eq (x y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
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

theorem Reconstruction.OrientedBallEmbedding.transition_fderiv_det_pos {U : Type u} [TopologicalSpace U]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace U] [IsManifold Background.ThreeModel ∞ U]
    {o : ManifoldOrientation Background.ThreeModel U 3} (b b' : OrientedBallEmbedding U o)
    (h0t : b.chart 0 ∈ b'.chart.target) :
    0 < (fderiv ℝ (fun x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => b'.chart.symm (b.chart x)) 0).det := by
  refine DifferentialGeometry.Topology.Manifold.det_fderiv_symm_comp_pos
    (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (M := U) (n := 3) o (modelBasisOrientation 0)
    (Φ := b.chart) (Ψ := b'.chart) ?_ ?_ ?_
  · intro x hx
    rw [modelBasisOrientation_eq]
    exact b.preserves_orientation x hx
  · intro x hx
    rw [modelBasisOrientation_eq]
    exact b'.preserves_orientation x hx
  · change (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈
      (b.chart.toPartialEquiv.trans b'.chart.symm.toPartialEquiv).source
    rw [PartialEquiv.trans_source]
    exact ⟨b.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num)), h0t⟩

theorem Reconstruction.OrientedBallEmbedding.transition_fderiv_det_pos_self {U : Type u} [TopologicalSpace U]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace U] [IsManifold Background.ThreeModel ∞ U]
    {o : ManifoldOrientation Background.ThreeModel U 3} (b : OrientedBallEmbedding U o) :
    0 < (fderiv ℝ (fun x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => b.chart.symm (b.chart x)) 0).det :=
  b.transition_fderiv_det_pos b (by
    have h0 : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ b.chart.source :=
      b.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
    simpa using PartialEquiv.map_source b.chart.toPartialEquiv h0)

end DifferentialGeometry.Topology.Manifold
