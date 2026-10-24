import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Comparison.Variation.Field.ChartConstruction
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Metric.AddCircle
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA3Algebra
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "S1" => AddCircle (1 : ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem ricciTensor_eq_zero_of_modelReal {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ N]
    [IsManifold 𝓘(ℝ, ℝ) ∞ N] [T2Space N] (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) N) (y : N)
    (v w : TangentSpace 𝓘(ℝ, ℝ) y) : ricciTensor g y v w = 0 := by
  rw [ricciTensor_apply_basisSum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [riemannOp_eq_zero_of_finrank_le_one (I := 𝓘(ℝ, ℝ)) (M := N)
    (cov := DifferentialGeometry.Geometry.Connection.LeviCivita (I := 𝓘(ℝ, ℝ)) g)
    (by simp) y _ _ _]
  simp

theorem metricRm04At_flatCircle (y : S1) (w : Fin 4 → TangentSpace 𝓘(ℝ, ℝ) y) :
    metricRm04At AddCircle.flatMetric y w = 0 := by
  rw [metricRm04At_eq_zero_of_finrank_le_one AddCircle.flatMetric (by simp) y]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def circleProductModelEquiv (hdim : Module.finrank ℝ E = 2) : (E × ℝ) ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, hdim])

variable (I) in
abbrev circleProductModel (hdim : Module.finrank ℝ E = 2) :
    ModelWithCorners ℝ E3 (ModelProd H ℝ) :=
  (I.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv (circleProductModelEquiv hdim)

variable (I M) in
def circleProductChange (hdim : Module.finrank ℝ E = 2) :
    (M × S1) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), circleProductModel I hdim⟯ (M × S1) :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv _ _ _

end DifferentialGeometry.Geometry
