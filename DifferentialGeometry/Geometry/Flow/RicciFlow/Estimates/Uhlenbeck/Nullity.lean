import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Analysis.ODE.EnergyUniqueness

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open Set
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem uhlenbeck_section_eq_and_inner_eq_of_ricciSharp_eq_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJreg : J ⊆ D.regular)
    (x : M) (Z : ℝ → TangentSpace I x)
    (hZ : ∀ t ∈ J,
      HasDerivWithinAt Z
        (ricciSharp (I := I) (S.family.metric t) x (Z t)) J t)
    (hzero : ∀ t ∈ J,
      ricciSharp (I := I) (S.family.metric t) x (Z t) = 0) :
    (∀ s ∈ J, ∀ t ∈ J, Z s = Z t) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ w : TangentSpace I x,
        (S.family.metric s).inner x (Z s) w =
          (S.family.metric t).inner x (Z t) w) := by
  refine DifferentialGeometry.Analysis.ODE.const_and_inner_eq_of_hasDerivWithinAt_eq_zero
    hJ ?_ hZ hzero
  intro t ht v w
  have h := (metricDerivAt S hS ⟨t, hJreg ht⟩ x v w).hasDerivWithinAt (s := J)
  have hricci : ((S.base.metric t).inner x)
      (ricciSharp (I := I) (S.base.metric t) x v) w =
        ricciTensor (I := I) (S.base.metric t) x v w :=
    inner_ricciSharp (I := I) (S.base.metric t) x v w
  refine h.congr_deriv ?_
  rw [show S.family.metric t = S.base.metric t from rfl, hricci]
  rw [SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor]

end DifferentialGeometry.RicciFlow
