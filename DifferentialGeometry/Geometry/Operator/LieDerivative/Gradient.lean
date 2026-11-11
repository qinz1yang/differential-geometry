module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Operator.Hessian.Basic

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.DeTurck (lieDerivMetric)
open DifferentialGeometry.RicciFlow.Pullback (cartan_formula_for_lie_deriv_metric)
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

omit [CompactSpace M] in
theorem lieDerivMetric_gradFun_eq_two_hessFun
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) g
        (⟨fun y => gradFun (I := I) g f y,
          gradFun_contMDiff_total (I := I) g f.contMDiff⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x v w =
      2 * hessFun (I := I) g f x v w := by
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => gradFun (I := I) g f y, gradFun_contMDiff_total (I := I) g f.contMDiff⟩
  change lieDerivMetric (I := I) g W x v w = _
  rw [cartan_formula_for_lie_deriv_metric]
  change g.inner x
      ((leviCivitaConnection (I := I) g) (fun y => gradFun (I := I) g f y) x v) w +
    g.inner x v
      ((leviCivitaConnection (I := I) g) (fun y => gradFun (I := I) g f y) x w) = _
  rw [← hessFun_eq_cov_grad (I := I) g f.contMDiff x v w, g.symm x v,
    ← hessFun_eq_cov_grad (I := I) g f.contMDiff x w v,
    hessFun_symm_of_boundaryless (I := I) g f.contMDiff x w v]
  ring

end DifferentialGeometry.Geometry.Operator
