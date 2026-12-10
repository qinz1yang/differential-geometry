module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import DifferentialGeometry.Geometry.Geodesic.Equation.Koszul

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [ContinuousDualEquiv E]

noncomputable def koszulRieszOp :
    (E →L[Real] E →L[Real] E →L[Real] Real) →L[Real]
      (E →L[Real] E →L[Real] E) :=
  (ContinuousLinearMap.compL Real E
      (E →L[Real] E →L[Real] Real) (E →L[Real] E)
      (ContinuousLinearMap.compL Real E (E →L[Real] Real) E
        (ContinuousDualEquiv.equiv (E := E)).symm.toContinuousLinearMap)).comp
    koszulCovCLM

noncomputable def postBilin :
    (E →L[Real] E) →L[Real]
      (E →L[Real] E →L[Real] E) →L[Real]
        (E →L[Real] E →L[Real] E) :=
  (ContinuousLinearMap.compL Real E (E →L[Real] E) (E →L[Real] E)).comp
    (ContinuousLinearMap.compL Real E E E)

noncomputable def gramCLM :
    (E →L[Real] E →L[Real] Real) →L[Real] (E →L[Real] E) :=
  ContinuousLinearMap.compL Real E (E →L[Real] Real) E
    (ContinuousDualEquiv.equiv (E := E)).symm.toContinuousLinearMap

noncomputable def raisedKoszulOp
    (B : E →L[Real] E →L[Real] Real)
    (D : E →L[Real] E →L[Real] E →L[Real] Real) :
    E →L[Real] E →L[Real] E :=
  postBilin
    (Ring.inverse (gramCLM B))
    (koszulRieszOp D)

noncomputable def metricSpray
    (g : E → E →L[Real] E →L[Real] Real) (z : E × E) : E × E :=
  (z.2, -raisedKoszulOp (g z.1) (fderiv Real g z.1) z.2 z.2)


end DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray
