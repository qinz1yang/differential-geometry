module

public import DifferentialGeometry.Analysis.Convex.ProperConeFace
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

def algebraicCurvatureOperatorQuadraticEval {x : M} {n : Nat}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I x) : Real :=
  ∑ i, ∑ j, c i * c j *
    tensor04StandardAt (I := I) (M := M)
      (A : Tensor04At (I := I) (M := M) x) (v i) (w i) (w j) (v j)

noncomputable def algebraicCurvatureOperatorQuadraticEvalCLM {x : M} {n : Nat}
    (c : Fin n → Real)
    (v w : Fin n → TangentSpace I x) :
    StrongDual Real
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :=
  ∑ i, ∑ j, (c i * c j) •
    ((tensor0SEvalCLM (I := I) (M := M)
      (vec4 (I := I) (v i) (w i) (w j) (v j))).comp
        (algebraicCurvatureTensorSubmodule (I := I) (M := M) x).subtypeL)

noncomputable def algebraicCurvatureOperatorNonnegativeCone {x : M} :
    ProperCone Real
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :=
  ⨅ n : Nat, ⨅ c : Fin n → Real,
    ⨅ v : Fin n → TangentSpace I x, ⨅ w : Fin n → TangentSpace I x,
      (ProperCone.positive Real Real).comap
        (algebraicCurvatureOperatorQuadraticEvalCLM
          (I := I) (M := M) c v w)

end DifferentialGeometry.Geometry.Curvature
