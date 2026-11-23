module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace DifferentialGeometry

class CoerciveBilinInverse (E : Type*) [NormedAddCommGroup E]
    [NormedSpace Real E] : Prop where
  surjective : ∀ {B : E →L[Real] E →L[Real] Real},
    IsCoercive B → Function.Surjective B

class ContinuousDualEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace Real E] where
  equiv : E ≃L[Real] (E →L[Real] Real)

namespace ContinuousDualEquiv

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace Real E]
  [ContinuousDualEquiv E]

noncomputable def normalization : Realˣ :=
  Units.mk0
    (1 + ‖((equiv (E := E)).symm : (E →L[Real] Real) →L[Real] E)‖)
    (by positivity)

noncomputable def normalizedEquiv : E ≃L[Real] (E →L[Real] Real) :=
  (ContinuousLinearEquiv.smulLeft (R₁ := Real) (M₁ := E)
      (normalization E)).trans (equiv (E := E))

end ContinuousDualEquiv
end DifferentialGeometry

namespace IsCoercive
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]

noncomputable instance continuousDualEquivOfFiniteDimensional
    [FiniteDimensional Real E] : ContinuousDualEquiv E where
  equiv := ContinuousLinearEquiv.ofFinrankEq (by
    rw [← LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap]
    exact Subspace.dual_finrank_eq.symm)

noncomputable def gramCLM
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [CompleteSpace F] :
    (F →L[Real] F →L[Real] Real) →L[Real] (F →L[Real] F) :=
  ContinuousLinearMap.compL Real F (F →L[Real] Real) F
    (InnerProductSpace.toDual Real F).symm.toContinuousLinearEquiv.toContinuousLinearMap

end IsCoercive
