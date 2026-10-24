import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Local
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.WeakPDE

noncomputable section

open MeasureTheory Set Metric
open scoped Convolution

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem mollifyEps_heat_equation_on
    {ε : ℝ} (hε : 0 < ε) {u dtU du d2u : E → ℝ}
    {it ix : Fin d} {c : ℝ} {Ω Ω' : Set E}
    (hu : LocallyIntegrable u volume) (hdu : LocallyIntegrable du volume)
    (htime : DeGiorgi.HasWeakPartialDeriv it dtU u Ω)
    (hspace : DeGiorgi.HasWeakPartialDeriv ix du u Ω)
    (hsecond : DeGiorgi.HasWeakPartialDeriv ix d2u du Ω)
    (hequation : dtU =ᵐ[volume.restrict Ω] fun y => c * d2u y)
    (hΩ : MeasurableSet Ω) (hΩ' : IsOpen Ω')
    (hball : ∀ x ∈ Ω', closedBall x ε ⊆ Ω)
    {x : E} (hx : x ∈ Ω') :
    fderiv ℝ (mollifyEps hε u) x (EuclideanSpace.single it 1) =
      c * fderiv ℝ (fun y => fderiv ℝ (mollifyEps hε u) y
        (EuclideanSpace.single ix 1)) x (EuclideanSpace.single ix 1) := by
  exact DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.mollifyEps_constantCoefficientPDE
    hε hu hdu hΩ htime hspace hsecond hequation hΩ' hball hx

end DifferentialGeometry.Analysis.Parabolic.Euclidean
