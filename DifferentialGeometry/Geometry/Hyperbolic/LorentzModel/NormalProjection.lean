import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.FixedLocusDistance

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel

open DifferentialGeometry.Hyperbolic DifferentialGeometry.HyperbolicAction
open DifferentialGeometry.HyperbolicFaithful DifferentialGeometry.HyperbolicBoundary
open DifferentialGeometry.FixedLocusDistance DifferentialGeometry.AxisGeometry
open DifferentialGeometry.FixedLocusGeometry DifferentialGeometry.HyperbolicConvexity

variable {n : ℕ}

theorem cosh_sq_mul_normalEnergy_le_normalEnergy_geodFromTo {σ : Set (HUpper n)}
    (hσ : σ.Nonempty) (hclosed : IsClosed σ)
    (hsection : σ = {z : HUpper n | z.val ∈ locusSpan σ})
    (ξ η : BoundaryH n) (hne : ξ ≠ η)
    (hproj : ∀ p ∈ σ, axisFoot ξ η hne p ∈ σ)
    (y : HUpper n) (hy : axisFoot ξ η hne y ≠ y) {s : ℝ} (hs : 0 ≤ s) :
    Real.cosh s ^ 2 * normalEnergy σ y ≤
      normalEnergy σ (geodFromTo (axisFoot ξ η hne y) y hy
        (dist (axisFoot ξ η hne y) y + s)) :=
  FixedLocusDistance.normalEnergy_normal_geod_ge hσ hclosed hsection ξ η hne hproj y hy hs

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel
