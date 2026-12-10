module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.ChainRule.Defs

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart.ChartTransition.TransitionDiffeo

structure SmoothDiffeoBoundedAtOrder
    (d : ℕ) (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (kmax : ℕ) where
  toFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  invFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  toFun_smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  invFun_smooth : ContDiff ℝ (⊤ : ℕ∞) invFun
  bijOn : Set.BijOn toFun Ω Ω'
  invFun_bijOn : Set.BijOn invFun Ω' Ω
  left_inv : Set.LeftInvOn invFun toFun Ω
  right_inv : Set.RightInvOn invFun toFun Ω'
  derivBound : ℝ
  deriv_bound_pos : 0 < derivBound
  iter_deriv_bounded_at : ∀ i ≤ kmax, ∀ x, ‖iteratedFDeriv ℝ i toFun x‖ ≤ derivBound
  iter_deriv_invFun_bounded_at :
    ∀ i ≤ kmax, ∀ x, ‖iteratedFDeriv ℝ i invFun x‖ ≤ derivBound
  jacobianLowerBound : ℝ
  jacobian_lower_bound_pos : 0 < jacobianLowerBound
  jacobian_lower : ∀ x ∈ Ω, jacobianLowerBound ≤ |(fderiv ℝ toFun x).det|

namespace SmoothDiffeoBoundedAtOrder

variable {d : ℕ} {kmax : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax)

def derivBoundMaxOne : ℝ := max Φ.derivBound 1

def weaken {kmax' : ℕ} (h : kmax' ≤ kmax) :
    SmoothDiffeoBoundedAtOrder d Ω Ω' kmax' where
  toFun := Φ.toFun
  invFun := Φ.invFun
  toFun_smooth := Φ.toFun_smooth
  invFun_smooth := Φ.invFun_smooth
  bijOn := Φ.bijOn
  invFun_bijOn := Φ.invFun_bijOn
  left_inv := Φ.left_inv
  right_inv := Φ.right_inv
  derivBound := Φ.derivBound
  deriv_bound_pos := Φ.deriv_bound_pos
  iter_deriv_bounded_at := fun i hi => Φ.iter_deriv_bounded_at i (hi.trans h)
  iter_deriv_invFun_bounded_at := fun i hi => Φ.iter_deriv_invFun_bounded_at i (hi.trans h)
  jacobianLowerBound := Φ.jacobianLowerBound
  jacobian_lower_bound_pos := Φ.jacobian_lower_bound_pos
  jacobian_lower := Φ.jacobian_lower

end SmoothDiffeoBoundedAtOrder

def _root_.DifferentialGeometry.Analysis.Sobolev.Euclidean.SmoothDiffeoBounded.toAtOrder
    {d kmax : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (Φ : Sobolev.Euclidean.SmoothDiffeoBounded d Ω Ω') :
    SmoothDiffeoBoundedAtOrder d Ω Ω' kmax where
  toFun := Φ.toFun
  invFun := Φ.invFun
  toFun_smooth := Φ.toFun_smooth
  invFun_smooth := Φ.invFun_smooth
  bijOn := Φ.bijOn
  invFun_bijOn := Φ.invFun_bijOn
  left_inv := Φ.left_inv
  right_inv := Φ.right_inv
  derivBound := Φ.derivBound
  deriv_bound_pos := Φ.deriv_bound_pos
  iter_deriv_bounded_at := fun i _ x => Φ.iter_deriv_bounded i x
  iter_deriv_invFun_bounded_at := fun i _ x => Φ.iter_deriv_invFun_bounded i x
  jacobianLowerBound := Φ.jacobianLowerBound
  jacobian_lower_bound_pos := Φ.jacobian_lower_bound_pos
  jacobian_lower := Φ.jacobian_lower

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def SmoothDiffeoBoundedAtOrder.wkpCompositionConstant
    {kmax : ℕ} {Ω Ω' : Set E}
    (Φ : SmoothDiffeoBoundedAtOrder d Ω Ω' kmax) (k : ℕ) (p : ℝ≥0∞) : ℝ :=
  ((Finset.range (k + 1)).sum (fun j => (Fintype.card (Fin j → Fin d) : ℝ))) *
    ((k.factorial : ℝ) * Φ.derivBoundMaxOne ^ k) *
    ((1 / Φ.jacobianLowerBound) ^ (1 / p.toReal)) *
    ((k + 1 : ℕ) : ℝ)

def SmoothDiffeoBoundedAtOrder.mkFromConcrete
    {kmax : ℕ} {Ω Ω' : Set E}
    (toFun invFun : E → E)
    (toFun_smooth : ContDiff ℝ (⊤ : ℕ∞) toFun)
    (invFun_smooth : ContDiff ℝ (⊤ : ℕ∞) invFun)
    (bijOn : Set.BijOn toFun Ω Ω')
    (invFun_bijOn : Set.BijOn invFun Ω' Ω)
    (left_inv : Set.LeftInvOn invFun toFun Ω)
    (right_inv : Set.RightInvOn invFun toFun Ω')
    (derivBound : ℝ) (deriv_bound_pos : 0 < derivBound)
    (iter_deriv_bounded_at :
      ∀ i ≤ kmax, ∀ x, ‖iteratedFDeriv ℝ i toFun x‖ ≤ derivBound)
    (iter_deriv_invFun_bounded_at :
      ∀ i ≤ kmax, ∀ x, ‖iteratedFDeriv ℝ i invFun x‖ ≤ derivBound)
    (jacobianLowerBound : ℝ) (jacobian_lower_bound_pos : 0 < jacobianLowerBound)
    (jacobian_lower : ∀ x ∈ Ω, jacobianLowerBound ≤ |(fderiv ℝ toFun x).det|) :
    SmoothDiffeoBoundedAtOrder d Ω Ω' kmax where
  toFun := toFun
  invFun := invFun
  toFun_smooth := toFun_smooth
  invFun_smooth := invFun_smooth
  bijOn := bijOn
  invFun_bijOn := invFun_bijOn
  left_inv := left_inv
  right_inv := right_inv
  derivBound := derivBound
  deriv_bound_pos := deriv_bound_pos
  iter_deriv_bounded_at := iter_deriv_bounded_at
  iter_deriv_invFun_bounded_at := iter_deriv_invFun_bounded_at
  jacobianLowerBound := jacobianLowerBound
  jacobian_lower_bound_pos := jacobian_lower_bound_pos
  jacobian_lower := jacobian_lower

end Chart.ChartTransition.TransitionDiffeo
end Sobolev
end Analysis
end DifferentialGeometry
