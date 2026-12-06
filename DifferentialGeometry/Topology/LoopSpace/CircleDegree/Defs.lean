module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Path
public import DifferentialGeometry.Geometry.VectorField.VelocityExtension
public import DifferentialGeometry.Topology.LoopSpace.PeriodicDescent

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X]

def intShiftCircleMap (f : ℝ → ℝ) (hc : Continuous f) (n : ℤ)
    (hp : ∀ t, f (t + 1) = f t + (n : ℝ)) : C(loopCircle, loopCircle) :=
  periodicLoop (fun t => ((f t : ℝ) : loopCircle))
    (by
      intro t
      change ((f (t + 1) : ℝ) : loopCircle) = ((f t : ℝ) : loopCircle)
      rw [hp, Geometry.VectorField.coe_add_intCast_period])
    ((AddCircle.continuous_mk' (1 : ℝ)).comp hc)

def circlePow (n : ℤ) : C(loopCircle, loopCircle) :=
  intShiftCircleMap (fun t => (n : ℝ) * t) (continuous_const.mul continuous_id) n
    (by intro t; ring)

def loopLift (γ : freeLoop X) : C(ℝ, X) :=
  γ.comp ⟨fun t : ℝ => (t : loopCircle), AddCircle.continuous_mk' (1 : ℝ)⟩

theorem loopLift_apply (γ : freeLoop X) (t : ℝ) :
    loopLift γ t = γ ((t : ℝ) : loopCircle) := rfl

theorem loopLift_zero (γ : freeLoop X) : loopLift γ 0 = γ 0 := rfl

theorem loopLift_add_intCast (γ : freeLoop X) (t : ℝ) (n : ℤ) :
    loopLift γ (t + (n : ℝ)) = loopLift γ t := by
  rw [loopLift_apply, loopLift_apply, Geometry.VectorField.coe_add_intCast_period]

theorem loopLift_intCast (γ : freeLoop X) (n : ℤ) : loopLift γ ((n : ℝ)) = γ 0 := by
  have h := loopLift_add_intCast γ 0 n
  rw [zero_add] at h
  rw [h, loopLift_zero]

def realRay (c : ℝ) : Path (0 : ℝ) c where
  toFun t := c * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp
  target' := by simp

def shiftedRay (k c : ℝ) : Path k (k + c) where
  toFun t := c * (t : ℝ) + k
  continuous_toFun := (continuous_const.mul continuous_subtype_val).add continuous_const
  source' := by simp
  target' := by simp [add_comm]

def loopAlong (γ : freeLoop X) {a c : ℝ} (u : Path a c) {x y : X}
    (hx : loopLift γ a = x) (hy : loopLift γ c = y) : Path x y :=
  (u.map (loopLift γ).continuous).cast hx.symm hy.symm

def intLoop (γ : freeLoop X) (n : ℤ) : Path (γ 0) (γ 0) :=
  loopAlong γ (realRay ((n : ℝ))) (loopLift_zero γ) (loopLift_intCast γ n)

def loopDegreeClass (γ : freeLoop X) (n : ℤ) : FundamentalGroup X (γ 0) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (intLoop γ n))

end DifferentialGeometry.Topology
