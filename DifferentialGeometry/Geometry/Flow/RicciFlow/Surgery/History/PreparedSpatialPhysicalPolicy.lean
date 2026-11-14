module

public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SingularBarrier
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def preparedSpatialPhysicalActionFactor (A : ℝ) : ℝ :=
  Real.exp (DifferentialGeometry.Analysis.SingularBarrier.bound
    (2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40) / 2 +
      32 / Real.sqrt 2) + 1

def preparedSpatialPhysicalQualityRequest
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ)
    (m : ℕ) (rNext : ℝ) : ℝ × ℝ × ℕ × ℝ :=
  if 0 < rNext then
    request (preparedSpatialPhysicalActionFactor (12 * (3 : ℝ) ^ m) *
      Real.sqrt (2 * (3 : ℝ) ^ m)) (Real.sqrt ((3 : ℝ) ^ m))
      (rNext / 100) ((rNext ^ 2)⁻¹) 1
  else (1, 1, 0, 1)

private theorem physical_request_box_bounds_of_le_start
    (m : ℕ) (A T s r v rNext sigma rhoTest : ℝ)
    (hA : 1 ≤ A) (hAb : A < 12 * (3 : ℝ) ^ m)
    (hr : 0 < r) (hv : 0 ≤ v) (hhalf : v ^ 2 ≤ r ^ 2 / 2)
    (hsmall : 2 * r ^ 2 < T) (hstart : T - v ^ 2 ≤ s)
    (hsT : s ≤ T) (hsB : s ≤ (3 : ℝ) ^ m)
    (hrNext : 0 < rNext) (hreserve : rNext ≤ sigma)
    (htest : sigma / 100 ≤ rhoTest) :
    0 ≤ Real.sqrt ((3 : ℝ) ^ m) ∧
    0 < rNext / 100 ∧ 0 < (rNext ^ 2)⁻¹ ∧
    T / 2 < s ∧ T ≤ 2 * s ∧ T < (3 : ℝ) ^ (m + 1) ∧
    v ≤ Real.sqrt ((3 : ℝ) ^ m) ∧ r < Real.sqrt (2 * (3 : ℝ) ^ m) ∧
    rNext / 100 ≤ rhoTest ∧
    preparedSpatialPhysicalActionFactor A * r <
      preparedSpatialPhysicalActionFactor (12 * (3 : ℝ) ^ m) *
        Real.sqrt (2 * (3 : ℝ) ^ m) := by
  have hB : 0 < (3 : ℝ) ^ m := pow_pos (by norm_num) m
  have hrecent : T / 2 < s := by nlinarith
  have htwo : T ≤ 2 * s := by linarith
  have hband : T < (3 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    nlinarith
  have hclock : v ≤ Real.sqrt ((3 : ℝ) ^ m) :=
    (Real.le_sqrt hv hB.le).mpr (by nlinarith)
  have hradius : r < Real.sqrt (2 * (3 : ℝ) ^ m) :=
    (Real.lt_sqrt hr.le).mpr (by nlinarith)
  let zA := 2 * A + 160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40
  let zB := 2 * (12 * (3 : ℝ) ^ m) +
    160 * DifferentialGeometry.Analysis.CutoffProfile.derivBound ^ 2 + 3 / 40
  have hzA : 0 ≤ zA := by
    dsimp only [zA]
    nlinarith [sq_nonneg DifferentialGeometry.Analysis.CutoffProfile.derivBound]
  have hzAB : zA ≤ zB := by
    dsimp only [zA, zB]
    linarith
  have hsq : zA ^ 2 ≤ zB ^ 2 := pow_le_pow_left₀ hzA hzAB 2
  have hbound : DifferentialGeometry.Analysis.SingularBarrier.bound zA ≤
      DifferentialGeometry.Analysis.SingularBarrier.bound zB := by
    unfold DifferentialGeometry.Analysis.SingularBarrier.bound
    nlinarith
  have hfactor : preparedSpatialPhysicalActionFactor A ≤
      preparedSpatialPhysicalActionFactor (12 * (3 : ℝ) ^ m) := by
    change Real.exp (DifferentialGeometry.Analysis.SingularBarrier.bound zA / 2 +
      32 / Real.sqrt 2) + 1 ≤
      Real.exp (DifferentialGeometry.Analysis.SingularBarrier.bound zB / 2 +
        32 / Real.sqrt 2) + 1
    refine add_le_add ?_ le_rfl
    apply Real.exp_le_exp.mpr
    linarith
  have hfactorPos : 0 < preparedSpatialPhysicalActionFactor (12 * (3 : ℝ) ^ m) := by
    unfold preparedSpatialPhysicalActionFactor
    positivity
  refine ⟨Real.sqrt_nonneg _, by positivity, by positivity, hrecent, htwo, hband,
    hclock, hradius, by linarith, ?_⟩
  exact (mul_le_mul_of_nonneg_right hfactor hr.le).trans_lt
    (mul_lt_mul_of_pos_left hradius hfactorPos)

private theorem physical_request_box_bounds
    (m : ℕ) (A T s r v rNext sigma rhoTest : ℝ)
    (hA : 1 ≤ A) (hAb : A < 12 * (3 : ℝ) ^ m)
    (hr : 0 < r) (hv : 0 ≤ v) (hhalf : v ^ 2 ≤ r ^ 2 / 2)
    (hsmall : 2 * r ^ 2 < T) (hstart : T - v ^ 2 < s)
    (hsT : s ≤ T) (hsB : s ≤ (3 : ℝ) ^ m)
    (hrNext : 0 < rNext) (hreserve : rNext ≤ sigma)
    (htest : sigma / 100 ≤ rhoTest) :
    0 ≤ Real.sqrt ((3 : ℝ) ^ m) ∧
    0 < rNext / 100 ∧ 0 < (rNext ^ 2)⁻¹ ∧
    T / 2 < s ∧ T ≤ 2 * s ∧ T < (3 : ℝ) ^ (m + 1) ∧
    v ≤ Real.sqrt ((3 : ℝ) ^ m) ∧ r < Real.sqrt (2 * (3 : ℝ) ^ m) ∧
    rNext / 100 ≤ rhoTest ∧
    preparedSpatialPhysicalActionFactor A * r <
      preparedSpatialPhysicalActionFactor (12 * (3 : ℝ) ^ m) *
        Real.sqrt (2 * (3 : ℝ) ^ m) := by
  exact physical_request_box_bounds_of_le_start m A T s r v rNext sigma rhoTest
    hA hAb hr hv hhalf hsmall hstart.le hsT hsB hrNext hreserve htest

end DifferentialGeometry.RicciFlow.Surgery
