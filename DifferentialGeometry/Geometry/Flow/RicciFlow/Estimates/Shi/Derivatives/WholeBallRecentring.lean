module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
public import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace FILL910

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

section Shi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem shiLocalUniformBound_recentred_eq (n m : ℕ) {τ s C₀ : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    shiLocalUniformBound n m (C₀ / s ^ 2 * (τ * s ^ 2 / 2))
        (s / 2 * Real.sqrt (C₀ / s ^ 2) /
          (4 * Real.exp ((n : ℝ) ^ 2 * (C₀ / s ^ 2) * (τ * s ^ 2 / 2)))) *
        (C₀ / s ^ 2) / Real.sqrt (τ * s ^ 2 / 2) ^ m =
      shiLocalUniformBound n m (C₀ * τ / 2)
          (Real.sqrt C₀ / (8 * Real.exp ((n : ℝ) ^ 2 * (C₀ * τ / 2)))) *
        C₀ / Real.sqrt (τ / 2) ^ m / s ^ (m + 2) := by
  have hs0 : s ≠ 0 := hs.ne'
  have e1 : C₀ / s ^ 2 * (τ * s ^ 2 / 2) = C₀ * τ / 2 := by
    field_simp
  have e2 : s / 2 * Real.sqrt (C₀ / s ^ 2) = Real.sqrt C₀ / 2 := by
    rw [Real.sqrt_div' C₀ (sq_nonneg s), Real.sqrt_sq hs.le]
    field_simp
  have e3 : (n : ℝ) ^ 2 * (C₀ / s ^ 2) * (τ * s ^ 2 / 2) = (n : ℝ) ^ 2 * (C₀ * τ / 2) := by
    rw [mul_assoc, e1]
  have e4 : Real.sqrt (τ * s ^ 2 / 2) = Real.sqrt (τ / 2) * s := by
    rw [show τ * s ^ 2 / 2 = τ / 2 * s ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs.le]
  have e5 : Real.sqrt C₀ / 2 / (4 * Real.exp ((n : ℝ) ^ 2 * (C₀ * τ / 2))) =
      Real.sqrt C₀ / (8 * Real.exp ((n : ℝ) ^ 2 * (C₀ * τ / 2))) := by
    rw [div_div]
    ring
  have hq : 0 < Real.sqrt (τ / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [e1, e2, e3, e4, e5, mul_pow]
  field_simp
  ring

theorem _root_.DifferentialGeometry.RicciFlow.shi_curvDerivNorm_le_on_ball_of_uniform_curvature_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {t τ s C₀ : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hC₀ : 0 < C₀)
    (hcarrier : Icc (t - τ * s ^ 2) t ⊆ D.carrier)
    (hregular : Ioo (t - τ * s ^ 2) t ⊆ D.regular)
    (p : M) (hcompact : IsCompact (riemannianClosedBallOf (S.metric t) p (3 * s / 2)))
    (hcurv : ∀ u ∈ Icc (t - τ * s ^ 2) t,
      ∀ y ∈ riemannianClosedBallOf (S.metric t) p (3 * s / 2),
        curvDerivNormSq (I := I) 0 (S.metric u) y ≤ (C₀ / s ^ 2) ^ 2)
    (m : ℕ) :
    ∀ q ∈ riemannianBallOf (S.metric t) p s,
      curvDerivNorm (I := I) m (S.metric t) q ≤
        shiLocalUniformBound (Module.finrank ℝ E) m (C₀ * τ / 2)
            (Real.sqrt C₀ / (8 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * (C₀ * τ / 2)))) *
          C₀ / Real.sqrt (τ / 2) ^ m / s ^ (m + 2) := by
  intro q hq
  have hs2 : 0 < τ * s ^ 2 := by positivity
  have hlt : t - τ * s ^ 2 / 2 < t := by linarith
  have hK : 0 < C₀ / s ^ 2 := by positivity
  have hR : 0 < s / 2 := by positivity
  have hsub : riemannianClosedBallOf (S.metric t) q (s / 2) ⊆
      riemannianClosedBallOf (S.metric t) p (3 * s / 2) :=
    riemannianClosedBallOf_subset_of_add_radius_le _ hs.le hR.le (by linarith)
      (show riemannianEDistOf (S.metric t) p q ≤ ENNReal.ofReal s from le_of_lt hq)
  have hcpt : IsCompact (riemannianClosedBallOf (S.metric t) q (s / 2)) :=
    hcompact.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) hsub
  have hIcc : Icc (t - τ * s ^ 2 / 2) t ⊆ Icc (t - τ * s ^ 2) t :=
    Icc_subset_Icc (by linarith) le_rfl
  have h := shi_curvDerivNorm_terminal_of_terminal_ball S hS hlt hK hR (hIcc.trans hcarrier)
    (fun u hu => hregular ⟨by linarith [hu.1], hu.2⟩) q hcpt
    (fun u hu y hy => hcurv u (hIcc hu) y (hsub hy)) m
  have hba : t - (t - τ * s ^ 2 / 2) = τ * s ^ 2 / 2 := by ring
  rw [hba, shiLocalUniformBound_recentred_eq _ m hτ hs] at h
  exact h

end Shi

end FILL910
