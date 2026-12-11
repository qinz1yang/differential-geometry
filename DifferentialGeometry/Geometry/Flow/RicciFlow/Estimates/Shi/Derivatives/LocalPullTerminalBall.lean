module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall
public import DifferentialGeometry.Geometry.Metric.Distance.LocalPullCompactness
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem shi_curvDerivNorm_scaleMetric_of_localPullMetric_on_time_window
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (g : SmoothRiemannianMetric I N)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f)
    {T Q θ K r : ℝ} (hQ : 0 < Q) (hθ : 0 < θ) (hK : 0 < K) (hr : 0 < r)
    (hcarrier : Icc (T - θ / Q) T ⊆ D.carrier)
    (hregular : Ioo (T - θ / Q) T ⊆ D.regular)
    (hterminal : S.metric T = localPullMetric g f hf)
    (p : M) (hcompact : IsCompact (riemannianClosedBallOf g (f p) (r / Real.sqrt Q)))
    (hball : riemannianBallOf g (f p) (r / Real.sqrt Q) ⊆ range f)
    (hcurv : ∀ t ∈ Icc (T - θ / Q) T,
      ∀ y : M, f y ∈ riemannianClosedBallOf g (f p) (r / Real.sqrt Q) →
        curvDerivNormSq 0 (S.metric t) y ≤ (K * Q) ^ 2) :
    ∀ m : ℕ, ∀ u ∈ Icc (-(θ / 2)) 0,
      curvDerivNorm m (scaleMetric Q hQ (S.metric (T + u / Q))) p ≤
      shiLocalUniformBound (Module.finrank ℝ E) m (K * (θ / 4))
        (((r / 2) / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * θ))) *
          Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (θ / 4)))) *
          K / Real.sqrt (θ / 4) ^ m := by
  have hR : 0 < r / Real.sqrt Q := div_pos hr (Real.sqrt_pos.mpr hQ)
  obtain ⟨p', hp', hcpt⟩ := Geometry.Metric.exists_lift_isCompact_riemannianClosedBallOf_localPullMetric
    g f hf hinj (f p) hR hcompact hball
  have hp : p' = p := hinj hp'
  subst p'
  have hhalf : (r / 2) / Real.sqrt Q < r / Real.sqrt Q :=
    div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hQ)
  have hcompact' : IsCompact (riemannianClosedBallOf (S.metric T) p
      ((r / 2) / Real.sqrt Q)) := by
    rw [hterminal]
    exact hcpt _ hhalf
  have hcurv' : ∀ t ∈ Icc (T - θ / Q) T,
      ∀ y ∈ riemannianClosedBallOf (S.metric T) p ((r / 2) / Real.sqrt Q),
        curvDerivNormSq 0 (S.metric t) y ≤ (K * Q) ^ 2 := by
    intro t ht y hy
    apply hcurv t ht y
    rw [hterminal] at hy
    have hd := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
      (localPullMetric g f hf) g f hf (c := 1) zero_lt_one
      (fun z v => by rw [localPullMetric_inner, one_mul]) p y
    simp only [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at hd
    exact (hd.trans hy).trans (ENNReal.ofReal_le_ofReal hhalf.le)
  have hshi := shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball S hS hQ hθ hK
    (half_pos hr) hcarrier hregular p hcompact' hcurv'
  intro m u hu
  have hpball : p ∈ riemannianClosedBallOf
      ((parabolicSolution S T Q hQ).metric 0) p ((r / 2) / 4) := by
    change riemannianEDistOf _ p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  exact hshi.2.2.2 m u hu p hpball

theorem shi_curvDerivNorm_scaleMetric_of_localPullMetric_terminal
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (g : SmoothRiemannianMetric I N)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f)
    {T Q θ K r : ℝ} (hQ : 0 < Q) (hθ : 0 < θ) (hK : 0 < K) (hr : 0 < r)
    (hcarrier : Icc (T - θ / Q) T ⊆ D.carrier)
    (hregular : Ioo (T - θ / Q) T ⊆ D.regular)
    (hterminal : S.metric T = localPullMetric g f hf)
    (x : N) (hcompact : IsCompact (riemannianClosedBallOf g x (r / Real.sqrt Q)))
    (hball : riemannianBallOf g x (r / Real.sqrt Q) ⊆ range f)
    (hcurv : ∀ t ∈ Icc (T - θ / Q) T,
      ∀ y : M, f y ∈ riemannianClosedBallOf g x (r / Real.sqrt Q) →
        curvDerivNormSq 0 (S.metric t) y ≤ (K * Q) ^ 2) :
    ∀ m : ℕ, curvDerivNorm m (scaleMetric Q hQ g) x ≤
      shiLocalUniformBound (Module.finrank ℝ E) m (K * (θ / 4))
        (((r / 2) / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * θ))) *
          Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * K * (θ / 4)))) *
          K / Real.sqrt (θ / 4) ^ m := by
  have hx : x ∈ riemannianBallOf g x (r / Real.sqrt Q) := by
    change riemannianEDistOf g x x < ENNReal.ofReal (r / Real.sqrt Q)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (div_pos hr (Real.sqrt_pos.mpr hQ))
  obtain ⟨p, hp⟩ := hball hx
  have hshi := shi_curvDerivNorm_scaleMetric_of_localPullMetric_on_time_window
    S hS g f hf hinj hQ hθ hK hr hcarrier hregular hterminal p
    (by simpa only [hp] using hcompact) (by simpa only [hp] using hball)
    (by simpa only [hp] using hcurv)
  intro m
  have hh := hshi m 0 ⟨by linarith, le_rfl⟩
  simp only [zero_div, add_zero] at hh
  rw [hterminal, curvDerivNorm_scaleMetric, curvDerivNorm_localPullMetric, hp,
    ← curvDerivNorm_scaleMetric] at hh
  exact hh

end DifferentialGeometry.RicciFlow
