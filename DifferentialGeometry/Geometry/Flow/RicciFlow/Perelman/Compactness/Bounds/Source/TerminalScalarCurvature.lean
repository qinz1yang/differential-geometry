module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.LocalCompact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckScalarTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source.TerminalScalarCurvature
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.LocalPropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Bounds.Source

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_eventually_riemannNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ n, IsSolutionOn (S n) (D n)) (R Rref : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    {a b q0 : ℝ} {q scale : ℕ → ℝ} {K : Set M} (hK : IsCompact K)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hterminal : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2 (fun n => (S n).metric b) R Rref)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
      0 ≤ derivWithin (fun r => (S n).scalar r x) (Iic t) t)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale atTop atTop)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n) (Icc a b)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (scale n) Phi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc a b, ∀ x ∈ K,
        Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq (S n) t x) ≤ C := by
  obtain ⟨B, hB, hscalar⟩ :=
    Compactness.Bounds.Source.exists_eventually_scalar_bound_of_terminal_convergence_of_deriv_nonneg_above
      S hS R Rref hK hslab hterminal hq hbound
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨4 * Real.sqrt 3 * (B + 2), by positivity, ?_⟩
  obtain ⟨Q0, hQ0, hsmall⟩ := DifferentialGeometry.Analysis.exists_forall_rescalePinchingFunction_le hPhi
    (B := 4 * B) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hscalar, hpinch, hscale.eventually (eventually_ge_atTop Q0)] with n hn hnpi hnscale
  intro t ht x hx
  have hscalePos : 0 < scale n := hQ0.trans_le hnscale
  have hbridge : RmNormBoundOn (S n) (2 * Real.sqrt 3) :=
    fun t y basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (S n) t y basis horth ha
  have hsc : (S n).scalar t x ≤ 4 * B := (hn t ht x hx).trans (by linarith)
  have hh := sqrt_rmNormSq_le_of_scalar_le (by positivity : 0 ≤ 2 * Real.sqrt 3)
    hbridge (hPhi.rescale hscalePos) hnpi hdim ht x hBpos hsc
  have hzero := hsmall (scale n) hnscale 0 ⟨le_rfl,by positivity⟩
  have hfour := hsmall (scale n) hnscale (4 * B) ⟨by positivity,le_rfl⟩
  apply hh.trans
  nlinarith [Real.sqrt_nonneg (3 : ℝ)]

theorem exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ n, IsSolutionOn (S n) (D n)) (R : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    {a b q0 : ℝ} {q scale : ℕ → ℝ} (hab : a < b)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hregular : ∀ᶠ n in atTop, Ioo a b ⊆ (D n).regular)
    (hterminal : ∀ K : Set M, IsCompact K →
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2 (fun n => (S n).metric b) R R)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hbound : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
      0 ≤ derivWithin (fun r => (S n).scalar r x) (Iic t) t)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale atTop atTop)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n) (Icc a b)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (scale n) Phi))
    (K : Set M) (hK : IsCompact K) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ᶠ n in atTop,
      ∀ m : ℕ, ∀ t ∈ Icc ((a + b) / 2) b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) x ≤ C m := by
  apply exists_eventually_curvDerivNorm_on_compact_of_eventual_interval S hS R hab hslab hregular
    ?_ ?_ K hK
  · intro L hL ε hε
    obtain ⟨n0, hn0⟩ := hterminal L hL (ε / 2) (by positivity)
    refine ⟨n0, fun n hn => ?_⟩
    apply lt_of_le_of_lt (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall L 0
      ((S n).metric b) R R (ε / 2) (by positivity) ?_) (by linarith)
    intro m hm x hx
    exact ((derivNorm_le_sup hL (by omega : m ≤ 2)
      ((S n).metric b) R R hx).trans_lt (hn0 n hn)).le
  · intro L hL
    obtain ⟨C, hC, hbnd⟩ :=
      exists_eventually_riemannNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
        S hS R R hdim hL hslab (hterminal L hL) hq (hbound L hL) hPhi hscale hpinch
    refine ⟨C ^ 2, hbnd.mono fun n hn t ht x hx => ?_⟩
    exact (Real.sqrt_le_iff.mp (hn t ht x hx)).2

theorem exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_strongNeck
    {M0 : Type*} [TopologicalSpace M0] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M0]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M0] [T2Space M0] [SigmaCompactSpace M0]
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval}
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := M0))
    (hS : ∀ n, IsSolutionOn (S n) (D n)) (R : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M0)
    {a b q0 : ℝ} {q scale : ℕ → ℝ} (hab : a < b)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hregular : ∀ᶠ n in atTop, Ioo a b ⊆ (D n).regular)
    (hterminal : ∀ K : Set M0, IsCompact K →
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2 (fun n => (S n).metric b) R R)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hneck : ∀ K : Set M0, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
        ∃ eps : ℝ, Nonempty (CanonicalNeighborhood.StrongNeck (S n) (D n) eps x t))
    (hneckRegular : ∀ K : Set M0, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
        parabolicTime t ((S n).scalar t x) s ∈ (D n).regular)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale atTop atTop)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n) (Icc a b)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (scale n) Phi))
    (K : Set M0) (hK : IsCompact K) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ᶠ n in atTop,
      ∀ m : ℕ, ∀ t ∈ Icc ((a + b) / 2) b, ∀ x ∈ K,
        CurvatureOperator.Derivatives.curvDerivNorm m ((S n).metric t) x ≤ C m := by
  apply exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
    S hS R (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]) hab hslab hregular hterminal hq ?_
    hPhi hscale hpinch K hK
  intro L hL
  filter_upwards [hneck L hL, hneckRegular L hL] with n hn hnr
  intro x hx t ht hh
  obtain ⟨eps, ⟨nk⟩⟩ := hn x hx t ht hh
  exact (nk.scalar_derivWithin_pos (hS n) (hnr x hx t ht hh)).le

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Bounds.Source
