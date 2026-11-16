module

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.CompactTransfer
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.MinMax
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
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]

theorem exists_scale_eventually_compact_model_type_finite
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [CompactSpace N]
    [∀ i, ConnectedSpace (M i)] (n : N) (j : ∀ i, PartialDiffeomorph I I N (M i) ∞)
    (hexh : ∀ C : Set N, IsCompact C → ∀ᶠ i in atTop, C ⊆ (j i).source)
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball n R, ∀ y ∈ ball n R,
      |dist (j i x) (j i y) - dist x y| < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ᶠ i in atTop, ∀ ρ ∈ Icc (1 / 5 : ℝ) 2,
      ∃ Ψ : PartialDiffeomorph I I (M i) N ∞,
        Ψ.source = Metric.ball (j i n) (ρ * R) ∧ Ψ.target = univ := by
  have : Nonempty N := ⟨n⟩
  obtain ⟨D₀, hD₀⟩ := (isCompact_univ (X := N)).isBounded.subset_closedBall n
  set D : ℝ := max D₀ 0 with hDdef
  have hD0 : 0 ≤ D := le_max_right _ _
  have hball : ∀ x : N, x ∈ ball n (D + 1) := fun x => by
    rw [mem_ball]
    linarith [(mem_closedBall.mp (hD₀ (mem_univ x))).trans (le_max_left D₀ 0)]
  refine ⟨5 * (D + 2), by positivity, fun R hR => ?_⟩
  filter_upwards [hexh univ isCompact_univ, hdist (D + 1) 1 one_pos] with i hsrc hdi ρ hρ
  have hsrc' : (j i).source = univ := eq_univ_of_univ_subset hsrc
  obtain ⟨d, hd⟩ := DifferentialGeometry.exists_diffeomorph_of_compactSpace (j i) hsrc'
  refine ⟨d.symm.toPartialDiffeomorph, ?_, rfl⟩
  symm
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, d x = y := ⟨d.symm y, d.apply_symm_apply y⟩
  rw [hd x, mem_ball, dist_comm]
  have h1 := (abs_lt.mp (hdi n (hball n) x (hball x))).2
  have h2 : dist n x < D + 1 := by rw [dist_comm]; exact mem_ball.mp (hball x)
  have hρR : D + 2 ≤ ρ * R := by nlinarith [hρ.1]
  linarith

end DifferentialGeometry.Geometry.Collapse
