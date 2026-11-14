module

public import DifferentialGeometry.Geometry.Metric.CompactDoublePatch
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

open DifferentialGeometry.Geometry.Neck.StandardCap
open DifferentialGeometry.RicciFlow.StandardCap

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck.StandardCap

abbrev CompactDoubleCoreCharts.E3 := EuclideanSpace ℝ (Fin 3)
abbrev CompactDoubleCoreCharts.E4 := EuclideanSpace ℝ (Fin 4)
abbrev CompactDoubleCoreCharts.S3 := Metric.sphere (0 : CompactDoubleCoreCharts.E4) 1

def compactDoubleCorePartialDiffeomorph (north : CompactDoubleCoreCharts.S3) (R : ℝ) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) CompactDoubleCoreCharts.E3 CompactDoubleCoreCharts.S3 ∞ := by
  let Φ := compactDoubleCapPartialDiffeomorph north R
  have hsrc : Metric.ball (0 : CompactDoubleCoreCharts.E3) (R - 2) ⊆ Φ.source := by
    change Metric.ball (0 : CompactDoubleCoreCharts.E3) (R - 2) ⊆ Metric.ball 0 (R + 1)
    exact _root_.Metric.ball_subset_ball (by linarith)
  exact PartialDiffeomorph.ofOpenPartialHomeomorphRestr
    Φ.toOpenPartialHomeomorph
    (Metric.ball 0 (R - 2)) Metric.isOpen_ball hsrc
    (Φ.contMDiffOn_toFun.mono hsrc)
    (Φ.contMDiffOn_invFun.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact Φ.map_source' (hsrc hx)))

theorem compactDoubleCorePartialDiffeomorph_apply
    (north : CompactDoubleCoreCharts.S3) (R : ℝ) (x : CompactDoubleCoreCharts.E3) :
    compactDoubleCorePartialDiffeomorph north R x =
      compactDoubleCapMap north R x := by
  rw [← PartialDiffeomorph.toFun'_toOpenPartialHomeomorph]
  change compactDoubleCapPartialDiffeomorph north R x = compactDoubleCapMap north R x
  exact compactDoubleCapPartialDiffeomorph_apply north R x

theorem compactDoubleCorePartialDiffeomorph_symm_apply
    (north : CompactDoubleCoreCharts.S3) (R : ℝ) (p : CompactDoubleCoreCharts.S3) :
    (compactDoubleCorePartialDiffeomorph north R).symm p =
      (compactDoubleCapPartialDiffeomorph north R).symm p := rfl

theorem compactDoubleCorePartialDiffeomorph_source
    (north : CompactDoubleCoreCharts.S3) (R : ℝ) :
    (compactDoubleCorePartialDiffeomorph north R).source =
      Metric.ball 0 (R - 2) := rfl

theorem compactDoubleCorePartialDiffeomorph_target
    (north : CompactDoubleCoreCharts.S3) (R : ℝ) :
    (compactDoubleCorePartialDiffeomorph north R).target =
      compactDoubleCapMap north R '' Metric.ball 0 (R - 2) := by
  change compactDoubleCapPartialDiffeomorph north R '' Metric.ball 0 (R - 2) =
    compactDoubleCapMap north R '' Metric.ball 0 (R - 2)
  apply Set.image_congr
  intro x _
  exact compactDoubleCapPartialDiffeomorph_apply north R x

theorem compactDoubleCorePartialDiffeomorph_mfderiv
    (north : CompactDoubleCoreCharts.S3) (R : ℝ) (x : CompactDoubleCoreCharts.E3) :
    mfderiv (𝓡 3) (𝓡 3) (compactDoubleCorePartialDiffeomorph north R) x =
      mfderiv (𝓡 3) (𝓡 3) (compactDoubleCapMap north R) x := by
  have h : (compactDoubleCorePartialDiffeomorph north R : CompactDoubleCoreCharts.E3 →
      CompactDoubleCoreCharts.S3) = compactDoubleCapMap north R := by
    funext y
    exact compactDoubleCorePartialDiffeomorph_apply north R y
  rw [h]

theorem compactDoubleCorePartialDiffeomorph_truncation_pullback
    (north : CompactDoubleCoreCharts.S3) (R : ℝ)
    (hR : max transitionEnd 2 + 2 ≤ R)
    (g : SmoothRiemannianMetric (𝓡 3) CompactDoubleCoreCharts.E3)
    (x : CompactDoubleCoreCharts.E3)
    (hx : x ∈ (compactDoubleCorePartialDiffeomorph north R).source)
    (v w : CompactDoubleCoreCharts.E3) :
    (compactDoubleTruncationMetric north R hR g).inner
      (compactDoubleCorePartialDiffeomorph north R x)
      (mfderiv (𝓡 3) (𝓡 3)
        (compactDoubleCorePartialDiffeomorph north R) x v)
      (mfderiv (𝓡 3) (𝓡 3)
        (compactDoubleCorePartialDiffeomorph north R) x w) =
      g.inner x v w := by
  have hn : ‖x‖ < R - 2 := by
    simpa only [compactDoubleCorePartialDiffeomorph_source,
      Metric.mem_ball, dist_zero_right] using hx
  exact compactDoubleTruncationMetric_cap_pullback_core
    north R hR g x hn.le v w

end DifferentialGeometry.Geometry.Neck.StandardCap
