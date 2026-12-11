module

public import DifferentialGeometry.Analysis.Calculus.Inequalities.Elementary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject.Defs
public import DifferentialGeometry.Analysis.Calculus.SelectionScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem CutoffParameters.rescale_eval (p : CutoffParameters) (μ : ℝ) (hμ : 0 < μ) (T : ℝ) :
    (p.rescale μ hμ).delta (T / μ) = p.delta T ∧
    (p.rescale μ hμ).neckRadius (T / μ) = p.neckRadius T / Real.sqrt μ ∧
    (p.rescale μ hμ).protectedRadius (T / μ) = p.protectedRadius T / Real.sqrt μ := by
  simp only [Topology.CutoffParameters.rescale, mul_div_cancel₀ T hμ.ne', and_self]

namespace OrientedThreeStage.IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private local instance _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.stageSecondCountable_P6N : SecondCountableTopology P.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_scale {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck g δ k) :
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck h hg N).scale = N.scale := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_scale (L : G.TerminalLimitMetric) {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    (L.rescaleNeck N μ hμ).scale = μ * N.scale :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_scale _ _ (N.rescale μ hμ)

end OrientedThreeStage.IncomingSlab

namespace RetainedCoreHistory

theorem eventually_rescaled_scalar_ge {P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℕ → ℝ}
    (G : ∀ n, (P n).IncomingSlab (a n) (s n)) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {t r : ℕ → ℝ}
    (σ : ℕ → ℝ) (y : ∀ n, (P n).Carrier) (hμ : ∀ n, 0 < a₀ + σ n)
    (hQ : ∀ n, 0 < (G n).flow.scalar (σ n) (y n))
    (hσ : ∀ n, t n - r n ^ 2 / 2 ≤ σ n) (hr : ∀ n, r n ^ 2 ≤ t n)
    (htQ : Tendsto (fun n => t n * (G n).flow.scalar (σ n) (y n)) atTop atTop) (Λ : ℝ) :
    ∀ᶠ n in atTop, Λ ≤ ((G n).rescale (a₀ + σ n) (hμ n)).flow.scalar (σ n / (a₀ + σ n)) (y n) ∧
      ((G n).rescale (a₀ + σ n) (hμ n)).flow.scalar (σ n / (a₀ + σ n)) (y n) *
          (σ n / (a₀ + σ n)) = (G n).flow.scalar (σ n) (y n) * σ n := by
  have hage := DifferentialGeometry.Analysis.tendsto_age_mul_of_selection ha₀ hQ hσ hr htQ
  filter_upwards [hage.eventually_ge_atTop Λ] with n hn
  refine ⟨?_, rescale_scalar_mul_time (G n) _ (hμ n) (σ n) (y n)⟩
  rw [rescale_scalar, mul_div_cancel₀ _ (hμ n).ne']
  exact hn

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
