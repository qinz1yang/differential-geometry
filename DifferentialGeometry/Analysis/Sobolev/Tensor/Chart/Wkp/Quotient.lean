module

import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Real
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Section.Completeness

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem qCauchy_limit
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensorQuot (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n)) ≤
          ENNReal.ofReal ε) :
    ∃ v : WkpTensorQuot (I := I) (M := M) r s k p hp,
      Tendsto
        (fun n => wkpTensorQNorm (I := I) (M := M) r s k p hp
          (qsub (I := I) (M := M) r s k p hp (u n) v))
        atTop (𝓝 0) := by
  have hlt : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n)) <
          ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy (ε / 2) (by linarith)
    refine ⟨N, fun m n hm hn => lt_of_le_of_lt (hN m n hm hn) ?_⟩
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : (0 : ℝ) < ε)]
    linarith
  exact exists_tendsto_wkpTensorQNorm_sub_of_cauchy
    (I := I) (M := M) r s k hp hp_top u hlt

theorem qdist_limit
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (u : ℕ → WkpTensorQuot (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      qdist (I := I) (M := M) r s k p hp (u m) (u n) < ε) :
    ∃ v : WkpTensorQuot (I := I) (M := M) r s k p hp,
      Tendsto
        (fun n => qdist (I := I) (M := M) r s k p hp (u n) v)
        atTop (𝓝 0) := by
  have hq_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n)) <
          ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy ε hε
    refine ⟨N, ?_⟩
    intro m n hm hn
    have hlt := hN m n hm hn
    have hfinite : wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n)) ≠
          (⊤ : ℝ≥0∞) :=
      (qnorm_lt_top (I := I) (M := M) r s k hp
        (qsub (I := I) (M := M) r s k p hp (u m) (u n))).ne
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfinite).2 (by
      simpa only [qdist] using hlt)
  obtain ⟨v, hv⟩ :=
    exists_tendsto_wkpTensorQNorm_sub_of_cauchy
      (I := I) (M := M) r s k hp hp_top u hq_cauchy
  refine ⟨v, ?_⟩
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv
  change Filter.Tendsto
      (fun n => (wkpTensorQNorm (I := I) (M := M) r s k p hp
        (qsub (I := I) (M := M) r s k p hp (u n) v)).toReal)
      Filter.atTop _ at hreal
  exact hreal

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
