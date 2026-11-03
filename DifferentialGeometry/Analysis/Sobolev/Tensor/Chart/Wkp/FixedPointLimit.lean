module

public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Quotient
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem qfixed_limit
    (r s k : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (P : WkpTensorQuot (I := I) (M := M) r s k p hp →
      WkpTensorQuot (I := I) (M := M) r s k p hp)
    (L : ℝ) (hLip : ∀ a b,
      qdist (I := I) (M := M) r s k p hp (P a) (P b) ≤
        L * qdist (I := I) (M := M) r s k p hp a b)
    (u : ℕ → WkpTensorQuot (I := I) (M := M) r s k p hp)
    (hu : ∀ n, P (u n) = u n)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      qdist (I := I) (M := M) r s k p hp (u m) (u n) < ε) :
    ∃ v : WkpTensorQuot (I := I) (M := M) r s k p hp,
      Tendsto
          (fun n => qdist (I := I) (M := M) r s k p hp (u n) v)
          atTop (𝓝 0) ∧
        P v = v := by
  obtain ⟨v, hv⟩ :=
    qdist_limit (I := I) (M := M) r s k hp hp_top u h_cauchy
  refine ⟨v, hv, ?_⟩
  let d := qdist (I := I) (M := M) r s k p hp
  have hbound : ∀ n, d (P v) v ≤ (L + 1) * d (u n) v := by
    intro n
    calc
      d (P v) v ≤ d (P v) (P (u n)) + d (P (u n)) v :=
        qdist_triangle (I := I) (M := M) r s k hp
          (P v) (P (u n)) v
      _ = d (P v) (P (u n)) + d (u n) v := by
        rw [hu n]
      _ ≤ L * d v (u n) + d (u n) v :=
        add_le_add_left (hLip v (u n)) (d (u n) v)
      _ = (L + 1) * d (u n) v := by
        rw [show d v (u n) = d (u n) v from
          qdist_symm (I := I) (M := M) r s k hp v (u n)]
        rw [add_mul, one_mul]
  have hscaled :
      Tendsto (fun n => (L + 1) * d (u n) v) atTop (𝓝 0) := by
    have hconst :
        Tendsto (fun _ : ℕ => L + 1) atTop (𝓝 (L + 1)) :=
      tendsto_const_nhds
    simpa only [mul_zero] using hconst.mul hv
  have hle : d (P v) v ≤ 0 :=
    ge_of_tendsto hscaled (Eventually.of_forall hbound)
  have heq : d (P v) v = 0 :=
    le_antisymm hle
      (qdist_nonneg (I := I) (M := M) r s k hp (P v) v)
  exact (qdist_eq_zero (I := I) (M := M) r s k hp (P v) v).mp heq

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
