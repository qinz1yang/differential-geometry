module

public import Mathlib.Topology.MetricSpace.GromovProduct
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.GromovProduct

@[expose] public section

set_option autoImplicit false

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

theorem abs_gromovProduct_sub_le (o o' x y : X) :
    |gromovProduct o x y - gromovProduct o' x y| ≤ dist o o' := by
  have h1 : |dist o x - dist o' x| ≤ dist o o' := abs_dist_sub_le o o' x
  have h2 : |dist o y - dist o' y| ≤ dist o o' := abs_dist_sub_le o o' y
  rw [abs_le] at h1 h2
  unfold gromovProduct
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Metric
