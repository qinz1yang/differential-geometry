module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Multilinear

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

theorem symmetric_contraction_comm
    (G H : ι → ι → R) (hG : ∀ a b, G a b = G b a)
    (hH : ∀ a b, H a b = H b a) (i j : ι) :
    (∑ k, (∑ a, G k a * H j a) * H k i) =
      ∑ k, (∑ a, G k a * H i a) * H k j := by
  classical
  calc
    (∑ k, (∑ a, G k a * H j a) * H k i)
        = ∑ k, ∑ a, (G k a * H j a) * H k i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ k, ∑ a, G k a * H a j * H i k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hH j a, hH k i]
    _ = ∑ a, ∑ k, G k a * H a j * H i k := by
          rw [Finset.sum_comm]
    _ = ∑ a, ∑ k, G a k * H i k * H a j := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hG k a]
          ring
    _ = ∑ a, (∑ k, G a k * H i k) * H a j := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ k, (∑ a, G k a * H i a) * H k j := rfl

end DifferentialGeometry.Analysis.Multilinear
