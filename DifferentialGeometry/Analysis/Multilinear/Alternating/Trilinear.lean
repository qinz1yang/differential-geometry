module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry
namespace Tensor
namespace Alternating

theorem trilinear_antisymm_of_coeff_antisymm
    {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis ι ℝ V) (R : ι → ι → ι → ι → ℝ)
    (hR : ∀ i j k l, R i j k l = -R i k j l) (v w u : V) :
    (∑ i, ∑ j, ∑ k, ∑ l, (e.repr u i * e.repr v j * e.repr w k * R i j k l) • e l) =
      -∑ i, ∑ j, ∑ k, ∑ l, (e.repr u i * e.repr w j * e.repr v k * R i j k l) • e l := by
  classical
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (∑ j, ∑ k, ∑ l,
        (e.repr u i * e.repr v j * e.repr w k * R i j k l) • e l)
        = ∑ j, ∑ k, ∑ l,
            -((e.repr u i * e.repr w k * e.repr v j * R i k j l) • e l) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hR i j k l]
          rw [show e.repr u i * e.repr v j * e.repr w k * -R i k j l =
              -(e.repr u i * e.repr w k * e.repr v j * R i k j l) by ring]
          rw [neg_smul]
    _ = ∑ k, ∑ j, ∑ l,
            -((e.repr u i * e.repr w k * e.repr v j * R i k j l) • e l) :=
          Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ l,
            -((e.repr u i * e.repr w j * e.repr v k * R i j k l) • e l) := rfl

end Alternating
end Tensor
end DifferentialGeometry
