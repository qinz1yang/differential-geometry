module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace DifferentialGeometry.Topology.Manifold

universe u v

theorem not_supported_equiv_swap {ι : Type u} {M : Type v}
    (J : ι → M ≃ M) (V : ι → Set M) (x : ι → M) {i j : ι}
    (hij : i ≠ j) (hne : x i ≠ x j)
    (hfix : ∀ k y, y ∉ V k → J k y = y)
    (_hdisj : ∀ k l, k ≠ l → Disjoint (V k) (V l))
    (hx : ∀ k l, k ≠ l → x k ∉ V l) :
    ¬ (J i (x i) = x j ∧ J j (x j) = x i) := by
  rintro ⟨hi, hj⟩
  have hfixj : J j (x i) = x i := hfix j (x i) (hx i j hij)
  have hcomp : J j (J i (x i)) = J j (x i) := by rw [hi, hj, hfixj]
  have hsame : J i (x i) = x i := (J j).injective hcomp
  have heq : x i = x j := hsame.symm.trans hi
  exact hne heq

end DifferentialGeometry.Topology.Manifold
