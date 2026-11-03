module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Algebra.Group

theorem exists_mod_mul_sub (p : ℕ) (hp : 0 < p) {q a b : ℤ}
    (hb : (p : ℤ) * b - a * q = 1) (n : ℤ) :
    ∃ r : ℕ, r < p ∧ ∃ Q : ℤ, n = -(r : ℤ) * q + (p : ℤ) * (n * b - Q * q) := by
  let r : ℕ := Int.toNat ((n * a) % (p : ℤ))
  let Q : ℤ := (n * a) / (p : ℤ)
  have hp' : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hr0 : 0 ≤ (n * a) % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have hcast : (r : ℤ) = (n * a) % (p : ℤ) := Int.toNat_of_nonneg hr0
  have hrlt : r < p := by
    have h1 : (r : ℤ) < (p : ℤ) := by
      rw [hcast]
      exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h1
  have hdiv : n * a = (p : ℤ) * Q + (r : ℤ) := by
    have h := Int.mul_ediv_add_emod (n * a) (p : ℤ)
    rw [hcast]
    linarith
  refine ⟨r, hrlt, Q, ?_⟩
  calc
    n = n * ((p : ℤ) * b - a * q) := by rw [hb, mul_one]
    _ = (p : ℤ) * (n * b) - q * (n * a) := by ring
    _ = (p : ℤ) * (n * b) - q * ((p : ℤ) * Q + (r : ℤ)) := by rw [hdiv]
    _ = -(r : ℤ) * q + (p : ℤ) * (n * b - Q * q) := by ring

end DifferentialGeometry.Topology.Algebra.Group
