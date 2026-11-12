module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

def sphMoeb (a z : ℂ) : ℂ := (z - a) / (1 + conj a * z)

theorem one_add_conj_mul_self_ne_sph (a : ℂ) : 1 + conj a * a ≠ 0 := by
  rw [← Complex.normSq_eq_conj_mul_self]
  have := Complex.normSq_nonneg a
  intro h
  have h' := congrArg Complex.re h
  simp only [add_re, one_re, ofReal_re, zero_re] at h'
  linarith

theorem one_add_mul_conj_ne_sph {a b : ℂ} (h : 1 + conj a * b ≠ 0) : 1 + a * conj b ≠ 0 := by
  intro h'
  apply h
  have := congrArg conj h'
  simpa [mul_comm] using this

theorem one_add_conj_sphMoeb_mul {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0)
    (h2 : 1 + conj a * b ≠ 0) :
    1 + conj (sphMoeb a b) * sphMoeb a z =
      (1 + conj a * a) * (1 + conj b * z) / ((1 + a * conj b) * (1 + conj a * z)) := by
  have h2' := one_add_mul_conj_ne_sph h2
  unfold sphMoeb
  rw [map_div₀, map_sub, map_add, map_one, map_mul, Complex.conj_conj, div_mul_div_comm,
    add_div' _ _ _ (mul_ne_zero h2' h1)]
  congr 1
  ring

theorem sphMoeb_comp {a b z : ℂ} (h1 : 1 + conj a * z ≠ 0) (h2 : 1 + conj a * b ≠ 0)
    (h3 : 1 + conj b * z ≠ 0) :
    sphMoeb (sphMoeb a b) (sphMoeb a z) = sphMoeb b z * ((1 + a * conj b) / (1 + conj a * b)) := by
  have h2' := one_add_mul_conj_ne_sph h2
  have ha := one_add_conj_mul_self_ne_sph a
  have hd := one_add_conj_sphMoeb_mul h1 h2
  have n : sphMoeb a z - sphMoeb a b =
      (1 + conj a * a) * (z - b) / ((1 + conj a * z) * (1 + conj a * b)) := by
    unfold sphMoeb
    rw [div_sub_div _ _ h1 h2]
    congr 1
    ring
  rw [sphMoeb, hd, n, div_div_div_eq, sphMoeb, div_mul_div_comm]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero ha h3))
    (mul_ne_zero h3 h2)]
  ring

end Complex
