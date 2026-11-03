module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.Affine

theorem exists_coprime_period_of_parallel_lattice_vectors
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Basis (Fin n) ℝ V) (u v : V)
    (hu : u ∈ Submodule.span ℤ (Set.range b))
    (hv : v ∈ Submodule.span ℤ (Set.range b)) (hu0 : u ≠ 0)
    (hpar : ∃ c : ℝ, v = c • u) :
    ∃ t ∈ Submodule.span ℤ (Set.range b), ∃ m k : ℤ,
      u = m • t ∧ v = k • t ∧ Int.gcd m k = 1 := by
  classical
  have huc (i : Fin n) : ∃ z : ℤ, b.repr u i = (z : ℝ) := by
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ u).mp hu i
    exact ⟨z, by simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hz.symm⟩
  have hvc (i : Fin n) : ∃ z : ℤ, b.repr v i = (z : ℝ) := by
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ v).mp hv i
    exact ⟨z, by simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hz.symm⟩
  choose cu hcu using huc
  choose cv hcv using hvc
  have hi : ∃ i : Fin n, b.repr u i ≠ 0 := by
    by_contra he
    apply hu0
    apply b.repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using not_not.mp ((not_exists.mp he) i)
  obtain ⟨i, hi⟩ := hi
  have ha : cu i ≠ 0 := by
    intro he
    exact hi (by rw [hcu i, he, Int.cast_zero])
  obtain ⟨c, hc⟩ := hpar
  have hratio : (cv i : ℝ) = c * (cu i : ℝ) := by
    rw [← hcv i, hc, map_smul, Finsupp.smul_apply, hcu i, smul_eq_mul]
  have hab : (cu i : ℝ) • v = (cv i : ℝ) • u := by
    rw [hc, smul_smul, hratio, mul_comm]
  have hgpos : 0 < Int.gcd (cu i) (cv i) := Int.gcd_pos_of_ne_zero_left (cv i) ha
  obtain ⟨m, k, hcop, hm, hk⟩ := Int.exists_gcd_one hgpos
  let d : ℝ := Int.gcd (cu i) (cv i)
  have hd : d ≠ 0 := by
    dsimp only [d]
    exact_mod_cast hgpos.ne'
  have hmkreal : (m : ℝ) • v = (k : ℝ) • u := by
    have he : d • ((m : ℝ) • v) = d • ((k : ℝ) • u) := by
      simp only [smul_smul]
      change ((Int.gcd (cu i) (cv i) : ℝ) * (m : ℝ)) • v =
        ((Int.gcd (cu i) (cv i) : ℝ) * (k : ℝ)) • u
      have hmc : (cu i : ℝ) = (m : ℝ) * Int.gcd (cu i) (cv i) := by exact_mod_cast hm
      have hkc : (cv i : ℝ) = (k : ℝ) * Int.gcd (cu i) (cv i) := by exact_mod_cast hk
      rw [mul_comm _ (m : ℝ), mul_comm _ (k : ℝ), ← hmc, ← hkc]
      exact hab
    have hz : d • ((m : ℝ) • v - (k : ℝ) • u) = 0 := by rw [smul_sub, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hd)
  have hmk : m • v = k • u := by
    simpa only [Int.cast_smul_eq_zsmul ℝ] using hmkreal
  let A := Int.gcdA m k
  let B := Int.gcdB m k
  let t := A • u + B • v
  have ht : t ∈ Submodule.span ℤ (Set.range b) :=
    (Submodule.span ℤ (Set.range b)).add_mem
      ((Submodule.span ℤ (Set.range b)).smul_mem A hu)
      ((Submodule.span ℤ (Set.range b)).smul_mem B hv)
  have hBez : m * A + k * B = 1 := by
    simpa only [A, B, hcop, Nat.cast_one] using (Int.gcd_eq_gcd_ab m k).symm
  have hmt : m • t = u := by
    change m • (A • u + B • v) = u
    rw [smul_add, smul_comm m A u, smul_comm m B v, hmk]
    rw [smul_smul, smul_smul, ← add_smul, mul_comm A m, mul_comm B k, hBez, one_smul]
  have hkt : k • t = v := by
    change k • (A • u + B • v) = v
    rw [smul_add, smul_comm k A u, smul_comm k B v, ← hmk]
    rw [smul_smul, smul_smul, ← add_smul, mul_comm A m, mul_comm B k, hBez, one_smul]
  exact ⟨t, ht, m, k, hmt.symm, hkt.symm, hcop⟩

end DifferentialGeometry.Geometry.Affine
