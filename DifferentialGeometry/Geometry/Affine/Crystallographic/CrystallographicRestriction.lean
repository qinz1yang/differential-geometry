module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Order
public import Mathlib.Tactic.IntervalCases
public import DifferentialGeometry.Geometry.Metric.LinearAlgebra.OrthogonalFixedVector
public import DifferentialGeometry.Geometry.Exponential.Flat.OrthogonalTraceEnds

public section

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.Affine.Crystallographic

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem trace_bounds_of_fixed_vector (L : E3 ≃ₗᵢ[ℝ] E3) (q : E3) (hq : q ≠ 0)
    (hfix : L q = q) :
    -1 ≤ LinearMap.trace ℝ E3 L.toLinearMap ∧
      LinearMap.trace ℝ E3 L.toLinearMap ≤ 3 := by
  classical
  let u := ‖q‖⁻¹ • q
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  have hLu : L u = u := by simp only [u, map_smul, hfix]
  let v : Fin 3 → E3 := Pi.single 0 u
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    have hi : i.val = 0 := i.property
    simpa [v, Set.domRestrict, hi] using hu
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = u := by simpa [v] using hb 0 (by simp)
  have hfirst : inner ℝ (b 0) (L (b 0)) = 1 := by
    rw [hb0, hLu, real_inner_self_eq_norm_sq, hu]
    norm_num
  have hnorm (i : Fin 3) : ‖L (b i)‖ = 1 := (L.norm_map (b i)).trans (b.norm_eq_one i)
  have hlow (i : Fin 3) : -1 ≤ inner ℝ (b i) (L (b i)) :=
    neg_one_le_real_inner_of_norm_eq_one (b.norm_eq_one i) (hnorm i)
  have hhigh (i : Fin 3) : inner ℝ (b i) (L (b i)) ≤ 1 :=
    real_inner_le_one_of_norm_eq_one (b.norm_eq_one i) (hnorm i)
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three]
  change -1 ≤ inner ℝ (b 0) (L (b 0)) + inner ℝ (b 1) (L (b 1)) +
      inner ℝ (b 2) (L (b 2)) ∧
    inner ℝ (b 0) (L (b 0)) + inner ℝ (b 1) (L (b 1)) +
      inner ℝ (b 2) (L (b 2)) ≤ 3
  rw [hfirst]
  constructor <;> linarith [hlow 1, hlow 2, hhigh 1, hhigh 2]

theorem linearIsometryEquiv_det_eq_one_of_pos (L : E3 ≃ₗᵢ[ℝ] E3)
    (hpos : 0 < LinearMap.det L.toLinearMap) : LinearMap.det L.toLinearMap = 1 := by
  classical
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap
  have hu := L.toMatrix_mem_unitaryGroup e e
  have hdetu : A.det ∈ unitary ℝ := Matrix.det_of_mem_unitary hu
  have hsq : A.det ^ 2 = 1 := by
    simpa only [pow_two, star_trivial] using hdetu.1
  have hposA : 0 < A.det := by
    change 0 < (LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap).det
    rw [LinearMap.det_toMatrix]
    exact hpos
  rcases (sq_eq_one_iff.mp hsq) with h | h
  · rw [← LinearMap.det_toMatrix e.toBasis]
    exact h
  · exfalso
    rw [h] at hposA
    norm_num at hposA

private theorem exists_integer_matrix_of_map_lattice
    (L : E3 ≃ₗᵢ[ℝ] E3) (b : Basis (Fin 3) ℝ E3)
    (hL : Submodule.map (L.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range b)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      A.map (Int.castRingHom ℝ) = LinearMap.toMatrix b b L.toLinearMap ∧
        ∃ z : ℤ, LinearMap.trace ℝ E3 L.toLinearMap = z := by
  classical
  have hentry (i j : Fin 3) :
      ∃ z : ℤ, LinearMap.toMatrix b b L.toLinearMap i j = z := by
    have hbmem : b j ∈ Submodule.span ℤ (Set.range b) :=
      Submodule.subset_span ⟨j, rfl⟩
    have hmem : L (b j) ∈ Submodule.span ℤ (Set.range b) := by
      rw [← hL]
      exact Submodule.mem_map.mpr ⟨b j, hbmem, rfl⟩
    have hc := (b.mem_span_iff_repr_mem ℤ (L (b j))).mp hmem i
    obtain ⟨z, hz⟩ := hc
    refine ⟨z, ?_⟩
    rw [LinearMap.toMatrix_apply]
    change b.repr (L (b j)) i = (z : ℝ)
    simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hz.symm
  choose entries hA using hentry
  let A : Matrix (Fin 3) (Fin 3) ℤ := entries
  have hcast : A.map (Int.castRingHom ℝ) =
      LinearMap.toMatrix b b L.toLinearMap := by
    ext i j
    exact (hA i j).symm
  refine ⟨A, hcast, A.trace, ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℝ b, ← hcast]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℝ) A).symm

theorem trace_cases_of_lattice
    (L : E3 ≃ₗᵢ[ℝ] E3) (b : Basis (Fin 3) ℝ E3)
    (hL : Submodule.map (L.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range b))
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    LinearMap.trace ℝ E3 L.toLinearMap = -1 ∨
      LinearMap.trace ℝ E3 L.toLinearMap = 0 ∨
      LinearMap.trace ℝ E3 L.toLinearMap = 1 ∨
      LinearMap.trace ℝ E3 L.toLinearMap = 2 ∨
      LinearMap.trace ℝ E3 L.toLinearMap = 3 := by
  obtain ⟨A, hcast, z, hz⟩ := exists_integer_matrix_of_map_lattice L b hL
  have hdet : LinearMap.det L.toLinearMap = 1 := linearIsometryEquiv_det_eq_one_of_pos L hpos
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  have hdet_ne : LinearMap.det L.toLinearMap ≠ (-1 : ℝ) ^ Module.finrank ℝ E3 := by
    rw [hdet, hfin]
    norm_num
  obtain ⟨q, hqnorm, hfixq⟩ := exists_unit_fixed_vector_of_det_ne L hdet_ne
  have hq : q ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hqnorm
    norm_num at hqnorm
  have hbounds := DifferentialGeometry.Geometry.Affine.Crystallographic.trace_bounds_of_fixed_vector L q hq hfixq
  rw [hz] at hbounds
  have hlo : (-1 : ℤ) ≤ z := by exact_mod_cast hbounds.1
  have hhi : z ≤ (3 : ℤ) := by exact_mod_cast hbounds.2
  have hcases : z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases hcases with h | h | h | h | h <;> simp [hz, h]

theorem orderOf_cases_of_lattice
    (L : E3 ≃ₗᵢ[ℝ] E3) (b : Basis (Fin 3) ℝ E3)
    (hL : Submodule.map (L.toLinearMap.restrictScalars ℤ) (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range b))
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    orderOf L = 1 ∨ orderOf L = 2 ∨ orderOf L = 3 ∨
      orderOf L = 4 ∨ orderOf L = 6 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let rho : (E3 ≃ₗᵢ[ℝ] E3) →* Matrix (Fin 3) (Fin 3) ℝ :=
    { toFun := fun K => LinearMap.toMatrix e.toBasis e.toBasis K.toLinearMap
      map_one' := by
        change LinearMap.toMatrix e.toBasis e.toBasis (1 : E3 →ₗ[ℝ] E3) = 1
        exact LinearMap.toMatrix_one e.toBasis
      map_mul' := by
        intro K T
        change LinearMap.toMatrix e.toBasis e.toBasis (K.toLinearMap * T.toLinearMap) = _
        exact LinearMap.toMatrix_mul e.toBasis K.toLinearMap T.toLinearMap }
  have hrho : Function.Injective rho := by
    intro K T h
    have he := (LinearMap.toMatrix e.toBasis e.toBasis).injective h
    apply LinearIsometryEquiv.ext
    intro x
    exact congrArg (fun f : E3 →ₗ[ℝ] E3 => f x) he
  have hu := L.toMatrix_mem_unitaryGroup e e
  have ho : (rho L).transpose * rho L = 1 := by
    have hs := Unitary.star_mul_self_of_mem hu
    change (LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap).transpose *
      LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap = 1
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hs
  have hdL : LinearMap.det L.toLinearMap = 1 := linearIsometryEquiv_det_eq_one_of_pos L hpos
  have hdet : (rho L).det = 1 := by
    change (LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap).det = 1
    rw [LinearMap.det_toMatrix]
    exact hdL
  have htrace : (rho L).trace = LinearMap.trace ℝ E3 L.toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ e.toBasis L.toLinearMap).symm
  have hpow (n : ℕ) (h : rho L ^ n = 1) : L ^ n = 1 := by
    apply hrho
    rw [map_pow, map_one]
    exact h
  have hcases : (rho L).trace = -1 ∨ (rho L).trace = 0 ∨
      (rho L).trace = 1 ∨ (rho L).trace = 2 ∨ (rho L).trace = 3 := by
    rw [htrace]
    exact trace_cases_of_lattice L b hL hpos
  have hpower : L = 1 ∨ L ^ 2 = 1 ∨ L ^ 3 = 1 ∨ L ^ 4 = 1 ∨ L ^ 6 = 1 := by
    rcases hcases with h | h | h | h | h
    · right; left
      exact hpow 2
        (DifferentialGeometry.Geometry.Exponential.Flat.orthogonal_trace_neg_one_sq _ ho hdet h)
    · right; right; left
      exact hpow 3
        (DifferentialGeometry.Geometry.Exponential.Flat.orthogonal_trace_zero_pow _ ho hdet h)
    · right; right; right; left
      exact hpow 4
        (DifferentialGeometry.Geometry.Exponential.Flat.orthogonal_trace_one_pow _ ho hdet h)
    · right; right; right; right
      exact hpow 6
        (DifferentialGeometry.Geometry.Exponential.Flat.orthogonal_trace_two_pow _ ho hdet h)
    · left
      apply hrho
      rw [map_one]
      exact DifferentialGeometry.Geometry.Exponential.Flat.orthogonal_trace_three_eq_one _ ho h
  have aux (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) (hp : L ^ n = 1) :
      orderOf L = 1 ∨ orderOf L = 2 ∨ orderOf L = 3 ∨
        orderOf L = 4 ∨ orderOf L = 6 := by
    have hdiv := orderOf_dvd_of_pow_eq_one hp
    have hnpos : 0 < n := by rcases hn with h | h | h | h <;> omega
    have hkpos := Nat.pos_of_dvd_of_pos hdiv hnpos
    have hkle : orderOf L ≤ 6 := by
      have hle := Nat.le_of_dvd hnpos hdiv
      rcases hn with h | h | h | h <;> omega
    rcases hn with rfl | rfl | rfl | rfl <;>
      generalize hk : orderOf L = k at hdiv hkpos hkle ⊢ <;>
      interval_cases k <;> norm_num at hdiv <;> norm_num
  rcases hpower with h | h | h | h | h
  · simp [h]
  · exact aux 2 (by decide) h
  · exact aux 3 (by decide) h
  · exact aux 4 (by decide) h
  · exact aux 6 (by decide) h

end DifferentialGeometry.Geometry.Affine.Crystallographic
