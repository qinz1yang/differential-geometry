import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import DifferentialGeometry.Geometry.Metric.LinearAlgebra.OrthogonalFixedVector
import DifferentialGeometry.Geometry.Exponential.Flat.OrthogonalOrderThree
import DifferentialGeometry.Geometry.Affine.Crystallographic.Involution

set_option autoImplicit false

noncomputable section

open Module
open scoped BigOperators

namespace DifferentialGeometry.Geometry.Affine

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem det_eq_one_of_pos (L : E3 ≃ₗᵢ[ℝ] E3)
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

private theorem fixedVector_uniqueLine_of_involution (L : E3 ≃ₗᵢ[ℝ] E3)
    (hp : L ^ 2 = 1) (hne : L ≠ 1) (hpos : 0 < LinearMap.det L.toLinearMap)
    (q v : E3) (hq : q ≠ 0) (hfixq : L q = q) (hfixv : L v = v) :
    ∃ a : ℝ, v = a • q := by
  obtain ⟨q₀, hq₀, huniq⟩ :=
    DifferentialGeometry.Geometry.OrthogonalThree.fixedSpace_finrank_one_of_involution
      L hp hne hpos
  obtain ⟨a, ha⟩ := huniq q hfixq
  obtain ⟨b, hb⟩ := huniq v hfixv
  have ha0 : a ≠ 0 := by
    intro hz
    apply hq
    rw [ha, hz, zero_smul]
  refine ⟨b / a, ?_⟩
  rw [hb, ha, smul_smul, div_mul_cancel₀ b ha0]

private theorem cube_trace_pair (L : E3 ≃ₗᵢ[ℝ] E3) (hp : L ^ 3 = 1)
    (hne : L ≠ 1) (hpos : 0 < LinearMap.det L.toLinearMap) :
    LinearMap.trace ℝ E3 L.toLinearMap = 0 ∧
      LinearMap.trace ℝ E3 (L ^ 2).toLinearMap = 0 := by
  classical
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap
  have hlin : L.toLinearMap ^ 3 = 1 :=
    congrArg (fun K : E3 ≃ₗᵢ[ℝ] E3 => K.toLinearMap) hp
  have hA3 : A ^ 3 = 1 := by
    change (LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap) ^ 3 = 1
    rw [LinearMap.toMatrix_pow, hlin, LinearMap.toMatrix_one]
  have hu := L.toMatrix_mem_unitaryGroup e e
  have horth : A.transpose * A = 1 := by
    have hs := Unitary.star_mul_self_of_mem hu
    change (LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap).transpose *
      LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap = 1
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hs
  have hdetpos : 0 < A.det := by
    change 0 < (LinearMap.toMatrix e.toBasis e.toBasis L.toLinearMap).det
    rw [LinearMap.det_toMatrix]
    exact hpos
  have hdet : A.det = 1 :=
    (pow_eq_one_iff_of_nonneg hdetpos.le (by decide : (3 : ℕ) ≠ 0)).mp
      (by rw [← Matrix.det_pow, hA3, Matrix.det_one])
  have hAn : A ≠ 1 := by
    intro he
    apply hne
    have hl : L.toLinearMap = 1 :=
      (LinearMap.toMatrix e.toBasis e.toBasis).injective
        (he.trans (LinearMap.toMatrix_one e.toBasis).symm)
    apply LinearIsometryEquiv.ext
    intro x
    exact congrArg (fun f : E3 →ₗ[ℝ] E3 => f x) hl
  have htrA : A.trace = 0 :=
    DifferentialGeometry.Geometry.FlatSurface.orthogonal_nontrivial_cube_trace
      A horth hdet hA3 hAn
  have htrace : LinearMap.trace ℝ E3 L.toLinearMap = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
    exact htrA
  have htrace2 : LinearMap.trace ℝ E3 (L ^ 2).toLinearMap = 0 := by
    have hl2 : (L ^ 2).toLinearMap = L.toLinearMap ^ 2 := rfl
    rw [hl2, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, ← LinearMap.toMatrix_pow]
    exact (DifferentialGeometry.Geometry.FlatSurface.orthogonal_cube_trace_square
      A horth hA3).trans htrA
  exact ⟨htrace, htrace2⟩

private theorem fixedVector_uniqueLine_of_cube (L : E3 ≃ₗᵢ[ℝ] E3) (hp : L ^ 3 = 1)
    (hne : L ≠ 1) (hpos : 0 < LinearMap.det L.toLinearMap) (q v : E3)
    (hq : q ≠ 0) (hfixq : L q = q) (hfixv : L v = v) : ∃ a : ℝ, v = a • q := by
  classical
  obtain ⟨htrace, htrace2⟩ := cube_trace_pair L hp hne hpos
  have horder : orderOf L = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hp) with h | h
    · exact False.elim (hne (orderOf_eq_one_iff.mp h))
    · exact h
  have hf : IsOfFinOrder L := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hp⟩
  let H := Subgroup.zpowers L
  let instFinite : Finite H := finite_zpowers.mpr hf
  let instFintype : Fintype H := Fintype.ofFinite H
  let rho : Representation ℝ H E3 :=
    { toFun := fun g => g.val.toLinearMap
      map_one' := rfl
      map_mul' := by intro g h; rfl }
  have hcard : Nat.card H = 3 := (Nat.card_zpowers L).trans horder
  let instInverse : Invertible (Nat.card H : ℝ) :=
    invertibleOfNonzero (by rw [hcard]; norm_num)
  have htraceOne : LinearMap.trace ℝ E3 (1 : E3 ≃ₗᵢ[ℝ] E3).toLinearMap = 3 := by
    change LinearMap.trace ℝ E3 (1 : E3 →ₗ[ℝ] E3) = 3
    simp [LinearMap.trace_one]
  have hsum : (∑ g : H, Representation.character rho g) = 3 := by
    have he : (∑ g : H, Representation.character rho g) =
        ∑ i : Fin (orderOf L), LinearMap.trace ℝ E3 (L ^ (i : ℕ)).toLinearMap := by
      symm
      exact Fintype.sum_equiv (finEquivZPowers hf) _ _ (by intro i; rfl)
    rw [he, horder, Fin.sum_univ_three]
    norm_num [htrace, htrace2, htraceOne, LinearMap.trace_one]
  have hrank : finrank ℝ (Representation.invariants rho) = 1 := by
    have he := Representation.card_inv_mul_sum_char_eq_finrank rho
    rw [hcard, hsum] at he
    norm_num at he
    exact_mod_cast he.symm
  let g0 : H := ⟨L, Subgroup.mem_zpowers L⟩
  have hg0 : ∀ x : H, x ∈ Subgroup.zpowers g0 := by
    intro x
    obtain ⟨n, hn⟩ := x.property
    refine ⟨n, ?_⟩
    apply Subtype.ext
    exact hn
  have hqm : q ∈ Representation.invariants rho :=
    (Representation.mem_invariants_iff_of_forall_mem_zpowers rho g0 hg0 q).mpr hfixq
  have hvm : v ∈ Representation.invariants rho :=
    (Representation.mem_invariants_iff_of_forall_mem_zpowers rho g0 hg0 v).mpr hfixv
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hrank hqm hq] at hvm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvm
  exact ⟨a, ha.symm⟩

theorem finrank_fixedSpace_eq_one_of_order_mem
    (L : E3 ≃ₗᵢ[ℝ] E3)
    (ho : orderOf L = 2 ∨ orderOf L = 3 ∨ orderOf L = 4 ∨ orderOf L = 6)
    (hpos : 0 < LinearMap.det L.toLinearMap) :
    finrank ℝ (LinearMap.ker (L.toLinearMap - LinearMap.id)) = 1 := by
  have hne : L ≠ 1 := by
    intro he
    rcases ho with h | h | h | h <;> simp [he] at h
  have hdet : LinearMap.det L.toLinearMap = 1 := det_eq_one_of_pos L hpos
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  have hdet_ne : LinearMap.det L.toLinearMap ≠ (-1 : ℝ) ^ Module.finrank ℝ E3 := by
    rw [hdet, hfin]
    norm_num
  obtain ⟨q, hqnorm, hfixq⟩ := exists_unit_fixed_vector_of_det_ne L hdet_ne
  have hq : q ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hqnorm
    norm_num at hqnorm
  have huniq : ∀ v : E3, L v = v → ∃ a : ℝ, v = a • q := by
    intro v hfixv
    rcases ho with h2 | h3 | h4 | h6
    · have hp : L ^ 2 = 1 := by simpa only [h2] using pow_orderOf_eq_one L
      exact fixedVector_uniqueLine_of_involution L hp hne hpos q v hq hfixq hfixv
    · have hp : L ^ 3 = 1 := by simpa only [h3] using pow_orderOf_eq_one L
      exact fixedVector_uniqueLine_of_cube L hp hne hpos q v hq hfixq hfixv
    · have hp : (L ^ 2) ^ 2 = 1 := by
        rw [← pow_mul]
        simpa only [h4] using pow_orderOf_eq_one L
      have hne2 : L ^ 2 ≠ 1 := by
        intro he
        have hd := orderOf_dvd_of_pow_eq_one he
        rw [h4] at hd
        norm_num at hd
      have hpos2 : 0 < LinearMap.det (L ^ 2).toLinearMap := by
        change 0 < LinearMap.det (L.toLinearMap ^ 2)
        rw [map_pow]
        exact pow_pos hpos 2
      have hq2 : (L ^ 2) q = q := by
        change L (L q) = q
        rw [hfixq, hfixq]
      have hv2 : (L ^ 2) v = v := by
        change L (L v) = v
        rw [hfixv, hfixv]
      exact fixedVector_uniqueLine_of_involution (L ^ 2) hp hne2 hpos2
        q v hq hq2 hv2
    · have hp : (L ^ 2) ^ 3 = 1 := by
        rw [← pow_mul]
        simpa only [h6] using pow_orderOf_eq_one L
      have hne2 : L ^ 2 ≠ 1 := by
        intro he
        have hd := orderOf_dvd_of_pow_eq_one he
        rw [h6] at hd
        norm_num at hd
      have hpos2 : 0 < LinearMap.det (L ^ 2).toLinearMap := by
        change 0 < LinearMap.det (L.toLinearMap ^ 2)
        rw [map_pow]
        exact pow_pos hpos 2
      have hq2 : (L ^ 2) q = q := by
        change L (L q) = q
        rw [hfixq, hfixq]
      have hv2 : (L ^ 2) v = v := by
        change L (L v) = v
        rw [hfixv, hfixv]
      exact fixedVector_uniqueLine_of_cube (L ^ 2) hp hne2 hpos2 q v hq hq2 hv2
  have hker : LinearMap.ker (L.toLinearMap - LinearMap.id) =
      Submodule.span ℝ {q} := by
    apply le_antisymm
    · intro v hv
      have hfix : L v = v := by
        have hh := LinearMap.mem_ker.mp hv
        exact sub_eq_zero.mp (by simpa using hh)
      obtain ⟨a, ha⟩ := huniq v hfix
      rw [ha]
      exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact LinearMap.mem_ker.mpr (by simp [hfixq])
  rw [hker, finrank_span_singleton hq]

end DifferentialGeometry.Geometry.Affine
