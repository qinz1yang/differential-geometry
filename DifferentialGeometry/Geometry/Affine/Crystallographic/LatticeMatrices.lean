module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Module

namespace DifferentialGeometry.Geometry.Affine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_intMatrix_of_finite_latticeIsometry (b : Basis ι ℝ V)
    (L : Submodule ℤ V) (hb : L = Submodule.span ℤ (Set.range b))
    (A : V ≃ₗᵢ[ℝ] V) (hA : Set.MapsTo A L L) (hfin : IsOfFinOrder A)
    (hpos : 0 < LinearMap.det A.toLinearMap) :
    ∃ M : Matrix ι ι ℤ, M.map (Int.castRingHom ℝ) =
      LinearMap.toMatrix b b A.toLinearMap ∧ M.det = 1 ∧
      ∃ z : ℤ, LinearMap.trace ℝ V A.toLinearMap = z := by
  classical
  have hentry (i j : ι) :
      ∃ z : ℤ, LinearMap.toMatrix b b A.toLinearMap i j = z := by
    have hbj : b j ∈ L := hb ▸ Submodule.subset_span ⟨j, rfl⟩
    have hmem : A (b j) ∈ L := hA hbj
    have hc := (b.mem_span_iff_repr_mem ℤ (A (b j))).mp (hb.symm ▸ hmem) i
    obtain ⟨z, hz⟩ := hc
    refine ⟨z, ?_⟩
    rw [LinearMap.toMatrix_apply]
    change b.repr (A (b j)) i = (z : ℝ)
    simpa only [algebraMap_int_eq, Int.coe_castRingHom] using hz.symm
  choose entries hAint using hentry
  let M : Matrix ι ι ℤ := entries
  have hcast : M.map (Int.castRingHom ℝ) =
      LinearMap.toMatrix b b A.toLinearMap := by
    ext i j
    exact (hAint i j).symm
  let rho : (V ≃ₗᵢ[ℝ] V) →* Matrix ι ι ℝ :=
    { toFun := fun L => LinearMap.toMatrix b b L.toLinearMap
      map_one' := by
        change LinearMap.toMatrix b b (1 : V →ₗ[ℝ] V) = 1
        exact LinearMap.toMatrix_one b
      map_mul' := by
        intro L K
        change LinearMap.toMatrix b b (L.toLinearMap * K.toLinearMap) = _
        exact LinearMap.toMatrix_mul b L.toLinearMap K.toLinearMap }
  let delta := Matrix.detMonoidHom.comp rho
  have hlin : A ^ orderOf A = 1 := pow_orderOf_eq_one A
  have hp : delta A ^ orderOf A = 1 := by
    rw [← map_pow, hlin, map_one]
  have hvalue (L : V ≃ₗᵢ[ℝ] V) : delta L = LinearMap.det L.toLinearMap :=
    LinearMap.det_toMatrix b L.toLinearMap
  rw [hvalue] at hp
  have hdet : LinearMap.det A.toLinearMap = 1 :=
    (pow_eq_one_iff_of_nonneg hpos.le hfin.orderOf_pos.ne').mp hp
  refine ⟨M, hcast, ?_, M.trace, ?_⟩
  · have hd : (M.det : ℝ) = 1 := by
      rw [Int.cast_det]
      change (M.map (Int.castRingHom ℝ)).det = 1
      rw [hcast, LinearMap.det_toMatrix, hdet]
    exact_mod_cast hd
  · rw [LinearMap.trace_eq_matrix_trace ℝ b, ← hcast]
    exact (AddMonoidHom.map_trace (Int.castRingHom ℝ) M).symm

end DifferentialGeometry.Geometry.Affine
