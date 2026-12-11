module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace exteriorPower

open scoped BigOperators

def pairIndex : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)

private def pairFinset (i : Fin 3) : Finset (Fin 3) :=
  {(pairIndex i).1, (pairIndex i).2}

private theorem pairFinset_card (i : Fin 3) : (pairFinset i).card = 2 := by
  fin_cases i <;> decide

private def pairFun (i : Fin 3) : Set.powersetCard (Fin 3) 2 :=
  ⟨pairFinset i, pairFinset_card i⟩

private theorem pairFun_injective : Function.Injective pairFun := by
  decide

private theorem pairFun_surjective : Function.Surjective pairFun := by
  intro s
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.2
  fin_cases x <;> fin_cases y
  · exact (hxy rfl).elim
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    rw [hs]
    decide
  · refine ⟨1, ?_⟩
    apply Subtype.ext
    rw [hs]
    decide
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    rw [hs]
    decide
  · exact (hxy rfl).elim
  · refine ⟨2, ?_⟩
    apply Subtype.ext
    rw [hs]
    decide
  · refine ⟨1, ?_⟩
    apply Subtype.ext
    rw [hs]
    decide
  · refine ⟨2, ?_⟩
    apply Subtype.ext
    rw [hs]
    decide
  · exact (hxy rfl).elim


private def pairEquiv : Fin 3 ≃ Set.powersetCard (Fin 3) 2 :=
  Equiv.ofBijective pairFun
    (show Function.Bijective pairFun from ⟨pairFun_injective, pairFun_surjective⟩)


private theorem pair01_orderEmb_zero (h : ({0, 1} : Finset (Fin 3)).card = 2) :
    ({0, 1} : Finset (Fin 3)).orderEmbOfFin h 0 = 0 := by
  have hEq := Finset.orderEmbOfFin_unique (s := ({0, 1} : Finset (Fin 3))) h
    (f := fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 1)
    (fun i => by fin_cases i <;> simp)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  rw [← hEq]
  rfl

private theorem pair01_orderEmb_one (h : ({0, 1} : Finset (Fin 3)).card = 2) :
    ({0, 1} : Finset (Fin 3)).orderEmbOfFin h 1 = 1 := by
  have hEq := Finset.orderEmbOfFin_unique (s := ({0, 1} : Finset (Fin 3))) h
    (f := fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 1)
    (fun i => by fin_cases i <;> simp)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  rw [← hEq]
  rfl

private theorem pair02_orderEmb_zero (h : ({0, 2} : Finset (Fin 3)).card = 2) :
    ({0, 2} : Finset (Fin 3)).orderEmbOfFin h 0 = 0 := by
  have hEq := Finset.orderEmbOfFin_unique (s := ({0, 2} : Finset (Fin 3))) h
    (f := fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2)
    (fun i => by fin_cases i <;> simp)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  rw [← hEq]
  rfl

private theorem pair02_orderEmb_one (h : ({0, 2} : Finset (Fin 3)).card = 2) :
    ({0, 2} : Finset (Fin 3)).orderEmbOfFin h 1 = 2 := by
  have hEq := Finset.orderEmbOfFin_unique (s := ({0, 2} : Finset (Fin 3))) h
    (f := fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2)
    (fun i => by fin_cases i <;> simp)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  rw [← hEq]
  rfl

private theorem pair12_orderEmb_zero (h : ({1, 2} : Finset (Fin 3)).card = 2) :
    ({1, 2} : Finset (Fin 3)).orderEmbOfFin h 0 = 1 := by
  have hEq := Finset.orderEmbOfFin_unique (s := ({1, 2} : Finset (Fin 3))) h
    (f := fun i : Fin 2 => if i = 0 then (1 : Fin 3) else 2)
    (fun i => by fin_cases i <;> simp)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  rw [← hEq]
  rfl

private theorem pair12_orderEmb_one (h : ({1, 2} : Finset (Fin 3)).card = 2) :
    ({1, 2} : Finset (Fin 3)).orderEmbOfFin h 1 = 2 := by
  have hEq := Finset.orderEmbOfFin_unique (s := ({1, 2} : Finset (Fin 3))) h
    (f := fun i : Fin 2 => if i = 0 then (1 : Fin 3) else 2)
    (fun i => by fin_cases i <;> simp)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)
  rw [← hEq]
  rfl

private theorem orderEmb_pairFinset_zero (j : Fin 3)
    {h : pairFinset j ∈ Set.powersetCard (Fin 3) 2} :
    (pairFinset j).orderEmbOfFin h 0 = (pairIndex j).1 := by
  fin_cases j
  · exact pair01_orderEmb_zero h
  · exact pair02_orderEmb_zero h
  · exact pair12_orderEmb_zero h

private theorem orderEmb_pairFinset_one (j : Fin 3)
    {h : pairFinset j ∈ Set.powersetCard (Fin 3) 2} :
    (pairFinset j).orderEmbOfFin h 1 = (pairIndex j).2 := by
  fin_cases j
  · exact pair01_orderEmb_one h
  · exact pair02_orderEmb_one h
  · exact pair12_orderEmb_one h

theorem exists_wedge_coordinates {K : Type*} [Field K] (z : Fin 3 → K) :
    ∃ a b : Fin 3 → K, ∀ i : Fin 3,
      a (pairIndex i).1 * b (pairIndex i).2 -
        a (pairIndex i).2 * b (pairIndex i).1 = z i := by
  by_cases h₀ : z 0 = 0
  · by_cases h₁ : z 1 = 0
    · refine ⟨![0, 1, 0], ![0, 0, z 2], ?_⟩
      intro i
      fin_cases i <;> simp [pairIndex, h₀, h₁]
    · refine ⟨![1, z 2 / z 1, 0], ![0, 0, z 1], ?_⟩
      intro i
      fin_cases i <;> simp [pairIndex, h₀, h₁]
  · refine ⟨![1, 0, -(z 2 / z 0)], ![0, z 0, z 1], ?_⟩
    intro i
    fin_cases i <;> simp [pairIndex, h₀]

theorem exists_eq_ιMulti_of_finrank_eq_three {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : Module.finrank K V = 3)
    (ω : ⋀[K]^2 V) :
    ∃ a b : V, ω = exteriorPower.ιMulti K 2 ![a, b] := by
  let b : Module.Basis (Fin 3) K V := Module.finBasisOfFinrankEq K V hV
  let z : Fin 3 → K := fun i => (b.exteriorPower 2).repr ω (pairEquiv i)
  obtain ⟨a₀, b₀, hab⟩ := exists_wedge_coordinates z
  let a : V := b.equivFun.symm a₀
  let bb : V := b.equivFun.symm b₀
  have ha (i : Fin 3) : b.repr a i = a₀ i :=
    congrFun (b.equivFun.apply_symm_apply a₀) i
  have hb (i : Fin 3) : b.repr bb i = b₀ i :=
    congrFun (b.equivFun.apply_symm_apply b₀) i
  have hω : ω = ∑ i : Fin 3, z i • b.exteriorPower 2 (pairEquiv i) := by
    conv_lhs => rw [← (b.exteriorPower 2).sum_repr ω]
    rw [← pairEquiv.sum_comp]
  refine ⟨a, bb, ?_⟩
  rw [hω]
  apply (b.exteriorPower 2).ext_elem
  intro s
  obtain ⟨j, rfl⟩ := pairEquiv.surjective s
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [Finset.sum_eq_single j]
  · rw [(b.exteriorPower 2).repr_self_apply]
    rw [basis_repr_apply, ιMultiDual_apply_ιMulti]
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      pairEquiv, Equiv.ofBijective_apply, pairFun,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, Module.Basis.coord_apply, ha, hb]
    rw [orderEmb_pairFinset_zero (j := j), orderEmb_pairFinset_one (j := j)]
    simpa only [smul_eq_mul, mul_one] using (hab j).symm
  · intro i _ hij
    rw [(b.exteriorPower 2).repr_self_apply]
    simp [hij]
  · simp


end exteriorPower
