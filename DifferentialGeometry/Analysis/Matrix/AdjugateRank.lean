module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace Matrix

variable {K : Type*} [Field K]

private lemma adjugate_fromBlocks_one_zero_eq_zero_iff (r k : ℕ) (hrk : 0 < r + k) :
    (Matrix.adjugate (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0
      (0 : Matrix (Fin k) (Fin k) K))) = 0 ↔ 2 ≤ k := by
  classical
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
    Matrix.adjugate_diagonal, Matrix.diagonal_eq_zero]
  constructor
  · intro h
    by_contra hk
    have hk1 : k ≤ 1 := by omega
    have hex : ∃ i : Fin r ⊕ Fin k,
        (∏ j ∈ Finset.univ.erase i,
          Sum.elim (fun _ : Fin r => (1 : K)) (fun _ : Fin k => 0) j) ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hr : 0 < r := by omega
        refine ⟨Sum.inl ⟨0, hr⟩, ?_⟩
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        cases j with
        | inl a => simp
        | inr a => exact absurd a.2 (by omega)
      · have hk1' : k = 1 := by omega
        subst hk1'
        refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        cases j with
        | inl a => simp
        | inr a =>
            have ha : (Sum.inr a : Fin r ⊕ Fin 1) = Sum.inr 0 := by
              congr
              exact Subsingleton.elim _ _
            rw [ha] at hj
            simp at hj
    obtain ⟨i, hi⟩ := hex
    exact hi (congrFun h i)
  · intro hk
    funext i
    change (∏ j ∈ Finset.univ.erase i,
      Sum.elim (fun _ : Fin r => (1 : K)) (fun _ : Fin k => 0) j) = (0 : K)
    rw [Finset.prod_eq_zero_iff]
    cases i with
    | inl a =>
        refine ⟨Sum.inr ⟨0, by omega⟩, ?_, by simp⟩
        simp
    | inr a =>
        obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card
          (by rw [Fintype.card_fin]; omega) a
        refine ⟨Sum.inr b, ?_, by simp⟩
        simp [hb]

private lemma adjugate_eq_zero_of_rank_le_sub_two {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n K)
    (h : A.rank ≤ Fintype.card n - 2) : A.adjugate = 0 := by
  classical
  let m := Fintype.card n - 1
  have hm : Fintype.card n = m + 1 := by omega
  let e : n ≃ Fin (m + 1) := (Fintype.equivFin n).trans (finCongr hm)
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) K := A.submatrix e.symm e.symm
  have hA' : A'.rank = A.rank := Matrix.rank_submatrix A e.symm e.symm
  have hzero' : A'.adjugate = 0 := by
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hdet : (A'.submatrix j.succAbove i.succAbove).det = 0 := by
      by_contra hdet
      have hrank := Matrix.rank_of_det_ne_zero hdet
      have hle := Matrix.rank_submatrix_le A' j.succAbove i.succAbove
      simp only [Fintype.card_fin] at hrank
      omega
    simp [hdet]
  have hsub : A'.adjugate = (A.adjugate).submatrix e.symm e.symm :=
    Matrix.adjugate_submatrix_equiv_self e.symm A
  ext i j
  have hzero : A'.adjugate (e i) (e j) = 0 := by
    simp [hzero']
  simpa [hsub] using hzero

private lemma rank_le_sub_two_of_adjugate_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n K) (h : A.adjugate = 0) :
    A.rank ≤ Fintype.card n - 2 := by
  classical
  by_contra hle
  have hge : Fintype.card n - 2 < A.rank := Nat.lt_of_not_ge hle
  have hrle : A.rank ≤ Fintype.card n := Matrix.rank_le_card_width A
  obtain ⟨V, U, e, hV, hU, hVAU⟩ := Matrix.exists_rank_normal_form A
  let B : Matrix n n K :=
    (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K) 0 0
      (0 : Matrix (Fin (Fintype.card n - A.rank))
        (Fin (Fintype.card n - A.rank)) K)).submatrix e e
  have hVAU' : (hV.unit : Matrix n n K) * A * (hU.unit : Matrix n n K) = B := by
    simpa [B, IsUnit.unit_spec] using hVAU
  have hBne : B.adjugate ≠ 0 := by
    intro hzero
    let B0 : Matrix (Fin A.rank ⊕ Fin (Fintype.card n - A.rank))
        (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) K :=
      Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K) 0 0
        (0 : Matrix (Fin (Fintype.card n - A.rank))
          (Fin (Fintype.card n - A.rank)) K)
    have hB0iff : B0.adjugate = 0 ↔ 2 ≤ Fintype.card n - A.rank :=
      adjugate_fromBlocks_one_zero_eq_zero_iff A.rank
        (Fintype.card n - A.rank) (by omega)
    have hBiff : B.adjugate = 0 ↔ B0.adjugate = 0 := by
      rw [show B = B0.submatrix e e from rfl, Matrix.adjugate_submatrix_equiv_self]
      constructor
      · intro hz
        ext i j
        have hz' := congrFun (congrFun hz (e.symm i)) (e.symm j)
        simpa using hz'
      · intro hz
        rw [hz]
        simp
    have hB0zero : B0.adjugate = 0 := hBiff.mp hzero
    have hk : 2 ≤ Fintype.card n - A.rank := hB0iff.mp hB0zero
    omega
  have hBzero : B.adjugate = 0 := by
    have hcongr := congrArg Matrix.adjugate hVAU'
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, h] at hcongr
    simpa using hcongr.symm
  exact hBne hBzero

theorem adjugate_eq_zero_iff_rank_le_sub_two {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n K) :
    A.adjugate = 0 ↔ A.rank ≤ Fintype.card n - 2 :=
  ⟨rank_le_sub_two_of_adjugate_eq_zero hn A, adjugate_eq_zero_of_rank_le_sub_two hn A⟩

end Matrix
