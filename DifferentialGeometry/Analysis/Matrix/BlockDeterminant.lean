module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Matrix

theorem det_columnBlock_mul_det_rowBlock_eq_det_mul_det_gram
    {N ℓ : ℕ} (hℓN : ℓ ≤ N) (A : Matrix (Fin ℓ) (Fin N) ℝ)
    (SL : Fin ℓ → Fin N → ℝ) (SR : Fin (N - ℓ) → Fin N → ℝ)
    (hASR : ∀ i, A.mulVec (SR i) = 0) :
    (Matrix.of (fun (i : Fin N) (j : Fin N) => if h : (j : ℕ) < ℓ then SL ⟨j, h⟩ i
      else SR ⟨(j : ℕ) - ℓ, Nat.sub_lt_sub_right (Nat.le_of_not_gt h) j.isLt⟩ i)).det *
    (Matrix.of (fun (i : Fin N) (j : Fin N) => if h : (i : ℕ) < ℓ then A ⟨i, h⟩ j
      else SR ⟨(i : ℕ) - ℓ, Nat.sub_lt_sub_right (Nat.le_of_not_gt h) i.isLt⟩ j)).det =
    (Matrix.of (fun (i : Fin ℓ) (j : Fin ℓ) => A.mulVec (SL j) i)).det *
    (Matrix.of (fun (i : Fin (N - ℓ)) (j : Fin (N - ℓ)) => SR i ⬝ᵥ SR j)).det := by
  classical
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    if h : (j : ℕ) < ℓ then SL ⟨j, h⟩ i
    else SR ⟨(j : ℕ) - ℓ, by
        have hj := j.isLt
        omega⟩ i
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    if h : (i : ℕ) < ℓ then A ⟨i, h⟩ j
    else SR ⟨(i : ℕ) - ℓ, by
        have hi := i.isLt
        omega⟩ j
  let Q : Matrix (Fin ℓ) (Fin ℓ) ℝ := Matrix.of fun i j => A.mulVec (SL j) i
  let G : Matrix (Fin (N - ℓ)) (Fin (N - ℓ)) ℝ := Matrix.of fun i j => SR i ⬝ᵥ SR j
  let C : Matrix (Fin (N - ℓ)) (Fin ℓ) ℝ := Matrix.of fun a b => SR a ⬝ᵥ SL b
  let e : Fin N ≃ Fin ℓ ⊕ Fin (N - ℓ) :=
    (finCongr (by omega : N = ℓ + (N - ℓ))).trans finSumFinEquiv.symm
  have hre : Matrix.reindex e e (B * L) = Matrix.fromBlocks Q 0 C G := by
    have hBr1 : ∀ (i : Fin N) (a : Fin ℓ), (i : ℕ) = a →
        (fun k => B i k) = A ⟨a, by omega⟩ := by
      intro i a hia
      funext k
      have hi : (i : ℕ) < ℓ := by omega
      have hia' : (⟨(i : ℕ), hi⟩ : Fin ℓ) = a := Fin.ext hia
      simp only [B, Matrix.of_apply, hi, ↓reduceDIte, hia']
    have hBr2 : ∀ (i : Fin N) (a : Fin (N - ℓ)), (i : ℕ) = ℓ + a →
        (fun k => B i k) = SR a := by
      intro i a hia
      funext k
      have hi : ¬ (i : ℕ) < ℓ := by omega
      simp only [B, Matrix.of_apply, hi, ↓reduceDIte]
      have hb : (⟨(i : ℕ) - ℓ, by omega⟩ : Fin (N - ℓ)) = a :=
        Fin.ext (by simp only; omega)
      rw [hb]
    have hLc1 : ∀ (j : Fin N) (b : Fin ℓ), (j : ℕ) = b →
        (fun k => L k j) = SL b := by
      intro j b hjb
      funext k
      have hj : (j : ℕ) < ℓ := by omega
      simp only [L, Matrix.of_apply, hj, ↓reduceDIte]
      have hb : (⟨(j : ℕ), hj⟩ : Fin ℓ) = b := Fin.ext hjb
      rw [hb]
    have hLc2 : ∀ (j : Fin N) (b : Fin (N - ℓ)), (j : ℕ) = ℓ + b →
        (fun k => L k j) = SR b := by
      intro j b hjb
      funext k
      have hj : ¬ (j : ℕ) < ℓ := by omega
      simp only [L, Matrix.of_apply, hj, ↓reduceDIte]
      have hb : (⟨(j : ℕ) - ℓ, by omega⟩ : Fin (N - ℓ)) = b :=
        Fin.ext (by simp only; omega)
      rw [hb]
    have hmul : ∀ i j, (B * L) i j =
        (fun k => B i k) ⬝ᵥ (fun k => L k j) := fun i j => rfl
    have hv1 : ∀ a : Fin ℓ, ((e.symm (Sum.inl a) : Fin N) : ℕ) = a := fun a => by
      simp [e]
    have hv2 : ∀ a : Fin (N - ℓ), ((e.symm (Sum.inr a) : Fin N) : ℕ) = ℓ + a :=
      fun a => by simp [e]
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hBr1 _ a (hv1 a),
        hLc1 _ b (hv1 b), Matrix.fromBlocks_apply₁₁]
      rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hBr1 _ a (hv1 a),
        hLc2 _ b (hv2 b), Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact congrFun (hASR b) _
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hBr2 _ a (hv2 a),
        hLc1 _ b (hv1 b), Matrix.fromBlocks_apply₂₁]
      rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hBr2 _ a (hv2 a),
        hLc2 _ b (hv2 b), Matrix.fromBlocks_apply₂₂]
      rfl
  have h1 := congrArg Matrix.det hre
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul] at h1
  change L.det * B.det = Q.det * G.det
  rw [mul_comm, h1]

end Matrix
