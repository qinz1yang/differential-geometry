module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace Module.Basis

theorem det_cons_last_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℝ V) (a : ℝ) :
    b.det (Fin.cons (b (Fin.last n)) (fun i : Fin n => a • b (Fin.castSucc i))) =
      (-1 : ℝ) ^ n * a ^ n := by
  classical
  let σ : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm
  let c : Fin (n + 1) → ℝ := fun i => Fin.cases 1 (fun _ => a) i
  have hσ_zero : σ 0 = Fin.last n := by
    dsimp [σ]
    rw [Equiv.symm_apply_eq]
    simp
  have hσ_succ (i : Fin n) : σ (Fin.succ i) = Fin.castSucc i := by
    dsimp [σ]
    rw [Equiv.symm_apply_eq]
    exact (finRotate_of_lt (n := n) i.isLt).symm
  have hframe :
      Fin.cons (b (Fin.last n)) (fun i : Fin n => a • b (Fin.castSucc i)) =
        fun i => c i • b (σ i) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero, hσ_zero]
      simp [c]
    · intro i
      rw [Fin.cons_succ, hσ_succ]
      simp [c]
  rw [hframe, AlternatingMap.map_smul_univ]
  change (∏ i : Fin (n + 1), c i) • b.det (b ∘ σ) = (-1 : ℝ) ^ n * a ^ n
  rw [AlternatingMap.map_perm, b.det_self]
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ n := by
    dsimp [σ]
    rw [Equiv.Perm.sign_symm, sign_finRotate]
    simp
  rw [hsign, Units.smul_def]
  simp [c, Fin.prod_univ_succ, smul_eq_mul]
  ring

end Module.Basis
