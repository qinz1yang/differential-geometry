module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Diagonal

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem eq_smul_one_of_trace_div_card_le_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (h : ∀ i, A.trace / (Fintype.card ι : ℝ) ≤ hA.eigenvalues i) :
    A = (A.trace / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  classical
  let c : ℝ := A.trace / (Fintype.card ι : ℝ)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htrace : A.trace = ∑ i, hA.eigenvalues i := by
    simpa using hA.trace_eq_sum_eigenvalues
  have hsum : ∑ i, (hA.eigenvalues i - c) = 0 := by
    rw [Finset.sum_sub_distrib, ← htrace]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    rw [mul_div_cancel₀ A.trace hcard, sub_self]
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ hA.eigenvalues i - c := by
    intro i _
    exact sub_nonneg.mpr (h i)
  have hzero : ∀ i, hA.eigenvalues i = c := by
    intro i
    exact sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i))
  have heig : hA.eigenvalues = fun _ => c := funext hzero
  have hdiag : (Matrix.diagonal (fun _ : ι => c) : Matrix ι ι ℝ) = c • 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal, Matrix.smul_apply]
    · simp [Matrix.diagonal, Matrix.smul_apply, h]
  calc
    A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
    _ = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal (fun _ : ι => c)) := by
      rw [heig]
      rfl
    _ = c • (1 : Matrix ι ι ℝ) := by
      rw [Unitary.conjStarAlgAut_apply, hdiag, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
      rw [show (↑hA.eigenvectorUnitary : Matrix ι ι ℝ) * star ↑hA.eigenvectorUnitary = 1
        from Unitary.coe_mul_star_self hA.eigenvectorUnitary]

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.Matrix.PositiveSemidefinite

open _root_.Matrix in
theorem rank_two_posSemidef_with_null_vector_countermodel :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.PosSemidef ∧ A.rank = 2 ∧
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A.mulVec v ⬝ᵥ v = 0 := by
  refine ⟨Matrix.diagonal ![0, 1, 1], ?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
  · have hf : (Finset.univ.filter
        (fun i : Fin 3 => (![0, 1, 1] : Fin 3 → ℝ) i ≠ 0)) = {1, 2} := by
      ext i
      fin_cases i <;> simp
    rw [Matrix.rank_diagonal, Fintype.card_subtype, hf]
    decide
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h
      simpa using congrFun h 0
    · simp [Matrix.mulVec, dotProduct, Matrix.diagonal, Fin.sum_univ_three]

end DifferentialGeometry.Analysis.Matrix.PositiveSemidefinite
