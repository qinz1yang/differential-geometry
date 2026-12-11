module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ContinuousLinearMap

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem finset_sum_mul_sq_le_sum_sq_mul_sum_sq (B : ι → κ → ℝ) (A : κ → μ → ℝ) :
    (∑ i, ∑ k, (∑ j, B i j * A j k) ^ 2) ≤
      (∑ i, ∑ j, (B i j) ^ 2) * (∑ j, ∑ k, (A j k) ^ 2) := by
  classical
  have hrow : ∀ i : ι,
      (∑ k, (∑ j, B i j * A j k) ^ 2) ≤
        (∑ j, (B i j) ^ 2) * (∑ j, ∑ k, (A j k) ^ 2) := by
    intro i
    calc
      (∑ k, (∑ j, B i j * A j k) ^ 2) ≤
          ∑ k, (∑ j, (B i j) ^ 2) * (∑ j, (A j k) ^ 2) := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            exact Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
              (fun j => B i j) (fun j => A j k)
      _ = (∑ j, (B i j) ^ 2) * (∑ j, ∑ k, (A j k) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    (∑ i, ∑ k, (∑ j, B i j * A j k) ^ 2) ≤
        ∑ i, (∑ j, (B i j) ^ 2) * (∑ j, ∑ k, (A j k) ^ 2) :=
          Finset.sum_le_sum (fun i _ => hrow i)
    _ = (∑ i, ∑ j, (B i j) ^ 2) * (∑ j, ∑ k, (A j k) ^ 2) := by
          rw [Finset.sum_mul]

variable {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def frobeniusNormSq (A : U →L[ℝ] V) : ℝ :=
  ∑ i, ∑ j, (⟪stdOrthonormalBasis ℝ V j, A (stdOrthonormalBasis ℝ U i)⟫ : ℝ) ^ 2

theorem frobeniusNormSq_comp_le (A : V →L[ℝ] W) (B : U →L[ℝ] V) :
    frobeniusNormSq (A.comp B) ≤ frobeniusNormSq A * frobeniusNormSq B := by
  classical
  let bU := stdOrthonormalBasis ℝ U
  let bV := stdOrthonormalBasis ℝ V
  let bW := stdOrthonormalBasis ℝ W
  let Bmat : Fin (Module.finrank ℝ U) → Fin (Module.finrank ℝ V) → ℝ :=
    fun i j => (⟪bV j, B (bU i)⟫ : ℝ)
  let Amat : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ W) → ℝ :=
    fun j k => (⟪bW k, A (bV j)⟫ : ℝ)
  have hcomp : ∀ i k,
      (⟪bW k, (A.comp B) (bU i)⟫ : ℝ) = ∑ j, Bmat i j * Amat j k := by
    intro i k
    have hB : B (bU i) = ∑ j, Bmat i j • bV j := by
      symm
      simpa [Bmat] using bV.sum_repr' (B (bU i))
    calc
      (⟪bW k, (A.comp B) (bU i)⟫ : ℝ) = (⟪bW k, A (B (bU i))⟫ : ℝ) := rfl
      _ = (⟪bW k, A (∑ j, Bmat i j • bV j)⟫ : ℝ) := by rw [hB]
      _ = (⟪bW k, ∑ j, Bmat i j • A (bV j)⟫ : ℝ) := by
            rw [map_sum]
            simp only [map_smul]
      _ = ∑ j, Bmat i j * (⟪bW k, A (bV j)⟫ : ℝ) := by
            rw [inner_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [inner_smul_right]
      _ = ∑ j, Bmat i j * Amat j k := rfl
  calc
    frobeniusNormSq (A.comp B) =
        ∑ i, ∑ k, (⟪bW k, (A.comp B) (bU i)⟫ : ℝ) ^ 2 := by
          rfl
    _ = ∑ i, ∑ k, (∑ j, Bmat i j * Amat j k) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [hcomp i k]
    _ ≤ (∑ i, ∑ j, (Bmat i j) ^ 2) * (∑ j, ∑ k, (Amat j k) ^ 2) :=
          finset_sum_mul_sq_le_sum_sq_mul_sum_sq Bmat Amat
    _ = frobeniusNormSq B * frobeniusNormSq A := by
          simp [frobeniusNormSq, bU, bV, bW, Bmat, Amat]
    _ = frobeniusNormSq A * frobeniusNormSq B := by ring

end ContinuousLinearMap

end
