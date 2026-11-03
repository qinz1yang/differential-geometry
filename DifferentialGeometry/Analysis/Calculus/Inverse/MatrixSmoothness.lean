module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant

@[expose] public section

noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry
namespace Analysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

open scoped Matrix.Norms.Elementwise in
theorem contDiff_det_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) :
    ContDiff ℝ ∞ (fun x => (N x).det) := by
  exact (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).comp
    (contDiff_pi.mpr fun i => contDiff_pi.mpr (hN i))

theorem contDiff_adjugate_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) (k l : Fin n) :
    ContDiff ℝ ∞ (fun x => (N x).adjugate k l) := by
  classical
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_det_of_entries (fun x => (N x).updateRow l (Pi.single k 1)) (fun a b => ?_)
  rcases eq_or_ne a l with h | h
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact hN a b

theorem contDiffAt_inv_of_entries (N : X → Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ a b : Fin n, ContDiff ℝ ∞ (fun x => N x a b)) {x₀ : X} (hx₀ : (N x₀).det ≠ 0)
    (k l : Fin n) :
    ContDiffAt ℝ ∞ (fun x => (N x)⁻¹ k l) x₀ := by
  have hcongr : (fun x => (N x)⁻¹ k l) = fun x => ((N x).det)⁻¹ * (N x).adjugate k l := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  exact ((contDiff_det_of_entries N hN).contDiffAt.inv hx₀).mul
    (contDiff_adjugate_of_entries N hN k l).contDiffAt

theorem contDiffOn_inv_of_entries
    {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {N : X → Matrix ι ι ℝ}
    (hN : ∀ i j : ι, ContDiffOn ℝ ∞ (fun x => N x i j) U)
    (hdet : ∀ x ∈ U, (N x).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ ∞ (fun x => (N x)⁻¹ i j) U := by
  classical
  have hmatrix : ContDiffOn ℝ ∞ (fun x => N x) U :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (hN a)
  have hdetcd : ContDiffOn ℝ ∞ (fun x => (N x).det) U :=
    (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).comp_contDiffOn hmatrix
  have hadj : ContDiffOn ℝ ∞ (fun x => (N x).adjugate i j) U := by
    have hupd : ∀ a b : ι,
        ContDiffOn ℝ ∞
          (fun x => (N x).updateRow j (Pi.single i 1) a b) U := by
      intro a b
      rcases eq_or_ne a j with h | h
      · subst h
        simp only [Matrix.updateRow_self]
        exact contDiffOn_const
      · simp only [Matrix.updateRow_ne h]
        exact hN a b
    have hdetupd : ContDiffOn ℝ ∞
        (fun x => ((N x).updateRow j (Pi.single i 1)).det) U :=
      (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).comp_contDiffOn
        (contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr (hupd a))
    simpa only [Matrix.adjugate_apply] using hdetupd
  refine ContDiffOn.congr ((hdetcd.inv hdet).mul hadj) ?_
  intro x hx
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp only [Pi.inv_apply]


end Analysis
end DifferentialGeometry

end
