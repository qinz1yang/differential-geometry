module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness

@[expose] public section

noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry.Analysis.Matrix

theorem contDiffAt_sqrt_det_smul_inv {n : ℕ} {A : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hA : 0 < A.det) :
    ContDiffAt ℝ ∞
      (fun B : _root_.Matrix (Fin n) (Fin n) ℝ => Real.sqrt B.det • B⁻¹) A := by
  have hdet : ContDiffAt ℝ ∞
      (fun B : _root_.Matrix (Fin n) (Fin n) ℝ => B.det) A :=
    (_root_.Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞
      (fun B : _root_.Matrix (Fin n) (Fin n) ℝ => Real.sqrt B.det) A :=
    hdet.sqrt hA.ne'
  have hinvEntry : ∀ i j : Fin n,
      ContDiffAt ℝ ∞ (fun B : _root_.Matrix (Fin n) (Fin n) ℝ => B⁻¹ i j) A := by
    intro i j
    exact DifferentialGeometry.Analysis.contDiffAt_inv_of_entries id
      (fun k l => contDiff_pi.mp (contDiff_pi.mp contDiff_id k) l) hA.ne' i j
  have hinv : ContDiffAt ℝ ∞
      (fun B : _root_.Matrix (Fin n) (Fin n) ℝ => B⁻¹) A :=
    contDiffAt_pi' fun i => contDiffAt_pi' fun j => hinvEntry i j
  exact hsqrt.smul hinv

end DifferentialGeometry.Analysis.Matrix
