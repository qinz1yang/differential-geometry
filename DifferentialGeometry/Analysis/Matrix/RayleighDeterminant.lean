module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sqrt_pow_le_sqrt_det
    {A : Matrix ι ι ℝ} {a : ℝ}
    (hA : A.PosSemidef)
    (ha : 0 ≤ a)
    (heig : ∀ i, a ≤ hA.isHermitian.eigenvalues i) :
    Real.sqrt (a ^ Fintype.card ι) ≤ Real.sqrt A.det := by
  have hprod :
      a ^ Fintype.card ι ≤ ∏ i, hA.isHermitian.eigenvalues i := by
    have hprod_const :
        (∏ _ : ι, a) ≤ ∏ i, hA.isHermitian.eigenvalues i :=
      Finset.prod_le_prod₀ (fun _ _ => ha) (fun i _ => heig i)
    simpa using hprod_const
  have hdet : a ^ Fintype.card ι ≤ A.det := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    exact hprod
  exact Real.sqrt_le_sqrt hdet

lemma eigenvalues_ge_of_rayleigh
    {A : Matrix ι ι ℝ} {a : ℝ}
    (hA : A.IsHermitian)
    (hray : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 →
      a ≤ RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec A ⇑v))) :
    ∀ i, a ≤ hA.eigenvalues i := by
  intro i
  rw [hA.eigenvalues_eq i]
  exact hray (hA.eigenvectorBasis i) (hA.eigenvectorBasis.norm_eq_one i)

lemma sqrt_pow_le_sqrt_det_of_rayleigh
    {A : Matrix ι ι ℝ} {a : ℝ}
    (hA : A.PosSemidef)
    (ha : 0 ≤ a)
    (hray : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 →
      a ≤ RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec A ⇑v))) :
    Real.sqrt (a ^ Fintype.card ι) ≤ Real.sqrt A.det :=
  sqrt_pow_le_sqrt_det (A := A) hA ha
    (eigenvalues_ge_of_rayleigh hA.isHermitian hray)

end Matrix
