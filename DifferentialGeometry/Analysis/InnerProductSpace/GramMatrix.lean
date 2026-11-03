module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import DifferentialGeometry.Analysis.InnerProductSpace.GramSchmidt
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace Basis

theorem repr_eq_sum_inv_bilin_mul {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module ℝ F] (B : LinearMap.BilinForm ℝ F)
    (hBsymm : B.IsSymm) (hBpos : ∀ x : F, x ≠ 0 → 0 < B x x)
    (b : Module.Basis ι ℝ F) (v : F) (j : ι) :
    b.repr v j = ∑ k,
      (LinearMap.BilinForm.toMatrix b B)⁻¹ j k * B v (b k) := by
  classical
  let G : Matrix ι ι ℝ := LinearMap.BilinForm.toMatrix b B
  have hGpos : G.PosDef :=
    (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b B hBsymm).mp
      (fun x hx => by simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hBpos x hx)
  have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hGpos.det_pos)
  have hGmul : G.mulVec (b.repr v) = fun k => B v (b k) := by
    ext k
    rw [Matrix.mulVec, dotProduct]
    change (∑ j, G k j * b.repr v j) = B v (b k)
    simp only [G, LinearMap.BilinForm.toMatrix_apply]
    calc
      (∑ j, B (b k) (b j) * b.repr v j) =
          ∑ j, b.repr v j * B (b j) (b k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hBsymm.eq]
        ring
      _ = B (∑ j, b.repr v j • b j) (b k) := by
        rw [map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = B v (b k) := by rw [b.sum_repr]
  have hrepr : b.repr v = G⁻¹.mulVec (fun k => B v (b k)) := by
    rw [← hGmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGdet, Matrix.one_mulVec]
  rw [hrepr]
  rfl

theorem repr_eq_sum_inv_gram_mul_inner {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Module.Basis ι ℝ E) (v : E) (j : ι) :
    b.repr v j = ∑ k, (Matrix.gram ℝ (⇑b))⁻¹ j k * ⟪v, b k⟫_ℝ := by
  classical
  let B : LinearMap.BilinForm ℝ E := innerₗ (F := E)
  have hBsymm : B.IsSymm := ⟨fun x y => by simpa [B] using (real_inner_comm x y).symm⟩
  have hBpos : ∀ x : E, x ≠ 0 → 0 < B x x := fun x hx => real_inner_self_pos.mpr hx
  have h := repr_eq_sum_inv_bilin_mul (B := B) hBsymm hBpos b v j
  have hmatrix : LinearMap.BilinForm.toMatrix b B = Matrix.gram ℝ (⇑b) := by
    ext i j
    simp [B, LinearMap.BilinForm.toMatrix_apply, Matrix.gram_apply]
  simpa [hmatrix, B] using h

end Basis



section HaarAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem volume_image_toEuclidean_modelHaar (Y : Set E) :
    volume (toEuclidean (E := E) '' Y) = DifferentialGeometry.Integral.Measure.modelHaar Y := by
  rw [← DifferentialGeometry.Integral.Measure.map_toEuclidean_modelHaar_eq_volume (E := E)]
  exact ((toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.map_apply
    (μ := DifferentialGeometry.Integral.Measure.modelHaar (E := E)) _).trans
    (congrArg (fun Z : Set E => DifferentialGeometry.Integral.Measure.modelHaar Z)
      ((toEuclidean (E := E)).injective.preimage_image Y))

private theorem modelHaar_image_linearMap (f : E →ₗ[ℝ] E) (X : Set E) :
    DifferentialGeometry.Integral.Measure.modelHaar (f '' X) =
      ENNReal.ofReal |LinearMap.det f| * DifferentialGeometry.Integral.Measure.modelHaar X :=
  Measure.addHaar_image_linearMap (DifferentialGeometry.Integral.Measure.modelHaar (E := E)) f X

end HaarAux

theorem exists_linearMap_eq_inner_mul_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hGsym : ∀ v w, G v w = G w v)
    (hG : ∀ v, v ≠ 0 → 0 < G v v) :
    ∃ L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (∀ v, ‖L v‖ ^ 2 = G v v) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ X, MeasurableSet X →
        volume (L '' X) = ENNReal.ofReal d * DifferentialGeometry.Integral.Measure.modelHaar X := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  obtain ⟨e, hON, hspan⟩ :=
    gramSchmidt_orthonormal_of_pos_def_bilinear G hGsym hG b b.linearIndependent
  have hLIe : LinearIndependent ℝ e := GramSchmidt.orthonormal_linearIndependent G hON
  have hspan_top : (⊤ : Submodule ℝ E) ≤ Submodule.span ℝ (Set.range e) := by
    rw [hspan, b.span_eq]
  let eb : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.Basis.mk hLIe hspan_top
  have hmatrix : LinearMap.BilinForm.toMatrix eb G = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply]
    simpa [eb] using hON i j
  let Le : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    eb.equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := Le.toLinearMap
  have hL_coord (v : E) (i : Fin (Module.finrank ℝ E)) : L v i = eb.repr v i := by
    simp [L, Le]
  have hnorm (v : E) : ‖L v‖ ^ 2 = G v v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [show (∑ i, (L v i) ^ 2) = ∑ i, (eb.repr v i) ^ 2 from by
      refine Finset.sum_congr rfl fun i _ => by rw [hL_coord]]
    rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec (b := eb) G v v, hmatrix]
    simp [dotProduct, Matrix.mulVec, Matrix.one_apply, pow_two]
  let Ae : E ≃ₗ[ℝ] E := Le.trans (toEuclidean (E := E)).symm.toLinearEquiv
  let d : ℝ := |LinearMap.det Ae.toLinearMap|
  have hd : 0 < d := by
    rw [abs_pos]
    exact (LinearEquiv.isUnit_det' Ae).ne_zero
  refine ⟨L, hnorm, d, hd, ?_⟩
  intro X _
  have hL_image : L '' X = toEuclidean (E := E) '' (Ae.toLinearMap '' X) := by
    rw [← Set.image_comp]
    congr 1
    funext x
    simp [L, Le, Ae]
  rw [hL_image, volume_image_toEuclidean_modelHaar,
    modelHaar_image_linearMap]
