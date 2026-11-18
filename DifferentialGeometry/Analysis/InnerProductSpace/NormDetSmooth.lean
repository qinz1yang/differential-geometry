module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem normDet_comp_subtype_eq_sqrt_det_gram (S : Submodule ℝ E) (A : E →L[ℝ] E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S) :
    (A.toLinearMap.comp S.subtype).normDet =
      Real.sqrt (Matrix.gram ℝ (fun i => (A.toLinearMap.comp S.subtype) (b i))).det := by
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg (A.toLinearMap.comp S.subtype))]
  congr 1
  simpa using LinearMap.normDet_sq_eq_det_gram (A.toLinearMap.comp S.subtype) b

omit [FiniteDimensional ℝ E] in
theorem contDiff_gram_det_comp_subtype (S : Submodule ℝ E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S) :
    ContDiff ℝ 1 (fun A : E →L[ℝ] E =>
      (Matrix.gram ℝ (fun i => (A.toLinearMap.comp S.subtype) (b i))).det) := by
  change ContDiff ℝ 1 (fun A : E →L[ℝ] E =>
    (Matrix.of (fun i j : Fin (Module.finrank ℝ S) =>
      inner ℝ (A ((b i : S) : E)) (A ((b j : S) : E)))).det)
  have hentry : ∀ i j : Fin (Module.finrank ℝ S), ContDiff ℝ 1 (fun A : E →L[ℝ] E =>
      inner ℝ (A ((b i : S) : E)) (A ((b j : S) : E))) := by
    intro i j
    exact ContDiff.inner (𝕜 := ℝ)
      ((ContinuousLinearMap.apply ℝ E ((b i : S) : E)).contDiff (n := 1))
      ((ContinuousLinearMap.apply ℝ E ((b j : S) : E)).contDiff (n := 1))
  have hM : ContDiff ℝ 1 (fun A : E →L[ℝ] E =>
      (fun i j : Fin (Module.finrank ℝ S) =>
        inner ℝ (A ((b i : S) : E)) (A ((b j : S) : E)))) := by
    rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro j
    exact hentry i j
  have hdet : ContDiff ℝ 1 (fun M : Fin (Module.finrank ℝ S) → Fin (Module.finrank ℝ S) → ℝ =>
      (Matrix.of M).det) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    simp only [Matrix.det_apply, Matrix.of_apply]
    fun_prop
  exact hdet.comp hM

theorem contDiffAt_normDet_comp_subtype (S : Submodule ℝ E) {A₀ : E →L[ℝ] E}
    (hA₀ : LinearMap.ker (A₀.toLinearMap.comp S.subtype) = ⊥) :
    ContDiffAt ℝ 1 (fun A : E →L[ℝ] E => (A.toLinearMap.comp S.subtype).normDet) A₀ := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  have hgram := contDiff_gram_det_comp_subtype S b
  have hnd : (A₀.toLinearMap.comp S.subtype).normDet ≠ 0 :=
    LinearMap.normDet_ne_zero_tfae _ |>.out 1 2 |>.mpr hA₀
  have hdet : (Matrix.gram ℝ (fun i => (A₀.toLinearMap.comp S.subtype) (b i))).det ≠ 0 := by
    intro h
    have h2 := normDet_comp_subtype_eq_sqrt_det_gram S A₀ b
    rw [h, Real.sqrt_zero] at h2
    exact hnd h2
  have hval : (fun A : E →L[ℝ] E => (A.toLinearMap.comp S.subtype).normDet) =
      fun A => Real.sqrt
        (Matrix.gram ℝ (fun i => (A.toLinearMap.comp S.subtype) (b i))).det := by
    funext A
    exact normDet_comp_subtype_eq_sqrt_det_gram S A b
  rw [hval]
  exact hgram.contDiffAt.sqrt hdet

theorem contDiff_continuousLinearMap_adjoint :
    ContDiff ℝ 1 (fun A : E →L[ℝ] E => A.adjoint) := by
  have h : IsBoundedLinearMap ℝ (fun A : E →L[ℝ] E => A.adjoint) := by
    refine ⟨⟨?_, ?_⟩, 1, one_pos, fun A => ?_⟩
    · intro A B
      simp
    · intro c A
      simp
    · rw [ContinuousLinearMap.adjoint.norm_map, one_mul]
  exact h.contDiff

theorem contDiff_continuousLinearMap_det :
    ContDiff ℝ 1 (fun T : E →L[ℝ] E => T.toLinearMap.det) := by
  let b := Module.Free.chooseBasis ℝ E
  let toMat : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Module.Free.ChooseBasisIndex ℝ E)
      (Module.Free.ChooseBasisIndex ℝ E) ℝ :=
    { toFun := fun T => LinearMap.toMatrix b b T.toLinearMap
      map_add' := by intro T S; simp [map_add]
      map_smul' := by intro c T; simp [map_smul] }
  have heq : (fun T : E →L[ℝ] E => T.toLinearMap.det) = fun T => (toMat T).det := by
    funext T
    exact (LinearMap.det_toMatrix b T.toLinearMap).symm
  rw [heq]
  have h1 : ContDiff ℝ 1 toMat.toContinuousLinearMap := toMat.toContinuousLinearMap.contDiff
  have h2 : ContDiff ℝ 1 (fun M : Matrix (Module.Free.ChooseBasisIndex ℝ E)
      (Module.Free.ChooseBasisIndex ℝ E) ℝ => M.det) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    simp only [Matrix.det_apply]
    fun_prop
  exact h2.comp h1

def gramProjection (L π : E →L[ℝ] E) : E →L[ℝ] E :=
  π.comp (L.adjoint.comp (L.comp π)) + (ContinuousLinearMap.id ℝ E - π)

theorem contDiff_gramProjection :
    ContDiff ℝ 1 (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => gramProjection p.1 p.2) := by
  have hadj : ContDiff ℝ 1 (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.adjoint) :=
    contDiff_continuousLinearMap_adjoint.comp contDiff_fst
  have h : (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => gramProjection p.1 p.2) =
      fun p => p.2.comp (p.1.adjoint.comp (p.1.comp p.2)) +
        (ContinuousLinearMap.id ℝ E - p.2) := rfl
  rw [h]
  fun_prop

theorem normDet_comp_subtype_sq_eq_det_gramProjection
    (L : E →L[ℝ] E) (S : Submodule ℝ E) :
    ((L.toLinearMap.comp S.subtype).normDet) ^ 2 =
      (gramProjection L S.starProjection).toLinearMap.det := by
  let e := Submodule.prodEquivOfIsCompl S Sᗮ S.isCompl_orthogonal
  let L_S : S →ₗ[ℝ] E := L.toLinearMap.comp S.subtype
  let A : S →ₗ[ℝ] S := L_S.adjoint.comp L_S
  have he :
      e.symm.toLinearMap.comp
          ((gramProjection L S.starProjection).toLinearMap.comp e.toLinearMap) =
        LinearMap.prodMap A LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hx : S.starProjection (x : E) = (x : E) :=
      S.starProjection_eq_self_iff.mpr x.property
    have hy : S.starProjection (y : E) = 0 :=
      S.starProjection_apply_eq_zero_iff.mpr y.property
    have hxy : S.starProjection ((x : E) + y) = x := by
      simp [map_add, hx, hy]
    have hsub : ((x : E) + y) - S.starProjection ((x : E) + y) = y := by
      rw [hxy, add_sub_cancel_left]
    have hproj : S.starProjection (L.adjoint (L (x : E))) = ((A x : S) : E) := by
      have hmem : ((A x : S) : E) ∈ S := (A x).property
      refine S.eq_starProjection_of_mem_of_inner_eq_zero (u := L.adjoint (L (x : E)))
        hmem fun z hz => ?_
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      have hzz :
          ⟪((A x : S) : E), z⟫_ℝ = ⟪L (x : E), L z⟫_ℝ := by
        change ⟪(A x : S), (⟨z, hz⟩ : S)⟫_ℝ = ⟪L_S x, L_S ⟨z, hz⟩⟫_ℝ
        dsimp only [A, LinearMap.comp_apply]
        rw [LinearMap.adjoint_inner_left]
      rw [hzz, sub_self]
    have heval :
        gramProjection L S.starProjection ((x : E) + y) = ((A x : S) : E) + y := by
      simp only [gramProjection, add_apply,
        sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, hxy, hproj, add_sub_cancel_left]
    change e.symm (gramProjection L S.starProjection (e (x, y))) = (A x, y)
    rw [LinearEquiv.symm_apply_eq]
    exact heval
  have hconj :
      (e.symm.toLinearMap.comp
        ((gramProjection L S.starProjection).toLinearMap.comp e.toLinearMap)).det =
        (gramProjection L S.starProjection).toLinearMap.det :=
    LinearMap.det_conj (gramProjection L S.starProjection).toLinearMap e.symm
  rw [← hconj, he, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact L_S.normDet_sq

theorem normDet_comp_subtype_eq_sqrt_det_gramProjection (S : Submodule ℝ E)
    (A : E →L[ℝ] E) :
    (A.toLinearMap.comp S.subtype).normDet =
      Real.sqrt (gramProjection A S.starProjection).toLinearMap.det := by
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg (A.toLinearMap.comp S.subtype)),
    normDet_comp_subtype_sq_eq_det_gramProjection]

theorem contDiffAt_sqrt_det_gramProjection {A₀ π₀ : E →L[ℝ] E}
    (h : (gramProjection A₀ π₀).toLinearMap.det ≠ 0) :
    ContDiffAt ℝ 1 (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
      Real.sqrt (gramProjection p.1 p.2).toLinearMap.det) (A₀, π₀) := by
  have hcomp : ContDiff ℝ 1 (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
      (gramProjection p.1 p.2).toLinearMap.det) :=
    contDiff_continuousLinearMap_det.comp contDiff_gramProjection
  exact hcomp.contDiffAt.sqrt h

end

end DifferentialGeometry.Analysis.InnerProductSpace
