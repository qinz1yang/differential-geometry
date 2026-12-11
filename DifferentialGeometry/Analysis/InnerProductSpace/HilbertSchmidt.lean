module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace Matrix

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_inv_mul_eq_sum_inv_mul_of_congruent
    (T G B : Matrix ι ι ℝ) (hT : IsUnit T) :
    (∑ i, ∑ j, (Tᵀ * G * T)⁻¹ i j * (Tᵀ * B * T) i j) =
      ∑ i, ∑ j, G⁻¹ i j * B i j := by
  classical
  have hsum_eq : ∀ M N : Matrix ι ι ℝ,
      ∑ i, ∑ j, M i j * N i j = Matrix.trace (M * Nᵀ) := by
    intro M N
    rw [Matrix.trace]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp [Matrix.transpose_apply]
  rw [hsum_eq, hsum_eq]
  set G' : Matrix ι ι ℝ := Tᵀ * G * T with hG'_def
  have hG'_inv : G'⁻¹ = T⁻¹ * G⁻¹ * (Tᵀ)⁻¹ := by
    rw [hG'_def]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc]
  rw [hG'_inv]
  set B' : Matrix ι ι ℝ := Tᵀ * B * T with hB'_def
  have hB'_trans : B'ᵀ = Tᵀ * Bᵀ * T := by
    rw [hB'_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      mul_assoc]
  rw [hB'_trans]
  have hTT_unit : IsUnit Tᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hT ⊢
    simpa [Matrix.det_transpose] using hT
  have hT_inv_T : (Tᵀ)⁻¹ * Tᵀ = 1 := Matrix.nonsing_inv_mul _
    (by simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] using hT)
  have hT_T_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _
    (by simpa [Matrix.isUnit_iff_isUnit_det] using hT)
  have hcyc :
      T⁻¹ * G⁻¹ * (Tᵀ)⁻¹ * (Tᵀ * Bᵀ * T) =
        T⁻¹ * G⁻¹ * ((Tᵀ)⁻¹ * Tᵀ) * Bᵀ * T := by
    repeat rw [mul_assoc]
  rw [hcyc, hT_inv_T, mul_one]
  have hreassoc : T⁻¹ * G⁻¹ * Bᵀ * T = T⁻¹ * (G⁻¹ * Bᵀ * T) := by
    rw [mul_assoc T⁻¹ G⁻¹ Bᵀ, mul_assoc T⁻¹ (G⁻¹ * Bᵀ) T]
  rw [hreassoc, Matrix.trace_mul_comm T⁻¹ (G⁻¹ * Bᵀ * T)]
  rw [mul_assoc (G⁻¹ * Bᵀ) T T⁻¹, hT_T_inv, mul_one]

end Matrix

noncomputable section

open scoped Matrix

namespace OrthonormalBasis

variable {𝕜 U V : Type*} [RCLike 𝕜] [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {ι : Type*} [Fintype ι]

def continuousLinearMapEquiv (b : OrthonormalBasis ι 𝕜 U) :
    (U →L[𝕜] V) ≃L[𝕜] PiLp 2 (fun _ : ι => V) := by
  classical
  exact ((b.toBasis.equivFunL.arrowCongr (ContinuousLinearEquiv.refl 𝕜 V)).trans
    (ContinuousLinearEquiv.piRing ι)).trans
    (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : ι => V)).symm

@[simp] theorem continuousLinearMapEquiv_apply (b : OrthonormalBasis ι 𝕜 U)
    (A : U →L[𝕜] V) (i : ι) : b.continuousLinearMapEquiv A i = A (b i) := by
  classical
  change A (b.toBasis.equivFunL.symm (Pi.single i 1)) = A (b i)
  congr 1

end OrthonormalBasis

namespace ContinuousLinearMap

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def hilbertSchmidtInner (A C : U →L[ℝ] V) : ℝ :=
  ∑ i, inner ℝ (A (stdOrthonormalBasis ℝ U i)) (C (stdOrthonormalBasis ℝ U i))

theorem hilbertSchmidtInner_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ U) (A C : U →L[ℝ] V) :
    hilbertSchmidtInner A C = ∑ i, inner ℝ (A (b i)) (C (b i)) := by
  let L : U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
    LinearMap.compl₂ ((innerₗ V).comp A.toLinearMap) C.toLinearMap
  have h := congrArg (TensorProduct.lift L)
    (InnerProductSpace.canonicalCovariantTensor_eq_sum U b)
  simpa [InnerProductSpace.canonicalCovariantTensor, hilbertSchmidtInner, L] using h

theorem hilbertSchmidtInner_eq_sum_invGram
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ U) (Ginv : ι → ι → ℝ)
    (hGinv : ∀ i j, ∑ k, Ginv i k * inner ℝ (b k) (b j) =
      if i = j then 1 else 0)
    (A C : U →L[ℝ] V) :
    hilbertSchmidtInner A C =
      ∑ i, ∑ j, Ginv i j * inner ℝ (A (b i)) (C (b j)) := by
  classical
  let n := Module.finrank ℝ U
  let hcard : Fintype.card ι = n := (Module.finrank_eq_card_basis b).symm
  let e : OrthonormalBasis ι ℝ U :=
    (stdOrthonormalBasis ℝ U).reindex
      ((finCongr hcard).symm.trans (Fintype.equivFin ι).symm)
  let G : Matrix ι ι ℝ := Matrix.gram ℝ (fun i => b i)
  let P : Matrix ι ι ℝ := e.toBasis.toMatrix b
  let Bmat : Matrix ι ι ℝ := Matrix.of fun k l => inner ℝ (A (e k)) (C (e l))
  let Kmat : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (A (b i)) (C (b j))
  have hGinv_mul : Matrix.of Ginv * G = 1 := by
    ext i j
    simpa [G, Matrix.mul_apply, Matrix.one_apply] using hGinv i j
  have hG_inv : G⁻¹ = Ginv := Matrix.inv_eq_left_inv hGinv_mul
  have hG_eq : G = Pᵀ * P := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [G, P, Matrix.transpose_apply, Matrix.gram_apply, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [← e.sum_inner_mul_inner (b i) (b j)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [real_inner_comm (e k) (b i)]
  have hP_apply : ∀ k i, P k i = inner ℝ (e k) (b i) := by
    intro k i
    dsimp only [P]
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
  have hAexp : ∀ i, A (b i) = ∑ k, inner ℝ (e k) (b i) • A (e k) := by
    intro i
    conv_lhs => rw [← e.sum_repr' (b i)]
    rw [map_sum]
    simp
  have hCexp : ∀ j, C (b j) = ∑ k, inner ℝ (e k) (b j) • C (e k) := by
    intro j
    conv_lhs => rw [← e.sum_repr' (b j)]
    rw [map_sum]
    simp
  have hK_eq : Kmat = Pᵀ * Bmat * P := by
    ext i j
    change inner ℝ (A (b i)) (C (b j)) = (Pᵀ * Bmat * P) i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Bmat, hP_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [hAexp i, hCexp j]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    simp only [starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    change inner ℝ (e x) (b j) *
        (inner ℝ (e y) (b i) * inner ℝ (A (e y)) (C (e x))) =
      inner ℝ (e y) (b i) * inner ℝ (A (e y)) (C (e x)) *
        inner ℝ (e x) (b j)
    ring
  have hP_unit : IsUnit P :=
    IsUnit.of_mul_eq_one (b.toMatrix e.toBasis)
      (Module.Basis.toMatrix_mul_toMatrix_flip e.toBasis b)
  have hmain := Matrix.sum_inv_mul_eq_sum_inv_mul_of_congruent P
    (1 : Matrix ι ι ℝ) Bmat hP_unit
  calc
    hilbertSchmidtInner A C = ∑ k, Bmat k k := by
      rw [hilbertSchmidtInner_eq_sum e]
      rfl
    _ = ∑ i, ∑ j, (1 : Matrix ι ι ℝ)⁻¹ i j * Bmat i j := by
      simp [Matrix.one_apply]
    _ = ∑ i, ∑ j, (Pᵀ * (1 : Matrix ι ι ℝ) * P)⁻¹ i j *
          (Pᵀ * Bmat * P) i j := hmain.symm
    _ = ∑ i, ∑ j, Ginv i j * Kmat i j := by
      rw [hK_eq]
      simp only [Matrix.mul_one]
      rw [← hG_eq, hG_inv]

theorem hilbertSchmidtInner_eq_sum_inv_gram
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ U) (A C : U →L[ℝ] V) :
    hilbertSchmidtInner A C =
      ∑ i, ∑ j, (Matrix.of fun i j => inner ℝ (b i) (b j))⁻¹ i j *
        inner ℝ (A (b i)) (C (b j)) := by
  classical
  let G : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (b i) (b j)
  let Ginv : Matrix ι ι ℝ := G⁻¹
  have hG_pos : G.PosDef := by
    have hgram : G = Matrix.gram ℝ (fun i => b i) := rfl
    rw [hgram]
    exact Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hG_unit : IsUnit G := hG_pos.isUnit
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det (A := G)).mp hG_unit
  have hGinv : ∀ i j, ∑ k, Ginv i k * inner ℝ (b k) (b j) =
      if i = j then 1 else 0 := by
    intro i j
    have hmul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_det
    have hij := congrArg (fun M : Matrix ι ι ℝ => M i j) hmul
    simpa [G, Ginv, Matrix.mul_apply, Matrix.one_apply] using hij
  change hilbertSchmidtInner A C =
    ∑ i, ∑ j, Ginv i j * inner ℝ (A (b i)) (C (b j))
  exact hilbertSchmidtInner_eq_sum_invGram b Ginv hGinv A C

theorem hilbertSchmidtInner_eq_inner {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ U)
    (A C : U →L[ℝ] V) :
    hilbertSchmidtInner A C =
      inner ℝ (b.continuousLinearMapEquiv A) (b.continuousLinearMapEquiv C) := by
  rw [hilbertSchmidtInner_eq_sum b, PiLp.inner_apply]
  simp only [OrthonormalBasis.continuousLinearMapEquiv_apply]

theorem hilbertSchmidtInner_comm (A C : U →L[ℝ] V) :
    hilbertSchmidtInner A C = hilbertSchmidtInner C A := by
  simp only [hilbertSchmidtInner, real_inner_comm]

theorem hilbertSchmidtInner_self_pos {A : U →L[ℝ] V} (hA : A ≠ 0) :
    0 < hilbertSchmidtInner A A := by
  rw [hilbertSchmidtInner_eq_inner (stdOrthonormalBasis ℝ U)]
  apply real_inner_self_pos.mpr
  exact (stdOrthonormalBasis ℝ U).continuousLinearMapEquiv.injective.ne
    (by simpa using hA)

theorem hilbertSchmidtInner_self_le_finrank_mul_norm_sq (A : U →L[ℝ] V) :
    A.hilbertSchmidtInner A ≤ Module.finrank ℝ U * ‖A‖ ^ 2 := by
  rw [hilbertSchmidtInner]
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ U), ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [real_inner_self_eq_norm_sq]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      simpa only [(stdOrthonormalBasis ℝ U).orthonormal.norm_eq_one i, mul_one] using
        A.le_opNorm ((stdOrthonormalBasis ℝ U) i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

def hilbertSchmidtInnerBilinear : (U →L[ℝ] V) →L[ℝ] (U →L[ℝ] V) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (E := V)).bilinearComp
    (apply ℝ V (stdOrthonormalBasis ℝ U i))
    (apply ℝ V (stdOrthonormalBasis ℝ U i))

@[simp] theorem hilbertSchmidtInnerBilinear_apply (A C : U →L[ℝ] V) :
    hilbertSchmidtInnerBilinear A C = hilbertSchmidtInner A C := by
  simp [hilbertSchmidtInnerBilinear, hilbertSchmidtInner]

theorem continuous_hilbertSchmidtInner :
    Continuous (fun p : (U →L[ℝ] V) × (U →L[ℝ] V) => hilbertSchmidtInner p.1 p.2) := by
  exact (hilbertSchmidtInnerBilinear (U := U) (V := V)).continuous₂.congr
    (fun p => hilbertSchmidtInnerBilinear_apply p.1 p.2)

variable {U' V' : Type*} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  [FiniteDimensional ℝ U'] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

theorem hilbertSchmidtInner_congr (eU : U ≃ₗᵢ[ℝ] U') (eV : V →ₗᵢ[ℝ] V')
    (A C : U →L[ℝ] V) :
    hilbertSchmidtInner
        (eV.toContinuousLinearMap.comp (A.comp eU.symm.toContinuousLinearEquiv.toContinuousLinearMap))
        (eV.toContinuousLinearMap.comp (C.comp eU.symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
      hilbertSchmidtInner A C := by
  rw [hilbertSchmidtInner_eq_sum ((stdOrthonormalBasis ℝ U).map eU)]
  simp only [OrthonormalBasis.map_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometry.inner_map_map, hilbertSchmidtInner]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem hilbertSchmidtInner_comp_right (A C : U →L[ℝ] V) (K : U →L[ℝ] U) :
    hilbertSchmidtInner (A.comp K) C = hilbertSchmidtInner A (C.comp K.adjoint) := by
  classical
  let b := stdOrthonormalBasis ℝ U
  rw [hilbertSchmidtInner_eq_sum b, hilbertSchmidtInner_eq_sum b]
  simp only [comp_apply]
  have hleft (i) : inner ℝ (A (K (b i))) (C (b i)) =
      ∑ j, inner ℝ (b j) (K (b i)) * inner ℝ (A (b j)) (C (b i)) := by
    nth_rw 1 [← b.sum_repr' (K (b i))]
    rw [map_sum, sum_inner]
    simp only [map_smul, inner_smul_left, conj_trivial]
  have hright (i) : inner ℝ (A (b i)) (C (K.adjoint (b i))) =
      ∑ j, inner ℝ (b j) (K.adjoint (b i)) * inner ℝ (A (b i)) (C (b j)) := by
    nth_rw 1 [← b.sum_repr' (K.adjoint (b i))]
    rw [map_sum, inner_sum]
    simp only [map_smul, inner_smul_right]
  simp_rw [hleft, hright]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [K.adjoint_inner_right]
  rw [real_inner_comm (K (b j)) (b i)]

theorem hilbertSchmidtInner_comp_add_eq_zero (A C : U →L[ℝ] V) (K : U →L[ℝ] U)
    (hK : K.adjoint = -K) :
    hilbertSchmidtInner (A.comp K) C + hilbertSchmidtInner A (C.comp K) = 0 := by
  rw [hilbertSchmidtInner_comp_right, hK, comp_neg]
  rw [← hilbertSchmidtInnerBilinear_apply, ← hilbertSchmidtInnerBilinear_apply, map_neg]
  exact neg_add_cancel _

end ContinuousLinearMap

open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem hilbertSchmidtInner_conjugate_of_inner_eq_mul (e : E ≃L[ℝ] F)
    (c : ℝ) (hc : 0 < c) (hinner : ∀ u v, ⟪e u, e v⟫ = c * ⟪u, v⟫)
    (A C : E →L[ℝ] E) :
    hilbertSchmidtInner
        (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap))
        (e.toContinuousLinearMap.comp (C.comp e.symm.toContinuousLinearMap)) =
      hilbertSchmidtInner A C := by
  let s := Real.sqrt c
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsq : s ^ 2 = c := Real.sq_sqrt hc.le
  have hcoeff : s⁻¹ * s⁻¹ * c = 1 := by
    rw [← hsq]
    field_simp
  let e₀ : E ≃ₗᵢ[ℝ] F :=
    (Units.mk0 s⁻¹ (inv_ne_zero hs) • e.toLinearEquiv).isometryOfInner (by
      intro u v
      simp only [LinearEquiv.smul_apply, Units.val_mk0, ContinuousLinearEquiv.coe_toLinearEquiv,
        real_inner_smul_left, real_inner_smul_right, hinner]
      calc
        s⁻¹ * (s⁻¹ * (c * ⟪u, v⟫)) = (s⁻¹ * s⁻¹ * c) * ⟪u, v⟫ := by ring
        _ = ⟪u, v⟫ := by rw [hcoeff, one_mul])
  have he₀ (u : E) : e₀ u = s⁻¹ • e u := rfl
  have he₀inv (v : F) : e₀.symm v = s • e.symm v := by
    apply e₀.injective
    rw [e₀.apply_symm_apply, he₀, map_smul, e.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  have hconj (L : E →L[ℝ] E) :
      e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (L.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change e₀ (L (e₀.symm v)) = e (L (e.symm v))
    rw [he₀inv, he₀, map_smul, map_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h := hilbertSchmidtInner_congr e₀ e₀.toLinearIsometry A C
  change hilbertSchmidtInner
      (e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      (e₀.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (C.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)) = _ at h
  simpa only [hconj] using h

end ContinuousLinearMap

namespace DifferentialGeometry
namespace Analysis.InnerProductSpace

open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

noncomputable def hilbertSchmidtNorm {s : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin s => H) ℝ) : ℝ :=
  Real.sqrt
    (∑ J : Fin s → Fin (Module.finrank ℝ H),
      (T (fun k => stdOrthonormalBasis ℝ H (J k))) ^ 2)

omit [FiniteDimensional ℝ H] in
private lemma cons_expand
    (e : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) (w : H)
    (c : Fin (Module.finrank ℝ H) → ℝ) (hc : w = ∑ i, c i • e i)
    {s : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => H) ℝ)
    (m : Fin s → H) :
    T (Fin.cons w m) = ∑ i, c i * T (Fin.cons (e i) m) := by
  rw [← ContinuousMultilinearMap.curryLeft_apply T w m, hc, map_sum]
  simp [ContinuousMultilinearMap.curryLeft_apply, smul_eq_mul]

theorem norm_twoSlotContraction_le {s : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 2) => H) ℝ)
    (w : H) (hw : ‖w‖ ≤ 1)
    (U : ContinuousMultilinearMap ℝ (fun _ : Fin s => H) ℝ)
    (hU : ∀ m : Fin s → H, U m = T (Fin.cons w (Fin.cons w m))) :
    hilbertSchmidtNorm U ≤ hilbertSchmidtNorm T := by
  classical
  let n := Module.finrank ℝ H
  let e : OrthonormalBasis (Fin n) ℝ H := stdOrthonormalBasis ℝ H
  let c : Fin n → ℝ := fun i => inner ℝ (e i) w
  have hc : w = ∑ i, c i • e i := by
    simpa [c] using (e.sum_repr' w).symm
  let D : Fin n → Fin n → (Fin s → Fin n) → ℝ := fun a b J =>
    T (Fin.cons (e a) (Fin.cons (e b) (fun k => e (J k))))
  have hD : ∀ (a b : Fin n) (J : Fin s → Fin n),
      D a b J =
        T (fun k : Fin (s + 2) => e
          (Fin.cons (α := fun _ : Fin (s + 2) => Fin n) a
            (Fin.cons (α := fun _ : Fin (s + 1) => Fin n) b J) k)) := by
    intro a b J
    simp only [D]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · rfl
  have hUexp : ∀ J : Fin s → Fin n,
      U (fun k => e (J k)) =
        ∑ a, ∑ b, (c a * c b) * D a b J := by
    intro J
    rw [hU (fun k => e (J k))]
    rw [cons_expand e w c hc (T := T) (m := Fin.cons w (fun k => e (J k)))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [show T (Fin.cons (e a) (Fin.cons w (fun k => e (J k)))) =
        (T.curryLeft (e a)) (Fin.cons w (fun k => e (J k))) from
      (ContinuousMultilinearMap.curryLeft_apply T (e a) (Fin.cons w (fun k => e (J k)))).symm]
    rw [cons_expand e w c hc (T := T.curryLeft (e a)) (m := fun k => e (J k))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [ContinuousMultilinearMap.curryLeft_apply]
    ring
  have hcoeff : ∑ p : Fin n × Fin n, (c p.1 * c p.2) ^ 2 = (inner ℝ w w) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hfac : ∀ a : Fin n, ∑ b : Fin n, (c a * c b) ^ 2 =
        c a ^ 2 * ∑ b : Fin n, c b ^ 2 := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    simp_rw [hfac]
    have hcsum : ∑ i : Fin n, c i ^ 2 = inner ℝ w w := by
      have h := e.sum_sq_norm_inner_right w
      simpa [c, Real.norm_eq_abs, sq_abs] using h
    rw [← Finset.sum_mul, hcsum]
    ring
  have hle1 : (inner ℝ w w) ^ 2 ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hwsq : ‖w‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg w, hw, sq_nonneg (‖w‖)]
    nlinarith [hwsq, sq_nonneg (‖w‖ ^ 2)]
  have hCS : ∀ J : Fin s → Fin n,
      (U (fun k => e (J k))) ^ 2 ≤ ∑ a, ∑ b, (D a b J) ^ 2 := by
    intro J
    rw [hUexp J]
    have hflat : (∑ a, ∑ b, (c a * c b) * D a b J) =
        ∑ p : Fin n × Fin n, (c p.1 * c p.2) * D p.1 p.2 J := by
      rw [Fintype.sum_prod_type]
    rw [hflat]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n × Fin n))
      (fun p => c p.1 * c p.2) (fun p => D p.1 p.2 J)
    calc
      (∑ p : Fin n × Fin n, (c p.1 * c p.2) * D p.1 p.2 J) ^ 2
          ≤ (∑ p : Fin n × Fin n, (c p.1 * c p.2) ^ 2) *
              ∑ p : Fin n × Fin n, (D p.1 p.2 J) ^ 2 := hcs
      _ = (inner ℝ w w) ^ 2 * ∑ p : Fin n × Fin n, (D p.1 p.2 J) ^ 2 := by
        rw [hcoeff]
      _ ≤ 1 * ∑ p : Fin n × Fin n, (D p.1 p.2 J) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hle1
          (Finset.sum_nonneg (fun p _ => sq_nonneg _))
      _ = ∑ a, ∑ b, (D a b J) ^ 2 := by
        rw [one_mul, Fintype.sum_prod_type]
  have hST : (∑ K : Fin (s + 2) → Fin n,
      (T (fun k => e (K k))) ^ 2) =
      ∑ a, ∑ b, ∑ J : Fin s → Fin n, (D a b J) ^ 2 := by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 2) => Fin n))
      (fun pr : Fin n × (Fin (s + 1) → Fin n) =>
        (T (fun k => e ((Fin.consEquiv (fun _ : Fin (s + 2) => Fin n)) pr k))) ^ 2)
      (fun K : Fin (s + 2) → Fin n => (T (fun k => e (K k))) ^ 2)
      (fun pr => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
      (fun pr : Fin n × (Fin s → Fin n) =>
        (T (fun k => e (Fin.cons (α := fun _ : Fin (s + 2) => Fin n) a
          ((Fin.consEquiv (fun _ : Fin (s + 1) => Fin n)) pr) k))) ^ 2)
      (fun K : Fin (s + 1) → Fin n =>
        (T (fun k => e (Fin.cons (α := fun _ : Fin (s + 2) => Fin n) a K k))) ^ 2)
      (fun pr => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    simp_rw [hD]
  have hSU : (∑ J : Fin s → Fin n, (U (fun k => e (J k))) ^ 2) ≤
      ∑ a, ∑ b, ∑ J : Fin s → Fin n, (D a b J) ^ 2 := by
    calc
      (∑ J : Fin s → Fin n, (U (fun k => e (J k))) ^ 2)
          ≤ ∑ J : Fin s → Fin n, ∑ a, ∑ b, (D a b J) ^ 2 :=
            Finset.sum_le_sum (fun J _ => hCS J)
      _ = ∑ a, ∑ b, ∑ J : Fin s → Fin n, (D a b J) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
  change Real.sqrt (∑ J : Fin s → Fin n, (U (fun k => e (J k))) ^ 2) ≤
    Real.sqrt (∑ K : Fin (s + 2) → Fin n, (T (fun k => e (K k))) ^ 2)
  rw [hST]
  exact Real.sqrt_le_sqrt hSU

end Analysis.InnerProductSpace
end DifferentialGeometry

section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem trace_sq_le_finrank_mul_hilbertSchmidtInner (T : V →L[ℝ] V) :
    (LinearMap.trace ℝ V T.toLinearMap) ^ 2 ≤
      (Module.finrank ℝ V : ℝ) * T.hilbertSchmidtInner T := by
  let b := stdOrthonormalBasis ℝ V
  have htr : LinearMap.trace ℝ V T.toLinearMap =
      ∑ i, inner ℝ (b i) (T (b i)) :=
    LinearMap.trace_eq_sum_inner T.toLinearMap b
  have hhs : T.hilbertSchmidtInner T =
      ∑ i, inner ℝ (T (b i)) (T (b i)) :=
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum b T T
  rw [htr, hhs]
  calc
    (∑ i, inner ℝ (b i) (T (b i))) ^ 2 ≤
        (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) *
          ∑ i, (inner ℝ (b i) (T (b i))) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) *
          ∑ i, inner ℝ (T (b i)) (T (b i)) := by
      gcongr with i
      have h := real_inner_mul_inner_self_le (b i) (T (b i))
      simpa [real_inner_self_eq_norm_sq, pow_two, b.orthonormal.norm_eq_one i] using h
    _ = (Module.finrank ℝ V : ℝ) * ∑ i, inner ℝ (T (b i)) (T (b i)) := by
      simp

end DifferentialGeometry.Analysis.InnerProductSpace

end
end
