module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Data.Matrix.Block

@[expose] public section

section

namespace Matrix

variable {K : Type*} [Field K]

private lemma adjugate_fromBlocks_one_zero_eq_zero_iff (r k : ℕ) (hrk : 0 < r + k) :
    (Matrix.adjugate (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0
      (0 : Matrix (Fin k) (Fin k) K))) = 0 ↔ 2 ≤ k := by
  classical
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
    Matrix.adjugate_diagonal, Matrix.diagonal_eq_zero]
  constructor
  · intro h
    by_contra hk
    have hk1 : k ≤ 1 := by omega
    have hex : ∃ i : Fin r ⊕ Fin k,
        (∏ j ∈ Finset.univ.erase i,
          Sum.elim (fun _ : Fin r => (1 : K)) (fun _ : Fin k => 0) j) ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hr : 0 < r := by omega
        refine ⟨Sum.inl ⟨0, hr⟩, ?_⟩
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        cases j with
        | inl a => simp
        | inr a => exact absurd a.2 (by omega)
      · have hk1' : k = 1 := by omega
        subst hk1'
        refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        cases j with
        | inl a => simp
        | inr a =>
            have ha : (Sum.inr a : Fin r ⊕ Fin 1) = Sum.inr 0 := by
              congr
              exact Subsingleton.elim _ _
            rw [ha] at hj
            simp at hj
    obtain ⟨i, hi⟩ := hex
    exact hi (congrFun h i)
  · intro hk
    funext i
    change (∏ j ∈ Finset.univ.erase i,
      Sum.elim (fun _ : Fin r => (1 : K)) (fun _ : Fin k => 0) j) = (0 : K)
    rw [Finset.prod_eq_zero_iff]
    cases i with
    | inl a =>
        refine ⟨Sum.inr ⟨0, by omega⟩, ?_, by simp⟩
        simp
    | inr a =>
        obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card
          (by rw [Fintype.card_fin]; omega) a
        refine ⟨Sum.inr b, ?_, by simp⟩
        simp [hb]

private lemma adjugate_eq_zero_of_rank_le_sub_two {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n K)
    (h : A.rank ≤ Fintype.card n - 2) : A.adjugate = 0 := by
  classical
  let m := Fintype.card n - 1
  have hm : Fintype.card n = m + 1 := by omega
  let e : n ≃ Fin (m + 1) := (Fintype.equivFin n).trans (finCongr hm)
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) K := A.submatrix e.symm e.symm
  have hA' : A'.rank = A.rank := Matrix.rank_submatrix A e.symm e.symm
  have hzero' : A'.adjugate = 0 := by
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hdet : (A'.submatrix j.succAbove i.succAbove).det = 0 := by
      by_contra hdet
      have hrank := Matrix.rank_of_det_ne_zero hdet
      have hle := Matrix.rank_submatrix_le A' j.succAbove i.succAbove
      simp only [Fintype.card_fin] at hrank
      omega
    simp [hdet]
  have hsub : A'.adjugate = (A.adjugate).submatrix e.symm e.symm :=
    Matrix.adjugate_submatrix_equiv_self e.symm A
  ext i j
  have hzero : A'.adjugate (e i) (e j) = 0 := by
    simp [hzero']
  simpa [hsub] using hzero

private lemma rank_le_sub_two_of_adjugate_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n K) (h : A.adjugate = 0) :
    A.rank ≤ Fintype.card n - 2 := by
  classical
  by_contra hle
  have hge : Fintype.card n - 2 < A.rank := Nat.lt_of_not_ge hle
  have hrle : A.rank ≤ Fintype.card n := Matrix.rank_le_card_width A
  obtain ⟨V, U, e, hV, hU, hVAU⟩ := Matrix.exists_rank_normal_form A
  let B : Matrix n n K :=
    (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K) 0 0
      (0 : Matrix (Fin (Fintype.card n - A.rank))
        (Fin (Fintype.card n - A.rank)) K)).submatrix e e
  have hVAU' : (hV.unit : Matrix n n K) * A * (hU.unit : Matrix n n K) = B := by
    simpa [B, IsUnit.unit_spec] using hVAU
  have hBne : B.adjugate ≠ 0 := by
    intro hzero
    let B0 : Matrix (Fin A.rank ⊕ Fin (Fintype.card n - A.rank))
        (Fin A.rank ⊕ Fin (Fintype.card n - A.rank)) K :=
      Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K) 0 0
        (0 : Matrix (Fin (Fintype.card n - A.rank))
          (Fin (Fintype.card n - A.rank)) K)
    have hB0iff : B0.adjugate = 0 ↔ 2 ≤ Fintype.card n - A.rank :=
      adjugate_fromBlocks_one_zero_eq_zero_iff A.rank
        (Fintype.card n - A.rank) (by omega)
    have hBiff : B.adjugate = 0 ↔ B0.adjugate = 0 := by
      rw [show B = B0.submatrix e e from rfl, Matrix.adjugate_submatrix_equiv_self]
      constructor
      · intro hz
        ext i j
        have hz' := congrFun (congrFun hz (e.symm i)) (e.symm j)
        simpa using hz'
      · intro hz
        rw [hz]
        simp
    have hB0zero : B0.adjugate = 0 := hBiff.mp hzero
    have hk : 2 ≤ Fintype.card n - A.rank := hB0iff.mp hB0zero
    omega
  have hBzero : B.adjugate = 0 := by
    have hcongr := congrArg Matrix.adjugate hVAU'
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, h] at hcongr
    simpa using hcongr.symm
  exact hBne hBzero

theorem adjugate_eq_zero_iff_rank_le_sub_two {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (A : Matrix n n K) :
    A.adjugate = 0 ↔ A.rank ≤ Fintype.card n - 2 :=
  ⟨rank_le_sub_two_of_adjugate_eq_zero hn A, adjugate_eq_zero_of_rank_le_sub_two hn A⟩

end Matrix
end

namespace DifferentialGeometry.Analysis.InnerProductSpace

open scoped Matrix RealInnerProductSpace

private lemma matrix_adjugate_transpose_mulVec_ne_zero_of_rank_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = 1)
    (M : Matrix ι ι ℝ) (x : ι → ℝ) (hx : x ≠ 0)
    (hrank : M.rank + 1 = Fintype.card ι) :
    M.adjugateᵀ *ᵥ x ≠ 0 := by
  classical
  have hrank0 : M.rank = 0 := by omega
  have hrange : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 0 := by
    have h := Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h
    rw [← h, hrank0]
  have hbot : LinearMap.range M.mulVecLin = ⊥ := (Submodule.finrank_eq_zero).mp hrange
  have hmul : M.mulVecLin = 0 := by
    apply LinearMap.ext
    intro v
    have hv : M.mulVecLin v ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
    rw [hbot] at hv
    simpa using hv
  have hMzero : M = 0 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', hmul]
    simp
  have hadj : M.adjugate = 1 := by
    rw [hMzero]
    exact Matrix.adjugate_eq_one_of_card_eq_one hcard
  rw [hadj, Matrix.transpose_one, Matrix.one_mulVec]
  exact hx

theorem matrix_adjugate_transpose_mulVec_ne_zero_of_rank
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) (hx : x ≠ 0) (hxker : M *ᵥ x = 0)
    (hrank : M.rank + 1 = Fintype.card ι) :
    M.adjugateᵀ *ᵥ x ≠ 0 := by
  classical
  by_cases hn : 2 ≤ Fintype.card ι
  · have hdet : M.det = 0 := by
      by_contra hdet
      have hfull := Matrix.rank_of_det_ne_zero hdet
      have hrange : Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := by
        rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι),
          Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
      have hlt : Module.finrank ℝ (LinearMap.range M.mulVecLin) < Fintype.card ι := by
        rw [hrange]
        omega
      omega
    have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
      have hrange : Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := by
        rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι),
          Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
      have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [hrange, Module.finrank_fintype_fun_eq_card] at h
      omega
    have hxker' : x ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hxker
    have hspan : ℝ ∙ x = LinearMap.ker M.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro y hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact hxker'
      · rw [finrank_span_singleton hx, hker]
    have hadj : M.adjugate ≠ 0 := by
      intro h
      have hle := (Matrix.adjugate_eq_zero_iff_rank_le_sub_two hn M).mp h
      omega
    obtain ⟨z, hz⟩ : ∃ z, M.adjugate *ᵥ z ≠ 0 := by
      by_contra hnone
      apply hadj
      ext i j
      have hz0 : M.adjugate *ᵥ Pi.single j 1 = 0 := by
        by_contra h
        exact hnone ⟨Pi.single j 1, h⟩
      have := congrFun hz0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    let y := M.adjugate *ᵥ z
    have hy : y ≠ 0 := hz
    have hyker : y ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [show y = M.adjugate *ᵥ z from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet]
      simp
    have hyspan : y ∈ ℝ ∙ x := by
      rw [hspan]
      exact hyker
    rw [Submodule.mem_span_singleton] at hyspan
    obtain ⟨c, hcy⟩ := hyspan
    have hc : c ≠ 0 := by
      intro hc0
      apply hy
      rw [← hcy, hc0, zero_smul]
    intro hzero
    have hdot_adj : (M.adjugateᵀ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (M.adjugate *ᵥ z) := by
      rw [Matrix.mulVec_transpose]
      exact (Matrix.dotProduct_mulVec x M.adjugate z).symm
    have hdot : (M.adjugateᵀ *ᵥ x) ⬝ᵥ z = c * (x ⬝ᵥ x) := by
      rw [hdot_adj]
      rw [show M.adjugate *ᵥ z = y from rfl, ← hcy, dotProduct_smul, smul_eq_mul]
    rw [hzero] at hdot
    have hxx : x ⬝ᵥ x ≠ 0 := by
      intro h
      exact hx (dotProduct_self_eq_zero.mp h)
    have : c * (x ⬝ᵥ x) = 0 := by simpa using hdot.symm
    exact (mul_eq_zero.mp this).elim hc hxx
  · have hcard : Fintype.card ι = 1 := by omega
    exact matrix_adjugate_transpose_mulVec_ne_zero_of_rank_one hcard M x hx hrank

theorem matrix_adjugate_transpose_mulVec_mem_orthogonal_range
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (x : ι → ℝ)
    (hdet : M.det = 0) (w : ι → ℝ) :
    (M *ᵥ w) ⬝ᵥ (M.adjugateᵀ *ᵥ x) = 0 := by
  rw [dotProduct_comm, Matrix.mulVec_transpose]
  rw [← Matrix.dotProduct_mulVec x M.adjugate (M *ᵥ w)]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet]
  simp

noncomputable def cofactorNormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (x : V) : V :=
  (stdOrthonormalBasis ℝ V).toBasis.equivFun.symm
    (Matrix.mulVec
      (Matrix.adjugate
        (LinearMap.toMatrix (stdOrthonormalBasis ℝ V).toBasis
          (stdOrthonormalBasis ℝ V).toBasis A))ᵀ
      ((stdOrthonormalBasis ℝ V).toBasis.equivFun x))

theorem cofactorNormal_repr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (x : V) :
    (stdOrthonormalBasis ℝ V).toBasis.equivFun (cofactorNormal A x) =
      Matrix.mulVec
        (Matrix.adjugate
          (LinearMap.toMatrix (stdOrthonormalBasis ℝ V).toBasis
            (stdOrthonormalBasis ℝ V).toBasis A))ᵀ
        ((stdOrthonormalBasis ℝ V).toBasis.equivFun x) := by
  simp [cofactorNormal]

theorem cofactorNormal_apply_ne_zero_and_mem_orthogonal_range
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) (x : V) (hx : x ≠ 0) (hxker : A x = 0)
    (hrank : Module.finrank ℝ (LinearMap.range A) + 1 = Module.finrank ℝ V) :
    cofactorNormal A x ≠ 0 ∧ cofactorNormal A x ∈ (LinearMap.range A)ᗮ := by
  classical
  let b := stdOrthonormalBasis ℝ V
  let M := LinearMap.toMatrix b.toBasis b.toBasis A
  let xc : Fin (Module.finrank ℝ V) → ℝ := b.toBasis.equivFun x
  have hMrank : M.rank = Module.finrank ℝ (LinearMap.range A) := by
    rw [Matrix.rank_eq_finrank_range_toLin M b.toBasis b.toBasis, Matrix.toLin_toMatrix]
  have hxker' : M *ᵥ xc = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr (v₁ := b.toBasis) (v₂ := b.toBasis) A x
    rw [show M *ᵥ xc = b.toBasis.equivFun (A x) from h, hxker]
    simp
  have hxcoord : xc ≠ 0 := by
    have hx' : b.toBasis.equivFun x ≠ 0 := by
      simpa using b.toBasis.equivFun.injective.ne hx
    simpa [xc] using hx'
  have hMrank' : M.rank + 1 = Fintype.card (Fin (Module.finrank ℝ V)) := by
    rw [Fintype.card_fin, hMrank]
    omega
  have hne : M.adjugateᵀ *ᵥ xc ≠ 0 :=
    matrix_adjugate_transpose_mulVec_ne_zero_of_rank M xc hxcoord hxker' hMrank'
  constructor
  · intro h
    apply hne
    have h' := congrArg b.toBasis.equivFun h
    rw [map_zero, cofactorNormal_repr] at h'
    have hxc_ofLp : xc = (b.repr x).ofLp := by
      rw [show xc = b.toBasis.equivFun x from rfl, b.coe_toBasis_repr]
      simp
    simpa [M, hxc_ofLp] using h'
  · rw [Submodule.mem_orthogonal]
    rintro w ⟨u, rfl⟩
    have hinner : inner ℝ (A u) (cofactorNormal A x) =
        inner ℝ (b.repr (A u)) (b.repr (cofactorNormal A x)) :=
      (b.repr.inner_map_map (A u) (cofactorNormal A x)).symm
    rw [hinner]
    have hofLp : ∀ y : V, (b.repr y).ofLp = b.toBasis.equivFun y := by
      intro y
      rw [b.coe_toBasis_repr]
      simp
    have hreprA : b.toBasis.equivFun (A u) = M *ᵥ b.toBasis.equivFun u :=
      (LinearMap.toMatrix_mulVec_repr (v₁ := b.toBasis) (v₂ := b.toBasis) A u).symm
    have hreprC : b.toBasis.equivFun (cofactorNormal A x) =
        M.adjugateᵀ *ᵥ b.toBasis.equivFun x := by
      simpa [M, b] using cofactorNormal_repr (V := V) A x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [hofLp (A u), hofLp (cofactorNormal A x), hreprA, hreprC]
    rw [dotProduct_comm]
    by_cases hdet : M.det = 0
    · exact matrix_adjugate_transpose_mulVec_mem_orthogonal_range M xc hdet
        (b.toBasis.equivFun u)
    · have hfull : M.rank = Fintype.card (Fin (Module.finrank ℝ V)) :=
        Matrix.rank_of_det_ne_zero hdet
      rw [Fintype.card_fin] at hfull
      omega

end DifferentialGeometry.Analysis.InnerProductSpace
