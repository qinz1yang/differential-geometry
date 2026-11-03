module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import DifferentialGeometry.Analysis.Matrix.AdjugateRank

@[expose] public section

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

@[simp] theorem cofactorNormal_repr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
