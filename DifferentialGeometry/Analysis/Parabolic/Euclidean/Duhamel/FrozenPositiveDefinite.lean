module

public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.Frozen
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace OrthonormalBasis

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem sum_bilinear_diag_comp (e : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] F) :
    (∑ i, B (T (e i)) (T (e i))) =
      ∑ i, ∑ j, (inner ℝ (e i) ((T.comp T.adjoint) (e j))) • B (e i) (e j) := by
  classical
  have h_expand (k : ι) : B (T (e k)) (T (e k)) =
      ∑ i, ∑ j, (inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) • B (e i) (e j) := by
    conv_lhs => rw [← e.sum_repr' (T (e k))]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h_coeff (i j : ι) :
      (∑ k, inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) =
        inner ℝ (e i) ((T.comp T.adjoint) (e j)) := by
    calc
      (∑ k, inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) =
          ∑ k, inner ℝ (T.adjoint (e i)) (e k) * inner ℝ (e k) (T.adjoint (e j)) := by
        apply Finset.sum_congr rfl
        intro k hk
        calc
          inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k)) =
              inner ℝ (T.adjoint (e i)) (e k) * inner ℝ (e j) (T (e k)) := by
            exact congrArg (fun z => z * inner ℝ (e j) (T (e k)))
              (ContinuousLinearMap.adjoint_inner_left T (e k) (e i)).symm
          _ = inner ℝ (T.adjoint (e i)) (e k) *
                inner ℝ (e k) (T.adjoint (e j)) := by
            refine congrArg (fun z => inner ℝ (T.adjoint (e i)) (e k) * z) ?_
            exact (real_inner_comm (T (e k)) (e j)).trans
              (ContinuousLinearMap.adjoint_inner_right T (e k) (e j)).symm
      _ = inner ℝ (T.adjoint (e i)) (T.adjoint (e j)) := e.sum_inner_mul_inner _ _
      _ = inner ℝ (e i) ((T.comp T.adjoint) (e j)) :=
        ContinuousLinearMap.adjoint_inner_left T (T.adjoint (e j)) (e i)
  calc
    (∑ k, B (T (e k)) (T (e k))) =
        ∑ k, ∑ i, ∑ j,
          (inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) • B (e i) (e j) :=
      Finset.sum_congr rfl fun k hk => h_expand k
    _ = ∑ i, ∑ j,
        (∑ k, inner ℝ (e i) (T (e k)) * inner ℝ (e j) (T (e k))) • B (e i) (e j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_smul]
    _ = ∑ i, ∑ j, (inner ℝ (e i) ((T.comp T.adjoint) (e j))) • B (e i) (e j) := by
      simp only [h_coeff]

end OrthonormalBasis

end

end

noncomputable section

open MeasureTheory Real Matrix
open scoped RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean
abbrev FrozenPositiveDefinite.Euc (n : Type*) := EuclideanSpace ℝ n
section Pullback

variable {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def linPullBoundedContinuousFunction (L : V ≃L[ℝ] V) (u : BoundedContinuousFunction V F) :
    BoundedContinuousFunction V F where
  toFun := fun x => u (L x)
  continuous_toFun := u.continuous.comp L.continuous
  map_bounded' := by
    obtain ⟨C, hC⟩ := u.bounded
    exact ⟨C, fun x y => hC (L x) (L y)⟩

omit [NormedSpace ℝ F] in
@[simp]
theorem linPullBoundedContinuousFunction_apply (L : V ≃L[ℝ] V)
    (u : BoundedContinuousFunction V F) (x : V) :
    linPullBoundedContinuousFunction L u x = u (L x) := rfl

omit [NormedSpace ℝ F] in
theorem norm_linPullBoundedContinuousFunction (L : V ≃L[ℝ] V)
    (u : BoundedContinuousFunction V F) :
    ‖linPullBoundedContinuousFunction L u‖ = ‖u‖ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg u)]
    intro x
    exact u.norm_coe_le_norm (L x)
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (linPullBoundedContinuousFunction L u))]
    intro x
    simpa only [linPullBoundedContinuousFunction_apply, ContinuousLinearEquiv.apply_symm_apply] using
      (linPullBoundedContinuousFunction L u).norm_coe_le_norm (L.symm x)

def precompJet (L : V ≃L[ℝ] V) :
    (V →L[ℝ] F) →L[ℝ] V →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ V V F).flip
    (L : V →L[ℝ] V)

@[simp]
theorem precompJet_apply (L : V ≃L[ℝ] V) (D : V →L[ℝ] F) (v : V) :
    precompJet L D v = D (L v) := by
  simp [precompJet, ContinuousLinearMap.compL_apply]

theorem norm_precompJet_le (L : V ≃L[ℝ] V) (D : V →L[ℝ] F) :
    ‖precompJet L D‖ ≤ ‖(L : V →L[ℝ] V)‖ * ‖D‖ := by
  rw [mul_comm]
  exact D.opNorm_comp_le (L : V →L[ℝ] V)

def pushHess (L : V ≃L[ℝ] V) :
    (V →L[ℝ] V →L[ℝ] F) →L[ℝ] V →L[ℝ] V →L[ℝ] F :=
  let P := precompJet (F := F) L
  ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] F) (V →L[ℝ] F)) P).comp
    ((ContinuousLinearMap.compL ℝ V V (V →L[ℝ] F)).flip
      (L : V →L[ℝ] V))

@[simp]
theorem pushHess_apply (L : V ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] F) (v w : V) :
    pushHess L B v w = B (L v) (L w) := by
  simp [pushHess, precompJet, ContinuousLinearMap.compL_apply]

theorem norm_pushHess_le (L : V ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] F) :
    ‖pushHess L B‖ ≤ ‖(L : V →L[ℝ] V)‖ ^ 2 * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sq_nonneg _) (norm_nonneg B))
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg B)) (norm_nonneg v))
  intro w
  rw [pushHess_apply]
  calc
    ‖B (L v) (L w)‖ ≤ ‖B (L v)‖ * ‖L w‖ :=
      (B (L v)).le_opNorm (L w)
    _ ≤ (‖B‖ * ‖L v‖) *
        (‖(L : V →L[ℝ] V)‖ * ‖w‖) := by
      gcongr
      · exact B.le_opNorm (L v)
      · exact (L : V →L[ℝ] V).le_opNorm w
    _ ≤ (‖B‖ * (‖(L : V →L[ℝ] V)‖ * ‖v‖)) *
        (‖(L : V →L[ℝ] V)‖ * ‖w‖) := by
      gcongr
      exact (L : V →L[ℝ] V).le_opNorm v
    _ = (‖(L : V →L[ℝ] V)‖ ^ 2 * ‖B‖ * ‖v‖) * ‖w‖ := by
      ring

theorem lipschitzWith_pushHess (L : V ≃L[ℝ] V) :
    LipschitzWith (‖(L : V →L[ℝ] V)‖₊ ^ 2)
      (pushHess (F := F) L) := by
  apply LipschitzWith.of_dist_le_mul
  intro B C
  rw [dist_eq_norm, ← map_sub]
  simpa only [NNReal.coe_pow, coe_nnnorm, dist_eq_norm] using
    norm_pushHess_le L (B - C)

def pullJet1 (L : V ≃L[ℝ] V)
    (du : BoundedContinuousFunction V (V →L[ℝ] F)) :
    BoundedContinuousFunction V (V →L[ℝ] F) :=
  (precompJet (F := F) L).compLeftContinuousBounded V (linPullBoundedContinuousFunction L du)

def pullJet2 (L : V ≃L[ℝ] V)
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F)) :
    BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F) := by
  let P : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] V →L[ℝ] V →L[ℝ] F :=
    pushHess (V := V) (F := F) L
  refine
    { toFun := fun x => P (d2u (L x))
      continuous_toFun := P.continuous.comp (d2u.continuous.comp L.continuous)
      map_bounded' := ?_ }
  obtain ⟨C, hC⟩ := d2u.bounded
  refine ⟨‖P‖ * C, fun x y => (P.dist_le_opNorm _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hC (L x) (L y)) (norm_nonneg P)

@[simp]
theorem pullJet1_apply (L : V ≃L[ℝ] V)
    (du : BoundedContinuousFunction V (V →L[ℝ] F)) (x v : V) :
    pullJet1 L du x v = du (L x) (L v) := by
  simp [pullJet1]

@[simp]
theorem pullJet2_apply (L : V ≃L[ℝ] V)
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (x v w : V) :
    pullJet2 L d2u x v w = d2u (L x) (L v) (L w) := by
  simp [pullJet2]

theorem linPull_fderiv (L : V ≃L[ℝ] V)
    (u : BoundedContinuousFunction V F)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (hu : ∀ x : V, HasFDerivAt (u : V → F) (du x) x) (x : V) :
    HasFDerivAt (linPullBoundedContinuousFunction L u : V → F) (pullJet1 L du x) x := by
  have h := (hu (L x)).comp x L.hasFDerivAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

theorem pullJet1_fderiv (L : V ≃L[ℝ] V)
    (du : BoundedContinuousFunction V (V →L[ℝ] F))
    (d2u : BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] F))
    (hdu : ∀ x : V,
      HasFDerivAt (du : V → V →L[ℝ] F) (d2u x) x) (x : V) :
    HasFDerivAt (pullJet1 L du : V → V →L[ℝ] F)
      (pullJet2 L d2u x) x := by
  have houter := (hdu (L x)).comp x L.hasFDerivAt
  have h := (precompJet (F := F) L).hasFDerivAt.comp x houter
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

end Pullback

section TraceAlgebra

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lapEval_basis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] F) :
    lapEval B = ∑ i, B (e i) (e i) := by
  classical
  let idx : ι ≃ Fin (Module.finrank ℝ V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis e.toBasis).symm
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := e.reindex idx
  let U : V ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ V).equiv b (Equiv.refl _)
  have hU : ((U : V →L[ℝ] V).comp (U : V →L[ℝ] V).adjoint) = 1 := by
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    ext x
    exact U.apply_symm_apply x
  have hL : (∑ i, B ((U : V →L[ℝ] V) ((stdOrthonormalBasis ℝ V) i))
      ((U : V →L[ℝ] V) ((stdOrthonormalBasis ℝ V) i))) =
      ∑ j, B (e j) (e j) := by
    have hterm : ∀ i : Fin (Module.finrank ℝ V),
        B ((U : V →L[ℝ] V) ((stdOrthonormalBasis ℝ V) i))
          ((U : V →L[ℝ] V) ((stdOrthonormalBasis ℝ V) i)) =
          B (e (idx.symm i)) (e (idx.symm i)) := by
      intro i
      have h1 : (U : V →L[ℝ] V) ((stdOrthonormalBasis ℝ V) i) = b i :=
        OrthonormalBasis.equiv_apply_basis (stdOrthonormalBasis ℝ V) b (Equiv.refl _) i
      have h2 : b i = e (idx.symm i) := OrthonormalBasis.reindex_apply e idx i
      rw [h1.trans h2]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact Equiv.sum_comp idx.symm (fun j => B (e j) (e j))
  have hR : (∑ i, ∑ j, inner ℝ ((stdOrthonormalBasis ℝ V) i)
      (((U : V →L[ℝ] V).comp (U : V →L[ℝ] V).adjoint) ((stdOrthonormalBasis ℝ V) j)) •
      B ((stdOrthonormalBasis ℝ V) i) ((stdOrthonormalBasis ℝ V) j)) =
      ∑ i, B ((stdOrthonormalBasis ℝ V) i) ((stdOrthonormalBasis ℝ V) i) := by
    simp only [hU, one_apply_eq_self]
    have horth := (stdOrthonormalBasis ℝ V).orthonormal
    have hite : ∀ i j, inner ℝ ((stdOrthonormalBasis ℝ V) i)
        ((stdOrthonormalBasis ℝ V) j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp horth
    simp only [hite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hmain := OrthonormalBasis.sum_bilinear_diag_comp (stdOrthonormalBasis ℝ V)
    (U : V →L[ℝ] V) B
  rw [hL, hR] at hmain
  rw [lapEval_apply]
  exact hmain.symm

variable {n : Type*} [Fintype n] [DecidableEq n]

def factorLap (L : FrozenPositiveDefinite.Euc n ≃L[ℝ] FrozenPositiveDefinite.Euc n)
    (B : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F) : F :=
  ∑ i : n, B (L (EuclideanSpace.basisFun n ℝ i))
    (L (EuclideanSpace.basisFun n ℝ i))

def matrixLap (A : Matrix n n ℝ)
    (B : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F) : F :=
  ∑ i : n, ∑ j : n,
    A i j • B (EuclideanSpace.basisFun n ℝ i)
      (EuclideanSpace.basisFun n ℝ j)

omit [DecidableEq n] in
theorem factorLap_pull (L : FrozenPositiveDefinite.Euc n ≃L[ℝ] FrozenPositiveDefinite.Euc n)
    (B : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F) :
    factorLap L (pushHess (F := F) L.symm B) = lapEval B := by
  unfold factorLap
  simp only [pushHess_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (lapEval_basis (EuclideanSpace.basisFun n ℝ) B).symm
theorem spd_factorLap (A : Matrix n n ℝ) (hA : A.PosDef)
    (B : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F) :
    factorLap (spdSqrtEquiv A hA) B = matrixLap A B := by
  let L : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n := spdSqrtEquiv A hA
  let e : OrthonormalBasis n ℝ (FrozenPositiveDefinite.Euc n) := EuclideanSpace.basisFun n ℝ
  have hLadj : L.adjoint = L := (spdSqrt_selfAdj A hA).adjoint_eq
  have hmain := OrthonormalBasis.sum_bilinear_diag_comp e L B
  have hcoef : ∀ i j : n, inner ℝ (e i) ((L.comp L.adjoint) (e j)) = A i j := by
    intro i j
    rw [hLadj]
    change inner ℝ (EuclideanSpace.basisFun n ℝ i)
      (spdSqrtEquiv A hA (spdSqrtEquiv A hA (EuclideanSpace.basisFun n ℝ j))) = A i j
    rw [spdSqrt_comp]
    change (⟪EuclideanSpace.basisFun n ℝ i,
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
        (EuclideanSpace.basisFun n ℝ j)⟫_ℝ) = A i j
    rw [Matrix.inner_toEuclideanCLM]
    simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]
  rw [show factorLap (spdSqrtEquiv A hA) B =
      ∑ i, B (L (e i)) (L (e i)) from rfl]
  rw [show matrixLap A B =
      ∑ i, ∑ j, A i j • B (e i) (e j) from rfl]
  calc
    (∑ i, B (L (e i)) (L (e i))) =
        ∑ i, ∑ j, inner ℝ (e i) ((L.comp L.adjoint) (e j)) • B (e i) (e j) :=
      hmain
    _ = ∑ i, ∑ j, A i j • B (e i) (e j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcoef i j]

end TraceAlgebra

section SPDEvolution

variable {n F : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def spdDuhamel (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : BoundedContinuousFunction ℝ ℝ)
    (u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) F) (x : FrozenPositiveDefinite.Euc n) : F :=
  let L := spdSqrtEquiv A hA
  frozenDuhamel t a (linPullBoundedContinuousFunction L u) (L.symm x)

def spdDuhamelD1 (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : BoundedContinuousFunction ℝ ℝ)
    (du : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) (FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (x : FrozenPositiveDefinite.Euc n) : FrozenPositiveDefinite.Euc n →L[ℝ] F :=
  let L := spdSqrtEquiv A hA
  (frozenDuhamel t a (pullJet1 L du) (L.symm x)).comp
    (L.symm : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n)

def spdDuhamelD2 (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : BoundedContinuousFunction ℝ ℝ)
    (d2u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n)
      (FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (x : FrozenPositiveDefinite.Euc n) : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F :=
  let L := spdSqrtEquiv A hA
  pushHess (F := F) L.symm
    (frozenDuhamel t a (pullJet2 L d2u) (L.symm x))

omit [Nonempty n]
  [CompleteSpace F] in
@[simp]
theorem spdDuhamel_zero (A : Matrix n n ℝ) (hA : A.PosDef)
    (a : BoundedContinuousFunction ℝ ℝ)
    (u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) F) (x : FrozenPositiveDefinite.Euc n) :
    spdDuhamel A hA 0 a u x = 0 := by
  simp [spdDuhamel]

omit [Nonempty n]
  [CompleteSpace F] in
@[simp]
theorem spdDuhamelD1_zero (A : Matrix n n ℝ) (hA : A.PosDef)
    (a : BoundedContinuousFunction ℝ ℝ)
    (du : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) (FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (x : FrozenPositiveDefinite.Euc n) : spdDuhamelD1 A hA 0 a du x = 0 := by
  ext v
  simp [spdDuhamelD1]

omit [Nonempty n]
  [CompleteSpace F] in
@[simp]
theorem spdDuhamelD2_zero (A : Matrix n n ℝ) (hA : A.PosDef)
    (a : BoundedContinuousFunction ℝ ℝ)
    (d2u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n)
      (FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (x : FrozenPositiveDefinite.Euc n) : spdDuhamelD2 A hA 0 a d2u x = 0 := by
  ext v w
  simp [spdDuhamelD2]

omit [CompleteSpace F] in
theorem spdDuhamel_space (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : BoundedContinuousFunction ℝ ℝ)
    (u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) F)
    (du : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) (FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (hu : ∀ x : FrozenPositiveDefinite.Euc n, HasFDerivAt (u : FrozenPositiveDefinite.Euc n → F) (du x) x)
    (x : FrozenPositiveDefinite.Euc n) :
    HasFDerivAt (fun y : FrozenPositiveDefinite.Euc n => spdDuhamel A hA t a u y)
      (spdDuhamelD1 A hA t a du x) x := by
  let L := spdSqrtEquiv A hA
  have hpull : ∀ z : FrozenPositiveDefinite.Euc n,
      HasFDerivAt (linPullBoundedContinuousFunction L u : FrozenPositiveDefinite.Euc n → F) (pullJet1 L du z) z :=
    fun z => linPull_fderiv L u du hu z
  have h := (frozenDuhamel_space t a (linPullBoundedContinuousFunction L u)
    (pullJet1 L du) hpull (L.symm x)).comp x L.symm.hasFDerivAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

omit [CompleteSpace F] in
theorem spdDuhamelD1_space (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : BoundedContinuousFunction ℝ ℝ)
    (du : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) (FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (d2u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n)
      (FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (hdu : ∀ x : FrozenPositiveDefinite.Euc n,
      HasFDerivAt (du : FrozenPositiveDefinite.Euc n → FrozenPositiveDefinite.Euc n →L[ℝ] F) (d2u x) x)
    (x : FrozenPositiveDefinite.Euc n) :
    HasFDerivAt (fun y : FrozenPositiveDefinite.Euc n => spdDuhamelD1 A hA t a du y)
      (spdDuhamelD2 A hA t a d2u x) x := by
  let L := spdSqrtEquiv A hA
  have hpull : ∀ z : FrozenPositiveDefinite.Euc n,
      HasFDerivAt (pullJet1 L du : FrozenPositiveDefinite.Euc n → FrozenPositiveDefinite.Euc n →L[ℝ] F)
        (pullJet2 L d2u z) z :=
    fun z => pullJet1_fderiv L du d2u hdu z
  have hz := frozenDuhamel_space t a (pullJet1 L du)
    (pullJet2 L d2u) hpull (L.symm x)
  have hdom := hz.comp x L.symm.hasFDerivAt
  have h := (precompJet (F := F) L.symm).hasFDerivAt.comp x hdom
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

theorem spdDuhamel_lap (A : Matrix n n ℝ) (hA : A.PosDef) (t : ℝ)
    (a : BoundedContinuousFunction ℝ ℝ)
    (d2u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n)
      (FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F)) (x : FrozenPositiveDefinite.Euc n) :
    matrixLap A (spdDuhamelD2 A hA t a d2u x) =
      frozenDuhamel t a
        (coreLap (pullJet2 (spdSqrtEquiv A hA) d2u))
        ((spdSqrtEquiv A hA).symm x) := by
  let L := spdSqrtEquiv A hA
  let d2p := pullJet2 L d2u
  let B : FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F :=
    frozenDuhamel t a d2p (L.symm x)
  have hfactor :
      factorLap L (pushHess L.symm B) = lapEval B :=
    factorLap_pull (F := F) (n := n) L B
  have hlap :
      lapEval B = frozenDuhamel t a (coreLap d2p) (L.symm x) := by
    exact frozenDuhamel_lap (V := FrozenPositiveDefinite.Euc n) (F := F) t a d2p (L.symm x)
  change matrixLap A (pushHess L.symm B) =
    frozenDuhamel t a (coreLap d2p) (L.symm x)
  calc
    _ = factorLap L (pushHess L.symm B) :=
      (spd_factorLap A hA _).symm
    _ = lapEval B := hfactor
    _ = frozenDuhamel t a (coreLap d2p) (L.symm x) := hlap

theorem spdDuhamel_pde {t : ℝ} (ht : 0 < t)
    (A : Matrix n n ℝ) (hA : A.PosDef)
    (a da : BoundedContinuousFunction ℝ ℝ)
    (ha : ∀ q : ℝ, HasDerivAt (a : ℝ → ℝ) (da q) q)
    (u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) F)
    (du : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n) (FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (d2u : BoundedContinuousFunction (FrozenPositiveDefinite.Euc n)
      (FrozenPositiveDefinite.Euc n →L[ℝ] FrozenPositiveDefinite.Euc n →L[ℝ] F))
    (hu : ∀ x : FrozenPositiveDefinite.Euc n, HasFDerivAt (u : FrozenPositiveDefinite.Euc n → F) (du x) x)
    (hdu : ∀ x : FrozenPositiveDefinite.Euc n,
      HasFDerivAt (du : FrozenPositiveDefinite.Euc n → FrozenPositiveDefinite.Euc n →L[ℝ] F) (d2u x) x)
    (x : FrozenPositiveDefinite.Euc n) :
    HasFDerivAt (fun y : FrozenPositiveDefinite.Euc n => spdDuhamel A hA t a u y)
        (spdDuhamelD1 A hA t a du x) x ∧
      HasFDerivAt (fun y : FrozenPositiveDefinite.Euc n => spdDuhamelD1 A hA t a du y)
        (spdDuhamelD2 A hA t a d2u x) x ∧
      HasDerivAt (fun q : ℝ => spdDuhamel A hA q a u x)
        (matrixLap A (spdDuhamelD2 A hA t a d2u x) + a t • u x) t := by
  refine ⟨spdDuhamel_space A hA t a u du hu x,
    spdDuhamelD1_space A hA t a du d2u hdu x, ?_⟩
  let L := spdSqrtEquiv A hA
  have hpull0 : ∀ z : FrozenPositiveDefinite.Euc n,
      HasFDerivAt (linPullBoundedContinuousFunction L u : FrozenPositiveDefinite.Euc n → F) (pullJet1 L du z) z :=
    fun z => linPull_fderiv L u du hu z
  have hpull1 : ∀ z : FrozenPositiveDefinite.Euc n,
      HasFDerivAt (pullJet1 L du : FrozenPositiveDefinite.Euc n → FrozenPositiveDefinite.Euc n →L[ℝ] F)
        (pullJet2 L d2u z) z :=
    fun z => pullJet1_fderiv L du d2u hdu z
  have htime := frozenDuhamel_time ht a da ha (linPullBoundedContinuousFunction L u)
    (pullJet1 L du) (pullJet2 L d2u) hpull0 hpull1 (L.symm x)
  have hlap := spdDuhamel_lap A hA t a d2u x
  simpa only [spdDuhamel, L, linPullBoundedContinuousFunction_apply,
    ContinuousLinearEquiv.apply_symm_apply, hlap, add_comm] using htime

end SPDEvolution

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry
