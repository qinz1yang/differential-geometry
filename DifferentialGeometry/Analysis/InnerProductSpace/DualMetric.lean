module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

def dualInner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (α β : Module.Dual ℝ V) : ℝ :=
  inner ℝ
    ((InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap α))
    ((InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap β))

theorem dualInner_eq_sum_inv_gram {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (α β : Module.Dual ℝ V) :
    dualInner α β =
      ∑ i, ∑ j,
        (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ i j * α (b i) * β (b j) := by
  let G : Matrix ι ι ℝ := Matrix.of (fun i j => inner ℝ (b i) (b j))
  let x : V := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap α)
  let y : V := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap β)
  let cx : ι → ℝ := fun i => α (b i)
  let cy : ι → ℝ := fun i => β (b i)
  have hGsymm : G.IsSymm := by
    ext i j
    simp [G, real_inner_comm]
  have hGpos : G.PosDef := by
    simpa [G, Matrix.gram] using
      (Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ)
        (v := fun i : ι => b i) b.linearIndependent)
  have hGdet : G.det ≠ 0 := hGpos.det_pos.ne'
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hGdet
  have hGmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hunit
  have hGx : G.mulVec (b.repr x) = cx := by
    funext j
    calc
      (G.mulVec (b.repr x)) j = ∑ i, b.repr x i * inner ℝ (b i) (b j) := by
        simp [G, Matrix.mulVec, dotProduct, real_inner_comm, mul_comm]
      _ = inner ℝ (∑ i, b.repr x i • b i) (b j) := by
        rw [sum_inner]
        simp [inner_smul_left, mul_comm]
      _ = inner ℝ x (b j) := by rw [b.sum_repr]
      _ = cx j := by
        simp [cx, x, InnerProductSpace.toDual_symm_apply, LinearMap.toContinuousLinearMap]
  have hGy : G.mulVec (b.repr y) = cy := by
    funext j
    calc
      (G.mulVec (b.repr y)) j = ∑ i, b.repr y i * inner ℝ (b i) (b j) := by
        simp [G, Matrix.mulVec, dotProduct, real_inner_comm, mul_comm]
      _ = inner ℝ (∑ i, b.repr y i • b i) (b j) := by
        rw [sum_inner]
        simp [inner_smul_left, mul_comm]
      _ = inner ℝ y (b j) := by rw [b.sum_repr]
      _ = cy j := by
        simp [cy, y, InnerProductSpace.toDual_symm_apply, LinearMap.toContinuousLinearMap]
  have hxcoord : b.repr x = G⁻¹.mulVec cx := by
    calc
      b.repr x = (1 : Matrix ι ι ℝ).mulVec (b.repr x) := by simp
      _ = (G⁻¹ * G).mulVec (b.repr x) := by rw [hGinv]
      _ = G⁻¹.mulVec (G.mulVec (b.repr x)) := by rw [Matrix.mulVec_mulVec]
      _ = G⁻¹.mulVec cx := by rw [hGx]
  have hycoord : b.repr y = G⁻¹.mulVec cy := by
    calc
      b.repr y = (1 : Matrix ι ι ℝ).mulVec (b.repr y) := by simp
      _ = (G⁻¹ * G).mulVec (b.repr y) := by rw [hGinv]
      _ = G⁻¹.mulVec (G.mulVec (b.repr y)) := by rw [Matrix.mulVec_mulVec]
      _ = G⁻¹.mulVec cy := by rw [hGy]
  have hinner : inner ℝ x y = dotProduct (b.repr x) (G.mulVec (b.repr y)) := by
    calc
      inner ℝ x y = ∑ i, b.repr x i * inner ℝ (b i) y := by
        rw [← b.sum_repr x, sum_inner]
        simp [inner_smul_left]
      _ = ∑ i, b.repr x i * (∑ j, b.repr y j * G i j) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        rw [← b.sum_repr y, inner_sum]
        simp [G, inner_smul_right, mul_comm]
      _ = dotProduct (b.repr x) (G.mulVec (b.repr y)) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm]
  calc
    dualInner α β = inner ℝ x y := rfl
    _ = dotProduct (b.repr y) (G.mulVec (b.repr x)) := by
      rw [hinner, hGsymm.dotProduct_mulVec_comm]
    _ = dotProduct (b.repr y) cx := by rw [hGx]
    _ = dotProduct (G⁻¹.mulVec cy) cx := by rw [hycoord]
    _ = dotProduct cx (G⁻¹.mulVec cy) := dotProduct_comm _ _
    _ = ∑ i, ∑ j, G⁻¹ i j * α (b i) * β (b j) := by
      simp [cx, cy, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

theorem flat_symm_inner_eq_sum_inv_gram {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι]
    (B : V ≃ₗ[ℝ] Module.Dual ℝ V) (hBsymm : ∀ v w : V, B v w = B w v)
    (b : Module.Basis ι ℝ V) (α β : Module.Dual ℝ V) :
    B (B.symm α) (B.symm β) =
      ∑ i, ∑ j,
        (Matrix.of (fun i j => B (b i) (b j)))⁻¹ i j * α (b i) * β (b j) := by
  classical
  let G : Matrix ι ι ℝ := Matrix.of (fun i j => B (b i) (b j))
  let x : V := B.symm α
  let y : V := B.symm β
  let cx : ι → ℝ := fun i => α (b i)
  let cy : ι → ℝ := fun i => β (b i)
  let C : Matrix ι ι ℝ := fun i j => b.repr (B.symm (b.coord j)) i
  have hBsymm' : G.IsSymm := by
    ext i j
    simp [G, hBsymm]
  have hGC : G * C = 1 := by
    ext i j
    change (∑ k : ι, B (b i) (b k) * b.repr (B.symm (b.coord j)) k) =
      (1 : Matrix ι ι ℝ) i j
    rw [Matrix.one_apply]
    calc
      (∑ k : ι, B (b i) (b k) * b.repr (B.symm (b.coord j)) k) =
          B (b i) (∑ k : ι, b.repr (B.symm (b.coord j)) k • b k) := by
            rw [map_sum]
            simp [map_smul, mul_comm]
      _ = B (b i) (B.symm (b.coord j)) := by rw [b.sum_repr]
      _ = b.coord j (b i) := by
        rw [hBsymm (b i) (B.symm (b.coord j))]
        exact congrArg (fun φ : Module.Dual ℝ V => φ (b i)) (B.apply_symm_apply (b.coord j))
      _ = (if i = j then 1 else 0) := by
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
  have hGdet : G.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hGC
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hGdet
  have hGmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hunit
  have hGx : G.mulVec (b.repr x) = cx := by
    funext j
    calc
      (G.mulVec (b.repr x)) j = ∑ i, b.repr x i * B (b i) (b j) := by
        simp [G, Matrix.mulVec, dotProduct, hBsymm, mul_comm]
      _ = B (∑ i, b.repr x i • b i) (b j) := by
        rw [show B (∑ i, b.repr x i • b i) =
          B.toLinearMap (∑ i, b.repr x i • b i) from rfl]
        rw [map_sum]
        simp [map_smul, mul_comm]
      _ = B x (b j) := by rw [b.sum_repr]
      _ = cx j := by simp [cx, x]
  have hGy : G.mulVec (b.repr y) = cy := by
    funext j
    calc
      (G.mulVec (b.repr y)) j = ∑ i, b.repr y i * B (b i) (b j) := by
        simp [G, Matrix.mulVec, dotProduct, hBsymm, mul_comm]
      _ = B (∑ i, b.repr y i • b i) (b j) := by
        rw [show B (∑ i, b.repr y i • b i) =
          B.toLinearMap (∑ i, b.repr y i • b i) from rfl]
        rw [map_sum]
        simp [map_smul, mul_comm]
      _ = B y (b j) := by rw [b.sum_repr]
      _ = cy j := by simp [cy, y]
  have hxcoord : b.repr x = G⁻¹.mulVec cx := by
    calc
      b.repr x = (1 : Matrix ι ι ℝ).mulVec (b.repr x) := by simp
      _ = (G⁻¹ * G).mulVec (b.repr x) := by rw [hGinv]
      _ = G⁻¹.mulVec (G.mulVec (b.repr x)) := by rw [Matrix.mulVec_mulVec]
      _ = G⁻¹.mulVec cx := by rw [hGx]
  have hycoord : b.repr y = G⁻¹.mulVec cy := by
    calc
      b.repr y = (1 : Matrix ι ι ℝ).mulVec (b.repr y) := by simp
      _ = (G⁻¹ * G).mulVec (b.repr y) := by rw [hGinv]
      _ = G⁻¹.mulVec (G.mulVec (b.repr y)) := by rw [Matrix.mulVec_mulVec]
      _ = G⁻¹.mulVec cy := by rw [hGy]
  have hinner : B x y = dotProduct (b.repr x) (G.mulVec (b.repr y)) := by
    calc
      B x y = ∑ i, b.repr x i * B (b i) y := by
        rw [← b.sum_repr x]
        change B.toLinearMap (∑ i, b.repr x i • b i) y = _
        rw [map_sum]
        simp [map_smul]
      _ = ∑ i, b.repr x i * (∑ j, b.repr y j * G i j) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        rw [← b.sum_repr y]
        change B (b i) (∑ j, b.repr y j • b j) = _
        rw [map_sum]
        simp [G, map_smul]
      _ = dotProduct (b.repr x) (G.mulVec (b.repr y)) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm]
  calc
    B (B.symm α) (B.symm β) = B x y := rfl
    _ = dotProduct (b.repr y) (G.mulVec (b.repr x)) := by
      rw [hinner, hBsymm'.dotProduct_mulVec_comm]
    _ = dotProduct (b.repr y) cx := by rw [hGx]
    _ = dotProduct (G⁻¹.mulVec cy) cx := by rw [hycoord]
    _ = dotProduct cx (G⁻¹.mulVec cy) := dotProduct_comm _ _
    _ = ∑ i, ∑ j, G⁻¹ i j * α (b i) * β (b j) := by
      simp [cx, cy, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

section MatrixInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_eq_of_mul_eq_one_of_mul_eq_one {A G B : Matrix ι ι ℝ}
    (hAG : A * G = 1) (hGB : G * B = 1) : A = B := by
  calc
    A = A * 1 := by simp
    _ = A * (G * B) := by rw [hGB]
    _ = (A * G) * B := by rw [Matrix.mul_assoc]
    _ = 1 * B := by rw [hAG]
    _ = B := by simp

theorem matrix_transpose_eq_of_mul_eq_one {A G : Matrix ι ι ℝ}
    (hGA : G * A = 1) (hG : Matrix.transpose G = G) :
    Matrix.transpose A = A := by
  have hAtG : Matrix.transpose A * G = 1 := by
    calc
      Matrix.transpose A * G = Matrix.transpose A * Matrix.transpose G := by rw [hG]
      _ = Matrix.transpose (G * A) := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hGA]; simp
  calc
    Matrix.transpose A = Matrix.transpose A * 1 := by simp
    _ = Matrix.transpose A * (G * A) := by rw [hGA]
    _ = (Matrix.transpose A * G) * A := by rw [← Matrix.mul_assoc]
    _ = 1 * A := by rw [hAtG]
    _ = A := by simp

end MatrixInverse

section BasisInverse

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

def basisInvCoefficient (B : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (basis : Module.Basis ι ℝ V) (i j : ι) : ℝ :=
  basis.coord j (B.symm (basis.coord i))

omit [Fintype ι] [DecidableEq ι] in
theorem basisInvCoefficient_symm (B : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (hBsymm : ∀ v w : V, B v w = B w v)
    (basis : Module.Basis ι ℝ V) (i j : ι) :
    basisInvCoefficient B basis i j = basisInvCoefficient B basis j i := by
  calc
    basisInvCoefficient B basis i j =
        B (B.symm (basis.coord j)) (B.symm (basis.coord i)) := by
          rw [basisInvCoefficient, B.apply_symm_apply]
    _ = B (B.symm (basis.coord i)) (B.symm (basis.coord j)) := hBsymm _ _
    _ = basisInvCoefficient B basis j i := by
          rw [basisInvCoefficient, B.apply_symm_apply]

theorem sum_basisInvCoefficient_mul_apply (B : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (_hBsymm : ∀ v w : V, B v w = B w v)
    (basis : Module.Basis ι ℝ V) (i j : ι) :
    (∑ k : ι, basisInvCoefficient B basis i k * B (basis k) (basis j)) =
      (if i = j then 1 else 0) := by
  have hsum : (∑ k : ι, basisInvCoefficient B basis i k • basis k) =
      B.symm (basis.coord i) := by
    simp [basisInvCoefficient]
  calc
    (∑ k : ι, basisInvCoefficient B basis i k * B (basis k) (basis j)) =
        B (∑ k : ι, basisInvCoefficient B basis i k • basis k) (basis j) := by
          rw [map_sum]
          simp [map_smul]
    _ = B (B.symm (basis.coord i)) (basis j) := by rw [hsum]
    _ = basis.coord i (basis j) := by rw [B.apply_symm_apply]
    _ = (if i = j then 1 else 0) := by
          by_cases hij : i = j
          · subst hij
            simp
          · simp [hij]

theorem sum_apply_mul_basisInvCoefficient (B : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (hBsymm : ∀ v w : V, B v w = B w v)
    (basis : Module.Basis ι ℝ V) (i j : ι) :
    (∑ k : ι, B (basis i) (basis k) * basisInvCoefficient B basis k j) =
      (if i = j then 1 else 0) := by
  calc
    (∑ k : ι, B (basis i) (basis k) * basisInvCoefficient B basis k j) =
        ∑ k : ι, basisInvCoefficient B basis j k * B (basis k) (basis i) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [basisInvCoefficient_symm B hBsymm basis k j, hBsymm (basis i) (basis k)]
          ring
    _ = (if j = i then 1 else 0) :=
        sum_basisInvCoefficient_mul_apply B hBsymm basis j i
    _ = (if i = j then 1 else 0) := by
          by_cases hij : i = j
          · subst hij
            simp
          · have hji : j ≠ i := fun h => hij h.symm
            simp [hij, hji]

theorem coord_eq_sum_of_mul_eq_one {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (basis : Module.Basis ι ℝ V) {gInv : ι → ι → ℝ}
    (hleft : ∀ i j : ι,
      (∑ k : ι, gInv i k * B (basis k) (basis j)) = (if i = j then 1 else 0))
    (a : ι) (v : V) :
    basis.coord a v = ∑ k : ι, gInv a k * B (basis k) v := by
  symm
  calc
    (∑ k : ι, gInv a k * B (basis k) v) =
        ∑ k : ι, gInv a k *
          B (basis k) (∑ j : ι, basis.coord j v • basis j) := by
          rw [show (∑ j : ι, basis.coord j v • basis j) = v from basis.sum_repr v]
    _ = ∑ k : ι, ∑ j : ι,
          gInv a k * (basis.coord j v * B (basis k) (basis j)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
          simp [smul_eq_mul]
    _ = ∑ j : ι, basis.coord j v *
          (∑ k : ι, gInv a k * B (basis k) (basis j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ j : ι, basis.coord j v * (if a = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hleft a j]
    _ = basis.coord a v := by
          simp

theorem eq_basisInvCoefficient_of_inverse (B : V ≃ₗ[ℝ] Module.Dual ℝ V)
    (hBsymm : ∀ v w : V, B v w = B w v)
    (basis : Module.Basis ι ℝ V) {gInv : ι → ι → ℝ}
    (hleft : ∀ i j : ι,
      (∑ k : ι, gInv i k * B (basis k) (basis j)) = (if i = j then 1 else 0)) :
    gInv = basisInvCoefficient B basis := by
  let A : Matrix ι ι ℝ := fun i j => gInv i j
  let G : Matrix ι ι ℝ := fun i j => B (basis i) (basis j)
  let C : Matrix ι ι ℝ := fun i j => basisInvCoefficient B basis i j
  have hAG : A * G = 1 := by
    ext i j
    change (∑ k : ι, gInv i k * B (basis k) (basis j)) = (1 : Matrix ι ι ℝ) i j
    rw [Matrix.one_apply]
    exact hleft i j
  have hGB : G * C = 1 := by
    ext i j
    change (∑ k : ι, B (basis i) (basis k) * basisInvCoefficient B basis k j) =
      (1 : Matrix ι ι ℝ) i j
    rw [Matrix.one_apply]
    exact sum_apply_mul_basisInvCoefficient B hBsymm basis i j
  have hAC : A = C := by
    calc
      A = A * 1 := by simp
      _ = A * (G * C) := by rw [hGB]
      _ = (A * G) * C := by rw [Matrix.mul_assoc]
      _ = 1 * C := by rw [hAG]
      _ = C := by simp
  funext i j
  exact congrArg (fun M : Matrix ι ι ℝ => M i j) hAC

end BasisInverse

end DifferentialGeometry.Analysis.InnerProductSpace
