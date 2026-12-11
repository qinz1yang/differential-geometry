module

public import DifferentialGeometry.Analysis.InnerProductSpace.MatrixEuclidean
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open _root_.Bundle Set
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]

attribute [local instance] tensor04At_finiteDimensional

noncomputable def tensor04CurvatureOperatorMatrixAt {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x) : Matrix (Fin 3) (Fin 3) Real :=
  fun i j =>
    tensor04StandardAt (I := I) (M := M) A
      (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
      (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1)

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M] in
@[simp] theorem tensor04CurvatureOperatorMatrixAt_apply {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x) (i j : Fin 3) :
    tensor04CurvatureOperatorMatrixAt (I := I) basis A i j =
      tensor04StandardAt (I := I) (M := M) A
        (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
        (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1) := by
  rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M] in
theorem tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    tensor04CurvatureOperatorMatrixAt (I := I) basis
        (A : Tensor04At (I := I) (M := M) x) =
      curvatureOperatorMatrixAt (I := I) x basis A := by
  rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M] in
theorem tensor04CurvatureOperatorMatrixAt_sub {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A B : Tensor04At (I := I) (M := M) x) :
    tensor04CurvatureOperatorMatrixAt (I := I) basis (A - B) =
      tensor04CurvatureOperatorMatrixAt (I := I) basis A -
        tensor04CurvatureOperatorMatrixAt (I := I) basis B := by
  ext i j
  unfold tensor04CurvatureOperatorMatrixAt
  change (A - B) (vec4 (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
      (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1)) =
    A (vec4 (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
      (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1)) -
    B (vec4 (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
      (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1))
  exact TensorField.Tensor0SSpace.sub_apply 4 x A B
    (vec4 (basis (Analysis.LinearAlgebra.bivectorIndex3 i).1) (basis (Analysis.LinearAlgebra.bivectorIndex3 i).2)
      (basis (Analysis.LinearAlgebra.bivectorIndex3 j).2) (basis (Analysis.LinearAlgebra.bivectorIndex3 j).1))

private def slots4Equiv : (Fin 4 → Fin 3) ≃ ((((Fin 3 × Fin 3) × Fin 3) × Fin 3)) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := slots4 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [slots4]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slots4]

private lemma sum_tuple_eq_sum_slots
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 → Fin 3) → α) :
    (∑ I0 : Fin 4 → Fin 3, F I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) := by
  classical
  rw [Fintype.sum_equiv slots4Equiv F
    (fun p : ((((Fin 3 × Fin 3) × Fin 3) × Fin 3)) =>
      F (slots4 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro I0
    have hslot :
        slots4 (slots4Equiv I0).1.1.1 (slots4Equiv I0).1.1.2
            (slots4Equiv I0).1.2 (slots4Equiv I0).2 = I0 := by
      change slots4Equiv.symm (slots4Equiv I0) = I0
      exact slots4Equiv.left_inv I0
    rw [hslot]

lemma sum_eq_four_mul_sum_bivectorIndex3
    (X : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hij : ∀ i j k l : Fin 3, X i j k l = X j i k l)
    (hkl : ∀ i j k l : Fin 3, X i j k l = X i j l k)
    (hdi : ∀ i _j k l : Fin 3, X i i k l = 0)
    (hdj : ∀ i j k _l : Fin 3, X i j k k = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, X i j k l) =
      4 * (∑ p : Fin 3, ∑ q : Fin 3,
        X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
          (Analysis.LinearAlgebra.bivectorIndex3 q).2 (Analysis.LinearAlgebra.bivectorIndex3 q).1) := by
  classical
  have hkl2 : ∀ i j : Fin 3,
      (∑ k : Fin 3, ∑ l : Fin 3, X i j k l) =
        2 * (∑ q : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
    intro i j
    rw [Fin.sum_univ_three (fun k : Fin 3 => ∑ l : Fin 3, X i j k l)]
    rw [Fin.sum_univ_three (fun l : Fin 3 => X i j 0 l), Fin.sum_univ_three (fun l : Fin 3 => X i j 1 l),
      Fin.sum_univ_three (fun l : Fin 3 => X i j 2 l)]
    rw [Fin.sum_univ_three (fun q : Fin 3 => X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)]
    rw [hkl i j 1 0, hkl i j 2 0, hkl i j 2 1, hdj i j 0 0, hdj i j 1 1, hdj i j 2 2]
    simp [Analysis.LinearAlgebra.bivectorIndex3]
    ring
  have hij2 : ∀ q : Fin 3,
      (∑ i : Fin 3, ∑ j : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) =
        2 * (∑ p : Fin 3, X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
          (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
    intro q
    rw [Fin.sum_univ_three (fun i : Fin 3 => ∑ j : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)]
    rw [Fin.sum_univ_three (fun j : Fin 3 => X 0 j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2),
      Fin.sum_univ_three (fun j : Fin 3 => X 1 j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2),
      Fin.sum_univ_three (fun j : Fin 3 => X 2 j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)]
    rw [Fin.sum_univ_three (fun p : Fin 3 => X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
      (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)]
    rw [hij 1 0 (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2,
      hij 2 0 (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2,
      hij 2 1 (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2,
      hdi 0 0 (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2,
      hdi 1 1 (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2,
      hdi 2 2 (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2]
    simp [Analysis.LinearAlgebra.bivectorIndex3]
    ring
  calc
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, X i j k l)
        = ∑ i : Fin 3, ∑ j : Fin 3,
            (2 * (∑ q : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact hkl2 i j
    _ = 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3,
          X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
          calc
            (∑ i : Fin 3, ∑ j : Fin 3, 2 * (∑ q : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2))
                = ∑ i : Fin 3, 2 * (∑ j : Fin 3, ∑ q : Fin 3,
                    X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  rw [← Finset.mul_sum]
            _ = 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3,
                  X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                  rw [← Finset.mul_sum]
    _ = 2 * (∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
          have h1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3,
              X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) =
              ∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3,
                X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simpa using (Finset.sum_comm :
              (∑ j : Fin 3, ∑ q : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) =
                ∑ q : Fin 3, ∑ j : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)
          have h2 : (∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3,
              X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) =
              ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
                X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2 := by
            simpa using (Finset.sum_comm
              (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset (Fin 3)))
              (f := fun i q => ∑ j : Fin 3, X i j (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2))
          rw [h1, h2]
    _ = 2 * (∑ q : Fin 3, 2 * (∑ p : Fin 3,
          X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
            (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)) := by
          refine congrArg (fun z : ℝ => 2 * z) ?_
          refine Finset.sum_congr rfl ?_
          intro q hq
          exact hij2 q
    _ = 4 * (∑ p : Fin 3, ∑ q : Fin 3,
          X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
            (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
          calc
            2 * (∑ q : Fin 3, 2 * (∑ p : Fin 3,
                X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                  (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2))
                = ∑ q : Fin 3, 2 * (2 * (∑ p : Fin 3,
                    X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                      (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)) := by
                  rw [Finset.mul_sum]
            _ = ∑ q : Fin 3, 4 * (∑ p : Fin 3,
                  X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                    (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                  refine Finset.sum_congr rfl ?_
                  intro q hq
                  ring
            _ = ∑ q : Fin 3, ∑ p : Fin 3, 4 * X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                  (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2 := by
                  refine Finset.sum_congr rfl ?_
                  intro q hq
                  rw [Finset.mul_sum]
            _ = 4 * (∑ p : Fin 3, ∑ q : Fin 3,
                  X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                    (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                  calc
                    ∑ q : Fin 3, ∑ p : Fin 3, 4 * X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                          (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2
                        = ∑ q : Fin 3, 4 * (∑ p : Fin 3,
                            X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                              (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                          refine Finset.sum_congr rfl ?_
                          intro q hq
                          rw [Finset.mul_sum]
                    _ = 4 * (∑ q : Fin 3, ∑ p : Fin 3,
                          X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                            (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                          rw [← Finset.mul_sum]
                    _ = 4 * (∑ p : Fin 3, ∑ q : Fin 3,
                          X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                            (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2) := by
                          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
                            (t := (Finset.univ : Finset (Fin 3)))
                            (f := fun q p => X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
                              (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2)]
    _ = 4 * (∑ p : Fin 3, ∑ q : Fin 3,
          X (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
            (Analysis.LinearAlgebra.bivectorIndex3 q).2 (Analysis.LinearAlgebra.bivectorIndex3 q).1) := by
          refine congrArg (fun z : ℝ => 4 * z) ?_
          refine Finset.sum_congr rfl ?_
          intro p hp
          refine Finset.sum_congr rfl ?_
          intro q hq
          exact hkl (Analysis.LinearAlgebra.bivectorIndex3 p).1 (Analysis.LinearAlgebra.bivectorIndex3 p).2
            (Analysis.LinearAlgebra.bivectorIndex3 q).1 (Analysis.LinearAlgebra.bivectorIndex3 q).2

omit [IsManifold I 1 M] [IsManifold I 2 M] in
private lemma sum_filter_pairs_fin3
    (F : Fin 3 × Fin 3 → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2), F p) =
      ∑ i : Fin 3, F (Analysis.LinearAlgebra.bivectorIndex3 i) := by
  have hfilter : (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2) :
      Finset (Fin 3 × Fin 3)) = ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
    decide
  rw [hfilter]
  simp [Analysis.LinearAlgebra.bivectorIndex3, Fin.sum_univ_succ]

omit [IsManifold I 1 M] [IsManifold I 2 M] in
theorem inner0S_algebraic_eq_four_mul_operatorInner
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * (∑ p : Fin 3, ∑ q : Fin 3,
        curvatureOperatorMatrixAt (I := I) x basis A p q *
          curvatureOperatorMatrixAt (I := I) x basis B p q) := by
  have horth' : ∀ i j : Fin 3,
      g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa [OrthonormalBasisAt, delta3] using horth i j
  rw [inner0S_algebraic_eq_four_mul_bivectorInner (n := 3) g x basis horth' A B]
  congr 1

private lemma matrixInner_eq_sum
    (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    inner ℝ (matrixToEuclidean M) (matrixToEuclidean N) =
      ∑ p : Fin 3, ∑ q : Fin 3, M p q * N p q := by
  rw [inner_matrixToEuclidean (matrixToEuclidean M) N]
  rw [Fintype.sum_prod_type]
  simp [matrixToEuclidean]

omit [IsManifold I 1 M] [IsManifold I 2 M]
    in
theorem inner0S_algebraic_eq_four_mul_matrixInner
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * inner ℝ
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)))
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))) := by
  have h1 := inner0S_algebraic_eq_four_mul_operatorInner (I := I) (M := M) g x basis horth A B
  calc
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x)
        = 4 * (∑ p : Fin 3, ∑ q : Fin 3,
            curvatureOperatorMatrixAt (I := I) x basis A p q *
              curvatureOperatorMatrixAt (I := I) x basis B p q) := h1
    _ = 4 * inner ℝ
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)))
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))) := by
          congr 1
          rw [tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt,
            tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt]
          exact (matrixInner_eq_sum
            (curvatureOperatorMatrixAt (I := I) x basis A)
            (curvatureOperatorMatrixAt (I := I) x basis B)).symm

omit [IsManifold I 1 M] [IsManifold I 2 M]
    in
theorem dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
    letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
    dist (A : Tensor04At (I := I) (M := M) x) (B : Tensor04At (I := I) (M := M) x) =
      2 * dist
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)))
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))) := by
  let : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let FA : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x))
  let FB : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis (B : Tensor04At (I := I) (M := M) x))
  have hAlg : (A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
    exact Submodule.sub_mem (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A.2 B.2
  have hFA : FA - FB = matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis
      ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x))) := by
    dsimp [FA, FB]
    rw [← matrixToEuclidean_sub]
    rw [← tensor04CurvatureOperatorMatrixAt_sub (I := I) basis
      (A : Tensor04At (I := I) (M := M) x) (B : Tensor04At (I := I) (M := M) x)]
  have hnorm : ‖(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)‖ ^ 2 =
      (2 * ‖FA - FB‖) ^ 2 := by
    calc
      ‖(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)‖ ^ 2
          = normSq0S (I := I) g x 4
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)) := by
            exact tensor0S_norm_sq_eq_normSq0S (I := I) g x
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x))
      _ = 4 * inner ℝ
            (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x))))
            (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) basis
              ((A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)))) := by
            rw [normSq0S]
            exact inner0S_algebraic_eq_four_mul_matrixInner (I := I) (M := M) g x basis horth
              ⟨(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x), hAlg⟩
              ⟨(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x), hAlg⟩
      _ = 4 * inner ℝ (FA - FB) (FA - FB) := by
            rw [hFA]
      _ = (2 * ‖FA - FB‖) ^ 2 := by
            rw [show inner ℝ (FA - FB) (FA - FB) = ‖FA - FB‖ ^ 2 by
              rw [norm_sq_eq_re_inner (𝕜 := ℝ) (FA - FB)]
              simp]
            ring
  rw [dist_eq_norm, dist_eq_norm]
  have h := (sq_eq_sq_iff_abs_eq_abs (‖(A : Tensor04At (I := I) (M := M) x) - (B : Tensor04At (I := I) (M := M) x)‖) (2 * ‖FA - FB‖)).mp hnorm
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg (FA - FB)))] at h
  exact h

omit [IsManifold I 1 M] [IsManifold I 2 M]
    in
theorem curvatureOperatorMatrixAt_eq_zero_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hA : curvatureOperatorMatrixAt (I := I) x basis A = 0) :
    A = 0 := by
  let : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  have h0 : matrixToEuclidean
      (tensor04CurvatureOperatorMatrixAt (I := I) basis
        ((0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x)) = 0 := by
    ext ij
    simp [matrixToEuclidean]
  have hA' : matrixToEuclidean
      (tensor04CurvatureOperatorMatrixAt (I := I) basis (A : Tensor04At (I := I) (M := M) x)) = 0 := by
    rw [tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt]
    rw [hA]
    simp [matrixToEuclidean]
    rfl
  have h := dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal
    (I := I) (M := M) g x basis horth
    A (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
  rw [hA', h0] at h
  have hdist : dist (A : Tensor04At (I := I) (M := M) x)
      ((0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x) = 0 := by
    rw [h]
    simp
  exact Subtype.ext (dist_eq_zero.mp hdist)

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
