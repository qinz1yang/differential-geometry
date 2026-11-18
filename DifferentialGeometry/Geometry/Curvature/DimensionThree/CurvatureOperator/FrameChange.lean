module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorBasis

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem curvatureOperatorMatrixAt_mem_iff_of_orthonormalBasis
    (g : SmoothRiemannianMetric I M) {x : M}
    {C : Set (Matrix (Fin 3) (Fin 3) Real)}
    (hC : ∀ O : Matrix (Fin 3) (Fin 3) Real,
      O.transpose * O = 1 → ∀ A : Matrix (Fin 3) (Fin 3) Real,
        A ∈ C → O.transpose * A * O ∈ C)
    {b b' : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (hb : OrthonormalBasisAt g x b) (hb' : OrthonormalBasisAt g x b')
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    curvatureOperatorMatrixAt (I := I) x b A ∈ C ↔
      curvatureOperatorMatrixAt (I := I) x b' A ∈ C := by
  let O : Matrix (Fin 3) (Fin 3) Real := bivectorFrameChangeMatrix g b b'
  let Rb : Matrix (Fin 3) (Fin 3) Real := curvatureOperatorMatrixAt (I := I) x b A
  let Rc : Matrix (Fin 3) (Fin 3) Real := curvatureOperatorMatrixAt (I := I) x b' A
  have hO : O * O.transpose = 1 := by
    simpa only [O] using bivectorFrameChangeMatrix_mul_transpose_of_orthonormal
      (I := I) (M := M) g b b' hb hb'
  have hO' : O.transpose * O = 1 := mul_eq_one_comm.mp hO
  have hconj : Rc = O.transpose * Rb * O := by
    simpa only [Rb, Rc, O, tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt]
      using tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal
        (I := I) (M := M) g b b' hb A
  have hrec : Rb = O * Rc * O.transpose := by
    rw [hconj]
    calc
      Rb = 1 * Rb * 1 := by simp
      _ = (O * O.transpose) * Rb * (O * O.transpose) := by rw [hO]
      _ = O * (O.transpose * Rb * O) * O.transpose := by noncomm_ring
  constructor
  · intro hM
    change Rc ∈ C
    rw [hconj]
    exact hC O hO' Rb hM
  · intro hM'
    change Rb ∈ C
    rw [hrec]
    simpa only [Matrix.transpose_transpose] using
      hC O.transpose hO Rc hM'

end DifferentialGeometry.Geometry.Curvature.DimensionThree
