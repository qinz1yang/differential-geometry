module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
public import DifferentialGeometry.Analysis.Multilinear.Alternating.ExteriorPower.Simple

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem mem_algebraicCurvatureOperatorNonnegativeCone_iff_forall_sectionalNonnegative
    {x : M} (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    A ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) ↔
      ∀ a b : TangentSpace I x,
        0 ≤ tensor04StandardAt (I := I) (M := M)
          (A : Tensor04At (I := I) (M := M) x) a b b a := by
  constructor
  · intro hA a b
    have h := mem_algebraicCurvatureOperatorNonnegativeCone.mp hA 1
      (fun _ : Fin 1 => 1) (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    simpa only [algebraicCurvatureOperatorQuadraticEval, Fin.sum_univ_one,
      one_mul] using h
  · intro hsec
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    let basis : Module.Basis (Fin 3) Real (TangentSpace I x) :=
      Module.finBasisOfFinrankEq Real (TangentSpace I x) hdim
    let z : Fin 3 → Real := fun i =>
      ∑ k : Fin n, c k *
        (basis.repr (v k) (Analysis.LinearAlgebra.bivectorIndex3 i).1 *
          basis.repr (w k) (Analysis.LinearAlgebra.bivectorIndex3 i).2 -
          basis.repr (v k) (Analysis.LinearAlgebra.bivectorIndex3 i).2 *
            basis.repr (w k) (Analysis.LinearAlgebra.bivectorIndex3 i).1)
    obtain ⟨a₀, b₀, hab₀⟩ := exteriorPower.exists_wedge_coordinates z
    have hpair (i : Fin 3) :
        exteriorPower.pairIndex i = Analysis.LinearAlgebra.bivectorIndex3 i := by
      fin_cases i <;> simp [exteriorPower.pairIndex, Analysis.LinearAlgebra.bivectorIndex3]
    have hab : ∀ i : Fin 3,
        a₀ (Analysis.LinearAlgebra.bivectorIndex3 i).1 * b₀ (Analysis.LinearAlgebra.bivectorIndex3 i).2 -
          a₀ (Analysis.LinearAlgebra.bivectorIndex3 i).2 * b₀ (Analysis.LinearAlgebra.bivectorIndex3 i).1 = z i := by
      intro i
      simpa only [hpair i] using hab₀ i
    let a : TangentSpace I x := basis.equivFun.symm a₀
    let b : TangentSpace I x := basis.equivFun.symm b₀
    have ha (i : Fin 3) : basis.repr a i = a₀ i :=
      congrFun (basis.equivFun.apply_symm_apply a₀) i
    have hb (i : Fin 3) : basis.repr b i = b₀ i :=
      congrFun (basis.equivFun.apply_symm_apply b₀) i
    have hQ : algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w =
        ∑ i : Fin 3, ∑ j : Fin 3, z i * z j *
          DimensionThree.curvatureOperatorMatrixAt (I := I) x basis A i j := by
      simpa only [z] using
        (DimensionThree.algebraicCurvatureOperatorQuadraticEval_eq_bivectorQuad
          (I := I) (M := M) x basis A c v w)
    have hAeq : tensor04StandardAt (I := I) (M := M)
        (A : Tensor04At (I := I) (M := M) x) a b b a =
        ∑ i : Fin 3, ∑ j : Fin 3, z i * z j *
          DimensionThree.curvatureOperatorMatrixAt (I := I) x basis A i j := by
      have h := DimensionThree.algebraicCurvatureOperatorQuadraticEval_eq_bivectorQuad
        (I := I) (M := M) x basis A (n := 1)
        (c := fun _ : Fin 1 => 1) (v := fun _ : Fin 1 => a) (w := fun _ : Fin 1 => b)
      simpa only [algebraicCurvatureOperatorQuadraticEval, Fin.sum_univ_one, one_mul,
        ha, hb, hab] using h
    rw [hQ, ← hAeq]
    exact hsec a b

end DifferentialGeometry.Geometry.Curvature
