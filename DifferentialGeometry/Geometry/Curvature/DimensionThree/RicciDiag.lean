module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional Real E] [IsManifold I ∞ M] in
theorem diag_neg {x : M}
    {Ric : Tensor02At (I := I) (M := M) x}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    {scalar l1 l2 l3 : Real}
    (hdiag : RicciDiagAt (I := I) Ric scalar l1 l2 l3 basis) :
    RicciDiagAt (I := I) (-Ric) (-scalar) (-l1) (-l2) (-l3) basis := by
  rcases hdiag with ⟨hscalar, hric⟩
  constructor
  · unfold ricciEigenScalar3 at hscalar ⊢
    linarith
  · intro i j
    have hij := hric i j
    fin_cases i <;> fin_cases j <;>
      simpa [ricciCompAt_apply, ricciDiag3] using congrArg Neg.neg hij

theorem ricciEndAt_orthonormal_of_ricciDiagAt {x : M}
    (g : SmoothRiemannianMetric I M)
    {Ric : Tensor02At (I := I) (M := M) x}
    {scalar l1 l2 l3 : Real}
    {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (hdiag : RicciDiagAt (I := I) Ric scalar l1 l2 l3 basis) :
    ricciEndAt (I := I) g Ric (basis 0) = l1 • basis 0 /\
      ricciEndAt (I := I) g Ric (basis 1) = l2 • basis 1 /\
      ricciEndAt (I := I) g Ric (basis 2) = l3 • basis 2 := by
  classical
  let T := ricciEndAt (I := I) g Ric
  have hdiagComp := hdiag.2
  have h0 : T (basis 0) = l1 • basis 0 := by
    apply eq_of_inner_basis_eq (I := I) g x basis
    intro j
    calc
      g.inner x (T (basis 0)) (basis j) =
          Ric (vec2 (I := I) (basis 0) (basis j)) := by
            exact ricciEnd_inner (I := I) g Ric (basis 0) (basis j)
      _ = ricciDiag3 l1 l2 l3 0 j := by
            simpa [ricciCompAt_apply] using hdiagComp 0 j
      _ = g.inner x (l1 • basis 0) (basis j) := by
            fin_cases j <;> simp [ricciDiag3, delta3, horth 0 0, horth 0 1, horth 0 2]
  have h1 : T (basis 1) = l2 • basis 1 := by
    apply eq_of_inner_basis_eq (I := I) g x basis
    intro j
    calc
      g.inner x (T (basis 1)) (basis j) =
          Ric (vec2 (I := I) (basis 1) (basis j)) := by
            exact ricciEnd_inner (I := I) g Ric (basis 1) (basis j)
      _ = ricciDiag3 l1 l2 l3 1 j := by
            simpa [ricciCompAt_apply] using hdiagComp 1 j
      _ = g.inner x (l2 • basis 1) (basis j) := by
            fin_cases j <;> simp [ricciDiag3, delta3, horth 1 0, horth 1 1, horth 1 2]
  have h2 : T (basis 2) = l3 • basis 2 := by
    apply eq_of_inner_basis_eq (I := I) g x basis
    intro j
    calc
      g.inner x (T (basis 2)) (basis j) =
          Ric (vec2 (I := I) (basis 2) (basis j)) := by
            exact ricciEnd_inner (I := I) g Ric (basis 2) (basis j)
      _ = ricciDiag3 l1 l2 l3 2 j := by
            simpa [ricciCompAt_apply] using hdiagComp 2 j
      _ = g.inner x (l3 • basis 2) (basis j) := by
            fin_cases j <;> simp [ricciDiag3, delta3, horth 2 0, horth 2 1, horth 2 2]
  exact ⟨h0, h1, h2⟩

end DifferentialGeometry.Geometry.Curvature
