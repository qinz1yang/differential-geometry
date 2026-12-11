module

public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DifferentialGeometry.Geometry.Bundle.Section

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection.Realization

noncomputable section

open scoped Manifold ContDiff
open _root_.Bundle

section SmoothRicciFlowContext

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

instance smoothSectionScalarTower :
    IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  smul_assoc r f s := by ext x; exact mul_smul (r : ℝ) (f x : ℝ) (s x)

noncomputable instance invertible2SmoothFunctions :
    Invertible (2 : C^∞⟮I, M; ℝ⟯) where
  invOf := algebraMap ℝ C^∞⟮I, M; ℝ⟯ (1/2 : ℝ)
  invOf_mul_self := by
    apply ContMDiffMap.ext; intro x
    have h2eval (y : M) : (2 : C^∞⟮I, M; ℝ⟯) y = (2 : ℝ) := by
      have h2a : (2 : C^∞⟮I, M; ℝ⟯) * (1 : C^∞⟮I, M; ℝ⟯) = (2 : C^∞⟮I, M; ℝ⟯) := mul_one _
      have h_two_eq : (2 : C^∞⟮I, M; ℝ⟯) = (1 : C^∞⟮I, M; ℝ⟯) + (1 : C^∞⟮I, M; ℝ⟯) := by norm_num
      have := DFunLike.congr_fun h_two_eq y
      simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_one, Pi.one_apply] at this
      linarith
    have : (algebraMap ℝ C^∞⟮I, M; ℝ⟯ (1/2 : ℝ) * (2 : C^∞⟮I, M; ℝ⟯)) x =
        (1/2 : ℝ) * (2 : C^∞⟮I, M; ℝ⟯) x := by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Algebra.algebraMap_eq_smul_one,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_one,
        Pi.one_apply, mul_one]
    rw [this, h2eval, ContMDiffMap.coe_one, Pi.one_apply]; norm_num
  mul_invOf_self := by
    apply ContMDiffMap.ext; intro x
    have h2eval (y : M) : (2 : C^∞⟮I, M; ℝ⟯) y = (2 : ℝ) := by
      have h2a : (2 : C^∞⟮I, M; ℝ⟯) * (1 : C^∞⟮I, M; ℝ⟯) = (2 : C^∞⟮I, M; ℝ⟯) := mul_one _
      have h_two_eq : (2 : C^∞⟮I, M; ℝ⟯) = (1 : C^∞⟮I, M; ℝ⟯) + (1 : C^∞⟮I, M; ℝ⟯) := by norm_num
      have := DFunLike.congr_fun h_two_eq y
      simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_one, Pi.one_apply] at this
      linarith
    have : ((2 : C^∞⟮I, M; ℝ⟯) * algebraMap ℝ C^∞⟮I, M; ℝ⟯ (1/2 : ℝ)) x =
        (2 : C^∞⟮I, M; ℝ⟯) x * (1/2 : ℝ) := by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Algebra.algebraMap_eq_smul_one,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_one,
        Pi.one_apply, mul_one]
    rw [this, h2eval, ContMDiffMap.coe_one, Pi.one_apply]; norm_num

end SmoothRicciFlowContext

end

end DifferentialGeometry.Geometry.Connection.Realization
