module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Parameter
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Compactness.UniformPositivity

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem varField_smoothAt
    (f : ℝ → ℝ → M)
    {t : ℝ}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => f p.1 p.2) (0, t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => f s t) 0 (1 : ℝ)) :
            TangentBundle I M)) t := by
  let fSwap : ℝ → ℝ → M := fun t s => f s t
  have hswap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => fSwap p.1 p.2) (t, 0) := by
    exact hf.comp (t, 0) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent ∞
      (fun p : ℝ × ℝ => (⟨p.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (t, 0) := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_snd, ?_⟩
    convert (contMDiffAt_const (c := (1 : ℝ)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun _ : ℝ × ℝ => (1 : ℝ)) (t, 0)) using 1
    funext p
    simp only [TangentBundle.trivializationAt_apply, mfld_simps, chartAt_self_eq,
      fderivWithin_univ, fderiv_id]
    rfl
  have hvel := _root_.ContMDiffAt.partial_mfderiv_apply
    (IP := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (I := I) (P := ℝ) (N := ℝ) (m := ∞) (n := ∞)
    (Φ := fun (p : ℝ) (u : ℝ) => fSwap p u) (w := fun (p : ℝ × ℝ) => (1 : ℝ))
    hswap hw (by simp)
  have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => (t, (0 : ℝ))) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  change ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
    ((fun p : ℝ × ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (fSwap p.1 p.2)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => fSwap p.1 u) p.2 (1 : ℝ)) :
          TangentBundle I M)) ∘ fun r : ℝ => (r, 0)) t
  exact hvel.comp t hincl

theorem varField_smoothOn
    (f : ℝ → ℝ → M)
    {s : Set ℝ}
    (hf : ∀ t ∈ s, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => f p.1 p.2) (0, t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => f u t) 0 (1 : ℝ)) :
            TangentBundle I M)) s := by
  intro t ht
  exact (varField_smoothAt (I := I) f (hf t ht)).contMDiffWithinAt

theorem varField_smooth
    (f : ℝ → ℝ → M)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => f s t) 0 (1 : ℝ)) :
            TangentBundle I M)) := by
  let fSwap : ℝ → ℝ → M := fun t s => f s t
  have hswap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => fSwap p.1 p.2) := by
    exact hf.comp (contMDiff_snd.prodMk contMDiff_fst)
  intro t
  exact varField_smoothAt (I := I) f hf.contMDiffAt

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
