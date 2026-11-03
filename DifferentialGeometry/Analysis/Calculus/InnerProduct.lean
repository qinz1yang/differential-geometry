module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Analysis

variable {E EM : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_inner {F G : M → E} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, E) F x)
    (hG : MDifferentiableAt I 𝓘(ℝ, E) G x) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun b => ⟪F b, G b⟫) x v =
      ⟪(show E from mfderiv I 𝓘(ℝ, E) F x v), G x⟫ +
        ⟪F x, (show E from mfderiv I 𝓘(ℝ, E) G x v)⟫ := by
  have hB : HasMFDerivAt 𝓘(ℝ, E × E) 𝓘(ℝ, ℝ) (fun p : E × E => ⟪p.1, p.2⟫) (F x, G x)
      (fderivInnerCLM ℝ (F x, G x)) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E) |>.hasFDerivAt (F x, G x)).hasMFDerivAt
  have hpair : HasMFDerivAt I 𝓘(ℝ, E × E) (fun b => (F b, G b)) x
      ((mfderiv I 𝓘(ℝ, E) F x).prod (mfderiv I 𝓘(ℝ, E) G x)) :=
    (MDifferentiableAt.hasMFDerivAt hF).prodMk (MDifferentiableAt.hasMFDerivAt hG)
  have hcomp := (hB.comp x hpair).mfderiv
  rw [show (fun b => ⟪F b, G b⟫) =
      (fun p : E × E => ⟪p.1, p.2⟫) ∘ (fun b => (F b, G b)) from rfl, hcomp]
  change ⟪F x, (show E from mfderiv I 𝓘(ℝ, E) G x v)⟫ +
      ⟪(show E from mfderiv I 𝓘(ℝ, E) F x v), G x⟫ =
    ⟪(show E from mfderiv I 𝓘(ℝ, E) F x v), G x⟫ +
      ⟪F x, (show E from mfderiv I 𝓘(ℝ, E) G x v)⟫
  ring

theorem mfderiv_inner_left {F : M → E} {x : M} (w : E)
    (hF : MDifferentiableAt I 𝓘(ℝ, E) F x) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun b => ⟪w, F b⟫) x v =
      ⟪w, (show E from mfderiv I 𝓘(ℝ, E) F x v)⟫ := by
  have h := mfderiv_inner (I := I) (M := M) (F := fun _ => w) (G := F)
    mdifferentiableAt_const hF v
  have hzero : (show E from mfderiv I 𝓘(ℝ, E) (fun _ => w) x v) = 0 := by
    rw [mfderiv_const]
    rfl
  rw [hzero] at h
  simpa [inner_zero_left] using h

end DifferentialGeometry.Analysis
