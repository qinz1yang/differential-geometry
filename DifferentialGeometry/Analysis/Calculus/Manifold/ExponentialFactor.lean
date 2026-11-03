module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] [IsManifold I ∞ M] in
private lemma hasMFDerivAt_rexp {f : M → ℝ} {x : M}
    {f' : TangentSpace I x →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f x f') :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (f y)) x
      (Real.exp (f x) • f') := by
  have hexp := (Real.hasDerivAt_exp (f x)).hasFDerivAt.hasMFDerivAt
  refine (hexp.comp x hf).congr_mfderiv ?_
  ext v
  change f' v * Real.exp (f x) = Real.exp (f x) * f' v
  exact mul_comm _ _

omit [I.Boundaryless] [IsManifold I ∞ M] in
private lemma mfderiv_exp_neg_toLinearMap {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    (mfderiv I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(f y))) x).toLinearMap =
      (-Real.exp (-(f x))) • (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap := by
  ext v
  have hv := congrArg (fun L => L v)
    (hasMFDerivAt_rexp (I := I) hf.hasMFDerivAt.neg).mfderiv
  apply hv.trans
  change Real.exp (-(f x)) * (-(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)) =
    -Real.exp (-(f x)) * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)
  ring

theorem exists_const_mul_exp_of_mfderiv_eq_smul [ConnectedSpace M]
    {R f : M → ℝ} (hR : ContMDiff I 𝓘(ℝ, ℝ) ∞ R)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ x, mfderiv I 𝓘(ℝ, ℝ) R x = R x • mfderiv I 𝓘(ℝ, ℝ) f x) :
    ∃ c : ℝ, ∀ x, R x = c * Real.exp (f x) := by
  let q : M → ℝ := fun x => R x * Real.exp (-(f x))
  have hRdiff (x : M) : MDifferentiableAt I 𝓘(ℝ, ℝ) R x :=
    hR.mdifferentiableAt (by simp)
  have hfdiff (x : M) : MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
    hf.mdifferentiableAt (by simp)
  have hexpdiff (x : M) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(f y))) x :=
    Real.differentiableAt_exp.mdifferentiableAt.comp x (hfdiff x).neg
  have hqdiff : MDifferentiable I 𝓘(ℝ, ℝ) q := by
    intro x
    exact (hRdiff x).mul (hexpdiff x)
  have hqzero : ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) q x = 0 := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    apply (NormedSpace.fromTangentSpace (q x)).injective
    rw [← mvfderiv_real_eq_mfderiv I q x v]
    change mvfderiv I q x v = 0
    have hmvR : mvfderiv I R x v = R x * mvfderiv I f x v := by
      change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) R x v) =
        R x * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)
      rw [h x]
      rfl
    have hmvExp : mvfderiv I (fun y : M => Real.exp (-(f y))) x v =
        (-Real.exp (-(f x))) * mvfderiv I f x v := by
      change (show ℝ from
          (mfderiv I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(f y))) x).toLinearMap v) =
        (-Real.exp (-(f x))) * (show ℝ from
          (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap v)
      have hv := congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L v)
        (mfderiv_exp_neg_toLinearMap (hfdiff x))
      change (show ℝ from
          (mfderiv I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(f y))) x).toLinearMap v) =
        (-Real.exp (-(f x))) * (show ℝ from
          (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap v) at hv
      exact hv
    rw [mvfderiv_mul_at (I := I) (f := R)
      (g := fun y : M => Real.exp (-(f y))) v (hRdiff x) (hexpdiff x),
      hmvR, hmvExp]
    ring
  have hloc : IsLocallyConstant q :=
    DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero hqdiff hqzero
  obtain ⟨c, hc⟩ := hloc.exists_eq_const
  refine ⟨c, fun x => ?_⟩
  have hcx := congrFun hc x
  change R x * Real.exp (-(f x)) = c at hcx
  have hexp : Real.exp (f x) ≠ 0 := ne_of_gt (Real.exp_pos _)
  calc
    R x = (R x * Real.exp (-(f x))) * Real.exp (f x) := by
      rw [Real.exp_neg]
      field_simp
    _ = c * Real.exp (f x) := by rw [hcx]

end DifferentialGeometry.Analysis
