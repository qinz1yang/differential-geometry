module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

theorem mfderiv_const_sub_real {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (b : ℝ) :
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => b - f y) x) =
      -(show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x) := by
  change (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) ((fun _ : M => b) - f) x) = _
  erw [mfderiv_sub mdifferentiableAt_const hf,mfderiv_const,zero_sub]
  rfl

theorem mvfderiv_convex_comb {f h : M → ℝ} {x : M} (τ : ℝ)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hh : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x)
    (W : TangentSpace I x) :
    mvfderiv (I := I) (fun z => (1 - τ) * f z + τ * h z) x W =
      (1 - τ) * mvfderiv (I := I) f x W + τ * mvfderiv (I := I) h x W := by
  have hf0 : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hh0 : MDifferentiableAt I 𝓘(ℝ, ℝ) h x := hh.mdifferentiableAt (by simp)
  have hf1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => (1 - τ) • f z) x :=
    hf0.const_smul (1 - τ)
  have hh1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => τ • h z) x :=
    hh0.const_smul τ
  have hc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M => (1 - τ)) x :=
    mdifferentiableAt_const
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M => τ) x :=
    mdifferentiableAt_const
  have hsm1 : mvfderiv (I := I) ((fun _ : M => (1 - τ)) • f) x =
      (1 - τ) • mvfderiv (I := I) f x := by
    rw [mvfderiv_smul hc hf0, mvfderiv_const]
    simp
  have hsm2 : mvfderiv (I := I) ((fun _ : M => τ) • h) x =
      τ • mvfderiv (I := I) h x := by
    rw [mvfderiv_smul hd hh0, mvfderiv_const]
    simp
  change mvfderiv I ((fun z => (1 - τ) • f z) + fun z => τ • h z) x W =
    (1 - τ) * mvfderiv I f x W + τ * mvfderiv I h x W
  rw [mvfderiv_add hf1 hh1,
    show mvfderiv I (fun z => (1 - τ) • f z) x = (1 - τ) • mvfderiv I f x from hsm1,
    show mvfderiv I (fun z => τ • h z) x = τ • mvfderiv I h x from hsm2,
    add_apply, smul_apply, smul_apply]
  rfl

theorem mfderiv_sum_smul {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    (f : M → N) (x : M) {ι : Type*} (t : Finset ι) (a : ι → ℝ) (v : ι → TangentSpace I x) :
    (mfderiv I I' f x (∑ i ∈ t, a i • v i) : E') =
      ∑ i ∈ t, a i • (mfderiv I I' f x (v i) : E') := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (mfderiv I I' f x).map_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, map_smul, ih]

theorem mfderiv_add_smul_real_apply_one (z v : ℂ) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => z + t • v) s (1 : ℝ) = v := by
  have h : HasFDerivAt (fun t : ℝ => z + t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) s :=
    ((hasFDerivAt_id (x := s)).smul_const v).const_add z
  rw [mfderiv_eq_fderiv, h.fderiv]
  change ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • v = v
  simp

theorem contMDiffAt_add_smul_real (z v : ℂ) (s : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => z + t • v) s :=
  (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => z + t • v) s).contMDiffAt

theorem mfderiv_comp_add_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
    {F : ℂ → Q} {z v : ℂ} {s : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) I F (z + s • v)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => F (z + t • v)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) I F (z + s • v) v := by
  have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := I)
    (f := fun t : ℝ => z + t • v) (g := F) (x := s) hF
    ((contMDiffAt_add_smul_real z v s).mdifferentiableAt (by decide))
    (1 : ℝ)
  have hlin : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => z + t • v) s)
      (1 : ℝ) = v :=
    mfderiv_add_smul_real_apply_one z v s
  rw [hlin, Function.comp_def] at h1
  exact h1

end DifferentialGeometry.Manifold
