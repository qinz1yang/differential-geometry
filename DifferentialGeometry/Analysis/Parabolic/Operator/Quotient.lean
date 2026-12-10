module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import DifferentialGeometry.Analysis.Parabolic.Energy.ParabolicLocalAlgebra

public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem parabolicOperator_div_eq_of_value_eq_zero_of_gradient_eq_zero
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (T t : ℝ) (X : ℝ → (x : M) → TangentSpace I x)
    (b d : ℝ → M → ℝ) (x : M)
    (hb : b t x = 0) (hd : d t x = 1)
    (hgrad : gradientFun (I := I) (G.metric t) (d t) x = 0)
    (hbtime : DifferentiableWithinAt ℝ (fun s => b s x) (Icc 0 T) t)
    (hdtime : DifferentiableWithinAt ℝ (fun s => d s x) (Icc 0 T) t)
    (hbspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (b t) x)
    (hdspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (d t) x) :
    parabolicOperatorWithDrift G T X (fun s y => b s y / d s y) t x =
      parabolicOperatorWithDrift G T X b t x := by
  have hdne : d t x ≠ 0 := by
    rw [hd]
    norm_num
  have hnear : ∀ᶠ y in 𝓝 x, d t y ≠ 0 :=
    hdspace.continuousAt.eventually_ne hdne
  have hbevent :
      ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (b t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hbspace
  have hdevent :
      ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (d t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hdspace
  have hbin :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (b t) y :=
    hbevent.mono fun y hy => hy.mdifferentiableAt (by simp)
  have hdin :
      ∀ᶠ y in 𝓝 x,
        MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => (d t z)⁻¹) y :=
    (hdevent.and hnear).mono fun y hy =>
      (hy.1.inv₀ hy.2).mdifferentiableAt (by simp)
  have hditime :
      DifferentiableWithinAt ℝ (fun s => (d s x)⁻¹) (Icc 0 T) t :=
    hdtime.inv hdne
  have hbgrad :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% fun y =>
          gradientFun (I := I) (G.metric t) (b t) y) x :=
    (gradientFun_contMDiffAt_one (G.metric t) hbspace).mdifferentiableAt
      (by simp)
  have hdiAt :
      ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => (d t y)⁻¹) x :=
    hdspace.inv₀ hdne
  have hdigradReg :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% fun y =>
          gradientFun (I := I) (G.metric t)
            (fun z => (d t z)⁻¹) y) x :=
    (gradientFun_contMDiffAt_one (G.metric t) hdiAt).mdifferentiableAt
      (by simp)
  have hdigrad :
      gradientFun (I := I) (G.metric t)
        (fun y => (d t y)⁻¹) x = 0 := by
    have h :=
      gradientFun_comp (I := I) (G.metric t)
        (φ := fun r : ℝ => r⁻¹) (f := d t)
        (hasDerivAt_inv hdne).differentiableAt
        (hdspace.mdifferentiableAt (by simp))
    simpa only [hgrad, smul_zero] using h
  have hm :=
    parabolic_mul_local G T X
      b (fun s y => (d s y)⁻¹) t x
      hbtime hditime hbin hdin
      hbgrad hdigradReg
  simpa only [div_eq_mul_inv, hb, hd, inv_one,
    zero_mul, one_mul, Family.gradientAt, hdigrad, map_zero,
    mul_zero, sub_zero, zero_add] using hm

theorem parabolicOperatorWithDrift_add_div_of_eq_zero
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (T t : ℝ) (b d : ℝ → M → ℝ) (x : M) (ell : ℝ)
    (hb : b t x = 0) (hd : d t x = 1)
    (hgrad : gradientFun (I := I) (G.metric t) (d t) x = 0)
    (hbtime : DifferentiableWithinAt ℝ (fun s => b s x) (Icc 0 T) t)
    (hdtime : DifferentiableWithinAt ℝ (fun s => d s x) (Icc 0 T) t)
    (hbspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (b t) x)
    (hdspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (d t) x) :
    parabolicOperatorWithDrift G T (fun _ _ => 0)
        (fun s y => ell + b s y / d s y) t x =
      parabolicOperatorWithDrift G T (fun _ _ => 0) b t x := by
  let q := fun s y => b s y / d s y
  have hdne : d t x ≠ 0 := by
    rw [hd]
    norm_num
  have hnear : ∀ᶠ y in 𝓝 x, d t y ≠ 0 :=
    hdspace.continuousAt.eventually_ne hdne
  have hqtime :
      DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 T) t :=
    hbtime.div hdtime hdne
  have hbevent :
      ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (b t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hbspace
  have hdevent :
      ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (d t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).mp hdspace
  have hqspace :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y :=
    (hbevent.and (hdevent.and hnear)).mono fun y hy =>
      (hy.1.mdifferentiableAt (by simp)).mul
        ((hy.2.1.inv₀ hy.2.2).mdifferentiableAt (by simp))
  have hqAt : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (q t) x :=
    hbspace.div₀ hdspace hdne
  have hqgrad :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% fun y =>
          gradientFun (I := I) (G.metric t) (q t) y) x :=
    (gradientFun_contMDiffAt_one (G.metric t) hqAt).mdifferentiableAt
      (by simp)
  have hcspace :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun _ : M => ell) y :=
    Eventually.of_forall fun _ => mdifferentiableAt_const
  have hcgrad :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (T% fun y =>
          gradientFun (I := I) (G.metric t) (fun _ : M => ell) y) x := by
    simp only [gradientFun_const]
    exact mdifferentiableAt_zeroSection
      (𝕜 := ℝ) (F := E) (E := TangentSpace I)
  have hPconst :
      parabolicOperatorWithDrift G T (fun _ _ => 0)
        (fun _ _ => ell) t x = 0 := by
    unfold parabolicOperatorWithDrift Family.heatOperatorWithDrift Family.laplacianAt
    rw [laplacian_const]
    simp only [derivWithin_fun_const, Family.driftTerm, Family.gradientAt,
      gradientFun_const, map_zero, add_zero, sub_zero]
    rfl
  have hadd :=
    parabolic_add_local G T (fun _ _ => 0)
      (fun _ _ => ell) q t x
      (differentiableWithinAt_const ell) hqtime
      hcspace hqspace hcgrad hqgrad
  have hPadd :
      parabolicOperatorWithDrift G T (fun _ _ => 0)
        (fun s y => ell + q s y) t x =
      parabolicOperatorWithDrift G T (fun _ _ => 0) q t x := by
    rw [hadd, hPconst, zero_add]
  have hquot :=
    parabolicOperator_div_eq_of_value_eq_zero_of_gradient_eq_zero
      G T t (fun _ _ => 0) b d x hb hd hgrad
      hbtime hdtime hbspace hdspace
  exact hPadd.trans hquot

end DifferentialGeometry.Analysis.Parabolic
