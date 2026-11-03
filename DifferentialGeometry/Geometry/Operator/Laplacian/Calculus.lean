module

public import DifferentialGeometry.Geometry.Operator.Family.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

private theorem gradientFun_sq_of_differentiable
    (g : SmoothRiemannianMetric I M) {f : M → Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    gradientFun (I := I) g (fun y : M => f y ^ 2) x =
      (2 * f x) • gradientFun (I := I) g f x := by
  have hcomp := gradientFun_comp (I := I) g
    (φ := fun u : Real => u ^ 2) (f := f) (x := x)
    (by fun_prop) hf
  rw [hcomp, deriv_pow_field]
  norm_num

private theorem gradientFun_const_mul_sq
    (g : SmoothRiemannianMetric I M) (c : Real) {f : M → Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    gradientFun (I := I) g (fun y : M => c * f y ^ 2) x =
      (2 * c * f x) • gradientFun (I := I) g f x := by
  have hcomp := gradientFun_comp (I := I) g
    (φ := fun u : Real => c * u ^ 2) (f := f) (x := x)
    (by fun_prop) hf
  rw [hcomp, deriv_const_mul_field, deriv_pow_field]
  norm_num
  ring_nf

theorem laplacianAt_sub_sq_of_regular
    (G : MetricConnectionFamily (I := I) (M := M) Time)
    (t : Time) (f g : M → Real) (c : Real) (x : M)
    (hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hg : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) g y)
    (hgradf : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) f y) x)
    (hgradg : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) g y) x) :
    laplacianAt (I := I) G t (fun y : M => f y - c * g y ^ 2) x =
      laplacianAt (I := I) G t f x -
        c * (2 * g x * laplacianAt (I := I) G t g x +
          2 * (G.metric t).inner x (gradientFun (I := I) (G.metric t) g x)
            (gradientFun (I := I) (G.metric t) g x)) := by
  have hg2 : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) (fun y : M => g y ^ 2) y :=
    fun y => (hg y).pow 2
  have hcg2 : ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => c * g y ^ 2) y := by
    intro y
    have hfun : (fun z : M => c * g z ^ 2) =
        ((fun _ : M => c) * fun z : M => g z ^ 2) := by
      funext z
      rfl
    rw [hfun]
    exact (mdifferentiableAt_const (c := c)).mul (hg2 y)
  have hgrad_g2 : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (fun z : M => g z ^ 2) y) x := by
    have hsec : (T% fun y : M =>
          gradientFun (I := I) (G.metric t) (fun z : M => g z ^ 2) y) =ᶠ[nhds x]
        (T% fun y : M =>
          ((2 : Real) • g) y • gradientFun (I := I) (G.metric t) g y) := by
      filter_upwards with y
      change (⟨y, gradientFun (I := I) (G.metric t) (fun z : M => g z ^ 2) y⟩ :
        TotalSpace E (TangentSpace I)) =
        ⟨y, ((2 : Real) • g) y • gradientFun (I := I) (G.metric t) g y⟩
      rw [gradientFun_sq_of_differentiable (I := I) (G.metric t) (hg y)]
      simp only [Pi.smul_apply, smul_eq_mul]
    exact (((hg x).const_smul (2 : Real)).smul_section hgradg).congr_of_eventuallyEq hsec
  have hgrad_cg2 : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (G.metric t) (fun z : M => c * g z ^ 2) y) x := by
    have hsec : (T% fun y : M =>
          gradientFun (I := I) (G.metric t) (fun z : M => c * g z ^ 2) y) =ᶠ[nhds x]
        (T% fun y : M =>
          ((2 * c) • g) y • gradientFun (I := I) (G.metric t) g y) := by
      filter_upwards with y
      change (⟨y, gradientFun (I := I) (G.metric t) (fun z : M => c * g z ^ 2) y⟩ :
        TotalSpace E (TangentSpace I)) =
        ⟨y, ((2 * c) • g) y • gradientFun (I := I) (G.metric t) g y⟩
      rw [gradientFun_const_mul_sq (I := I) (G.metric t) c (hg y)]
      simp only [Pi.smul_apply, smul_eq_mul]
    exact (((hg x).const_smul (2 * c)).smul_section hgradg).congr_of_eventuallyEq hsec
  have harg : (fun y : M => c * g y ^ 2) = c • (fun y : M => g y ^ 2) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
  have hs := laplacianAt_sub (I := I) G t (f := f)
    (h := fun y : M => c * g y ^ 2) (x := x) hf hcg2 hgradf hgrad_cg2
  have hm := laplacianAt_smul (I := I) G t c
    (f := fun y : M => g y ^ 2) (x := x) hg2 hgrad_g2
  have hq := laplacianAt_sq (I := I) G t (f := g) (x := x)
    hg (hg x) hgradg ((hg x).smul_section hgradg)
  rw [hs]
  rw [harg]
  rw [hm, hq]
  simp only [gradientAt_eq]

end DifferentialGeometry.Geometry.Operator
