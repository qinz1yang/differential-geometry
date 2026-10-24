import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Hessian
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField
import DifferentialGeometry.Geometry.Operator.Gradient.CotangentSharpSmoothness
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.Divergence.SharpGradient

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [IsManifold I 1 M]
variable [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

noncomputable def ricGradForm [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  partialEval0SField (I := I) (metricRicci (I := I) (M := M) g)
    (gradG (I := I) g ⟨_, hf⟩)

@[simp] theorem ricGradForm_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    ricGradForm (I := I) g hf x =
      tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
        (metricRicciAt (I := I) (M := M) g x) (gradG (I := I) g ⟨_, hf⟩ x) := by
  simp [ricGradForm]

noncomputable def ricGradVec [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
  ContMDiffSection.mk
    (fun x : M => cotangentSharp (I := I) g x
      (ricGradForm (I := I) g hf x))
    (cotangentSharp_gen_contMDiff_total (I := I) g
      (fun a j => by
        exact cotangentSection_chartComponent_contMDiffOn
          (I := I) (ricGradForm (I := I) g hf) a j))

@[simp] theorem ricGradVec_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    ricGradVec (I := I) g hf x =
      cotangentSharp (I := I) g x (ricGradForm (I := I) g hf x) :=
  rfl

noncomputable def ricDriftVec [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
  ContMDiffSection.mk
    (fun x : M => ricGradVec (I := I) g hf x -
      ((1 / 2 : Real) * metricScalarAt (I := I) (M := M) g x) •
        gradG (I := I) g ⟨_, hf⟩ x)
    ((ricGradVec (I := I) g hf).contMDiff.sub_section
      ((contMDiff_const.mul (metricScalar_smooth (I := I) (M := M) g)).smul_section
        (gradG (I := I) g ⟨_, hf⟩).contMDiff))

@[simp] theorem ricDriftVec_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    ricDriftVec (I := I) g hf x = ricGradVec (I := I) g hf x -
      ((1 / 2 : Real) * metricScalarAt (I := I) (M := M) g x) •
        gradG (I := I) g ⟨_, hf⟩ x :=
  rfl

theorem divergence_ricGradVec [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    divergence (I := I) (metricCov (I := I) (M := M) g)
        (fun y : M => ricGradVec (I := I) g hf y) x =
      (1 / 2 : Real) *
          mvfderiv (I := I)
            (fun y : M => metricScalarAt (I := I) (M := M) g y) x
            (gradG (I := I) g ⟨_, hf⟩ x) +
        inner02 (I := I) g x (metricRicciAt (I := I) (M := M) g x)
          (hessianSec (I := I) (metricCov (I := I) (M := M) g)
            (metricCov_smooth (I := I) (M := M) g) f hf x) := by
  have h := divergence_metricSharp_gradient_eq_inner_divergence_add_hessian
    (I := I) g (metricRicci (I := I) (M := M) g)
    (fun x v w => metricRicciAt_symm (I := I) (M := M) g x v w) f hf x
  have hleft : (fun y : M => ricGradVec (I := I) g hf y) =
      (fun y : M => cotangentSharp (I := I) g y
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 y
          (metricRicci (I := I) (M := M) g y)
          (gradientFun (I := I) g f y))) := by
    funext y
    rfl
  rw [hleft, h]
  congr 1
  have hdiv := metricRicci_divergence (I := I) (M := M) g x
    (gradientFun (I := I) g f x)
  rw [show nablaTensor (I := I) (M := M) g (metricRicci (I := I) (M := M) g) =
      metricNablaRic (I := I) (M := M) g from rfl]
  rw [hdiv, differential1FormFun_apply_eq_mvfderiv]
  rfl

theorem ricDriftDiv [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    divergenceG (I := I) g (ricDriftVec (I := I) g hf) x =
      inner02 (I := I) g x (metricRicciAt (I := I) (M := M) g x)
          (hessianSec (I := I) (metricCov (I := I) (M := M) g)
            (metricCov_smooth (I := I) (M := M) g) f hf x) -
        (1 / 2 : Real) * metricScalarAt (I := I) (M := M) g x *
          ΔG (I := I) g ⟨_, hf⟩ x := by
  let cov := metricCov (I := I) (M := M) g
  let G := gradG (I := I) g ⟨_, hf⟩
  let RG := ricGradVec (I := I) g hf
  let a : M -> Real := fun y =>
    (1 / 2 : Real) * metricScalarAt (I := I) (M := M) g y
  have ha : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) a := by
    exact contMDiff_const.mul (metricScalar_smooth (I := I) (M := M) g)
  have haMD : MDifferentiableAt I 𝓘(Real, Real) a x :=
    ha.contMDiffAt.mdifferentiableAt (by simp)
  have hbridge :
      divergence (I := I) cov (fun y : M => ricDriftVec (I := I) g hf y) x =
        divergenceG (I := I) g (ricDriftVec (I := I) g hf) x := by
    rw [show cov = LeviCivita (I := I) g by rfl]
    change divergence (I := I) (LeviCivita (I := I) g)
      (ricDriftVec (I := I) g hf).toFun x = _
    exact divergence_levi_eq (I := I) g (ricDriftVec (I := I) g hf) x
  have hdivRG :
      divergence (I := I) cov (fun y : M => RG y) x =
        (1 / 2 : Real) *
            mvfderiv (I := I)
              (fun y : M => metricScalarAt (I := I) (M := M) g y) x (G x) +
          inner02 (I := I) g x (metricRicciAt (I := I) (M := M) g x)
            (hessianSec (I := I) cov
              (metricCov_smooth (I := I) (M := M) g) f hf x) := by
    simpa only [cov, LeviCivita, metricCov, RG, G] using
      divergence_ricGradVec (I := I) g hf x
  have hdivaG :
      divergence (I := I) cov (fun y : M => a y • G y) x =
        a x * divergence (I := I) cov (fun y : M => G y) x +
          mvfderiv (I := I) a x (G x) := by
    rw [show (fun y : M => a y • G y) = a • fun y : M => G y by rfl]
    exact divergence_smul (I := I) (X := fun y : M => G y) (x := x) cov inferInstance haMD
      (G.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hLap :
      divergence (I := I) cov (fun y : M => G y) x = ΔG (I := I) g ⟨_, hf⟩ x := by
    rw [show cov = LeviCivita (I := I) g by rfl]
    rw [show (fun y : M => G y) = gradientFun (I := I) g f by
      funext y
      exact (gradient_eq_gradFun (I := I) g f y).symm]
    exact laplacian_levi_eq (I := I) g hf x
  have hda :
      mvfderiv (I := I) a x (G x) =
        (1 / 2 : Real) *
          mvfderiv (I := I)
            (fun y : M => metricScalarAt (I := I) (M := M) g y) x (G x) := by
    exact mvfderiv_const_mul_apply (I := I) (1 / 2 : Real) (G x)
      ((metricScalar_smooth (I := I) (M := M) g).contMDiffAt.mdifferentiableAt
        (by simp))
  rw [← hbridge]
  change divergence (I := I) cov
      (fun y : M => RG y - a y • G y) x = _
  calc
    divergence (I := I) cov (fun y : M => RG y - a y • G y) x =
        divergence (I := I) cov (fun y : M => RG y) x -
          divergence (I := I) cov (fun y : M => a y • G y) x := by
      rw [show (fun y : M => RG y - a y • G y) =
        (fun y : M => RG y) - fun y : M => a y • G y by rfl]
      exact divergence_sub (I := I)
        (X := fun y : M => RG y) (Y := fun y : M => a y • G y) (x := x) cov
        (RG.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        ((ha.smul_section G.contMDiff).contMDiffAt.mdifferentiableAt (by simp))
    _ = _ := by
      rw [hdivRG, hdivaG, hLap, hda]
      dsimp only [a]
      ring

theorem ricDriftAct [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M -> Real}
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) (x : M) :
    tangentSectionAction (I := I) (ricDriftVec (I := I) g hf) f x =
      metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (gradG (I := I) g ⟨_, hf⟩ x)
            (gradG (I := I) g ⟨_, hf⟩ x)) -
        (1 / 2 : Real) * metricScalarAt (I := I) (M := M) g x *
          g.inner x (gradG (I := I) g ⟨_, hf⟩ x) (gradG (I := I) g ⟨_, hf⟩ x) := by
  let fb : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  change tangentSectionAction (I := I) (ricDriftVec (I := I) g hf) (⇑fb) x =
    metricRicciAt (I := I) (M := M) g x
        (vec2 (I := I) (gradG (I := I) g fb x)
          (gradG (I := I) g fb x)) -
      (1 / 2 : Real) * metricScalarAt (I := I) (M := M) g x *
        g.inner x (gradG (I := I) g fb x) (gradG (I := I) g fb x)
  rw [tangentSectionAction_eq_inner_grad_g (I := I) g fb
    (ricDriftVec (I := I) g hf) x]
  simp only [ricDriftVec_apply, map_sub, map_smul,
    sub_apply, smul_apply,
    ricGradVec_apply, cotangentSharp_inner_eval, ricGradForm_apply,
    tensor0S_curry_one_apply, smul_eq_mul]
  rfl

end DifferentialGeometry.Geometry.Curvature

end
