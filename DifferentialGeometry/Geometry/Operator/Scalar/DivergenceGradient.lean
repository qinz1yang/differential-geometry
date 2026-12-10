module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private theorem mvfderiv_normGradSqFun_eq_two_hess
    (g : SmoothRiemannianMetric I M) {f : M → Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) (v : TangentSpace I x) :
    mvfderiv (I := I) (normGradSqFun (I := I) g f) x v =
      2 * hessFun (I := I) g f x v (gradientFun (I := I) g f x) := by
  have hgrad_smooth : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := TangentSpace I) y (gradFun (I := I) g f y)) :=
    gradFun_contMDiff_total (I := I) g hf
  have hgrad_at : MDiffAt (T% fun y : M => gradFun (I := I) g f y) x :=
    (hgrad_smooth x).mdifferentiableAt (by simp)
  have heq : (fun y : M => g.inner y (gradFun (I := I) g f y) (gradFun (I := I) g f y)) =
      normGradSqFun (I := I) g f := by
    funext y
    rw [normGradSqFun_def]
  rw [← heq]
  have hcompat :=
    (leviCivitaConnection_isMetricCompatible (I := I) g).mvfderiv_inner
      (x := x) (v := v) (Y := fun y : M => gradFun (I := I) g f y)
      (Z := fun y : M => gradFun (I := I) g f y) hgrad_at hgrad_at
  rw [hcompat]
  rw [g.symm x (gradFun (I := I) g f x)
    ((leviCivitaConnection (I := I) g).toFun (fun y : M => gradFun (I := I) g f y) x v)]
  have hhess : g.inner x
      ((leviCivitaConnection (I := I) g).toFun
        (fun y : M => gradFun (I := I) g f y) x v) (gradFun (I := I) g f x) =
      hessFun (I := I) g f x v (gradFun (I := I) g f x) := by
    exact (hessFun_eq_cov_grad (I := I) g hf x v (gradFun (I := I) g f x)).symm
  rw [hhess]
  simp only [gradient_eq_gradFun]
  ring

theorem divergence_comp_normGradSq_smul_gradientFun
    (g : SmoothRiemannianMetric I M) {f : M → Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (phi : Real → Real)
    (hphi_smooth : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => phi (normGradSqFun (I := I) g f y)))
    (x : M)
    (hphi : ContDiffAt Real 1 phi (normGradSqFun (I := I) g f x)) :
    divergenceG (I := I) g
        (Connection.sectionSmul (I := I)
          (fun y : M => phi (normGradSqFun (I := I) g f y))
          hphi_smooth (gradG (I := I) g ⟨f, hf⟩)) x =
      phi (normGradSqFun (I := I) g f x) * ΔG (I := I) g ⟨f, hf⟩ x +
        2 * deriv phi (normGradSqFun (I := I) g f x) *
          hessFun (I := I) g f x
            (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) := by
  have hdiv := Analysis.Integration.DivergenceTheorem.Global.divergence_g_smoothSmul (I := I) g
    (fun y : M => phi (normGradSqFun (I := I) g f y)) hphi_smooth
    (gradG (I := I) g ⟨f, hf⟩) x
  rw [hdiv]
  rw [Analysis.Integration.DivergenceTheorem.Green.tangentSectionAction_grad_g_eq_inner (I := I) g hphi_smooth
    (gradG (I := I) g ⟨f, hf⟩) x]
  rw [grad_g_apply (I := I) g ⟨f, hf⟩ x]
  rw [grad_g_apply (I := I) g ⟨fun y : M => phi (normGradSqFun (I := I) g f y),
    hphi_smooth⟩ x]
  simp only [ContMDiffMap.coeFn_mk]
  rw [← gradient_eq_gradFun (I := I) g f x]
  rw [← gradient_eq_gradFun (I := I) g
    (fun y : M => phi (normGradSqFun (I := I) g f y)) x]
  have hU : MDifferentiableAt I 𝓘(Real, Real) (normGradSqFun (I := I) g f) x :=
    (normGradSqFun_contMDiff (I := I) g hf x).mdifferentiableAt (by simp)
  have hphi' : DifferentiableAt Real phi (normGradSqFun (I := I) g f x) :=
    hphi.differentiableAt (by norm_num)
  rw [gradientFun_comp (I := I) g hphi' hU]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [g.symm x (gradientFun (I := I) g f x)
    (gradientFun (I := I) g (normGradSqFun (I := I) g f) x)]
  rw [inner_gradientFun (I := I) g (normGradSqFun (I := I) g f) x
    (gradientFun (I := I) g f x)]
  rw [mvfderiv_normGradSqFun_eq_two_hess (I := I) g hf x]
  have hDelta : ΔG (I := I) g ⟨f, hf⟩ x =
      divergenceG (I := I) g (gradG (I := I) g ⟨f, hf⟩) x := rfl
  rw [hDelta]
  ring

end DifferentialGeometry.Geometry.Operator
