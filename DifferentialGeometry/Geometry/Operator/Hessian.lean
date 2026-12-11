module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Bochner.Surface
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

def smulGradSection [I.Boundaryless]
    (G : SmoothRiemannianMetric I N) (ρ φ : N → ℝ)
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiffSection I E ∞ (TangentSpace I : N → Type _) :=
  ⟨fun y => φ y • gradFun (I := I) G ρ y,
    hφ.smul_section (Operator.gradFun_contMDiff_total G hρ)⟩

@[simp] theorem smulGradSection_apply [I.Boundaryless]
    (G : SmoothRiemannianMetric I N) (ρ φ : N → ℝ)
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : N) :
    smulGradSection G ρ φ hρ hφ x = φ x • gradFun (I := I) G ρ x := rfl

theorem lieDerivMetric_gradField_eq_two_hess
    [T2Space N] [I.Boundaryless]
    (G : SmoothRiemannianMetric I N)
    {ρ : N → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (φ : N → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (x : N) (w : TangentSpace I x)
    (hw : mfderiv I 𝓘(ℝ, ℝ) ρ x w = 0) :
    DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric G
      (smulGradSection G ρ φ hρ hφ) x w w =
      2 * (φ x * hessFun (I := I) G ρ x w w) := by
  rw [DifferentialGeometry.Geometry.Metric.LieDerivative.cartan_formula_for_lie_deriv_metric]
  have hgrad :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y : N => TotalSpace.mk' E y (gradFun G ρ y)) x :=
    ((Operator.gradFun_contMDiff_total G hρ) x).mdifferentiableAt
      (by simp)
  have hφd : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x :=
    (hφ x).mdifferentiableAt (by simp)
  have hleib := (Connection.leviCivitaConnection G).isCovariantDerivativeOnUniv.leibniz
    (σ := fun y : N => gradFun G ρ y) (g := φ) (x := x) hgrad hφd
  have hcov : (Connection.leviCivitaConnection G)
      (smulGradSection G ρ φ hρ hφ : (y : N) → TangentSpace I y) x w =
      φ x • (Connection.leviCivitaConnection G) (fun y : N => gradFun G ρ y) x w +
        mvfderiv I φ x w • gradFun G ρ x := by
    have h := congrArg (fun D => D w) hleib
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h
    exact h
  rw [hcov, G.symm x w, map_add, map_smul, map_smul]
  change φ x * G.inner x
      ((Connection.leviCivitaConnection G) (fun y : N => gradFun G ρ y) x w) w +
    mvfderiv I φ x w * G.inner x (gradFun G ρ x) w +
    (φ x * G.inner x
        ((Connection.leviCivitaConnection G) (fun y : N => gradFun G ρ y) x w) w +
      mvfderiv I φ x w * G.inner x (gradFun G ρ x) w) = _
  have hhess := Connection.hessFun_eq_cov_grad G hρ x w w
  rw [← hhess, inner_gradFun, hw]
  change φ x * hessFun G ρ x w w + mvfderiv I φ x w * 0 +
    (φ x * hessFun G ρ x w w + mvfderiv I φ x w * 0) = _
  ring

section HessianNormSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

private theorem hessian_normSq_pointwise (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I N) (f : C^∞⟮I, N; ℝ⟯) (x : N) :
    normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) =
      (1 / 2 : ℝ) * ΔG (I := I) g
        ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g f.contMDiff⟩ x -
      (1 / 2 : ℝ) * (metricScalarAt (I := I) g x * normGradSqFun (I := I) g f x) -
      g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g (ΔG (I := I) g f) x) := by
  have hb := bochner_pointwise_half_grad_normSq_of_boundaryless (I := I) g f.contMDiff x
  rw [← surfaceEntropy_hessian_norm_eq_chart g f x,
    ricciTensor_apply_of_finrank_two g hdim] at hb
  change (1 / 2 : ℝ) * ΔG (I := I) g
      ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g f.contMDiff⟩ x =
    normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) +
      (metricScalarAt (I := I) g x / 2) * normGradSqFun (I := I) g f x +
      g.inner x (gradFun (I := I) g f x)
        (gradFun (I := I) g (ΔG (I := I) g f) x) at hb
  linarith only [hb]


theorem continuous_normSq_hessTensor (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I N) (f : C^∞⟮I, N; ℝ⟯) :
    Continuous (fun x : N => normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x)) := by
  let n : C^∞⟮I, N; ℝ⟯ :=
    ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g f.contMDiff⟩
  let d : C^∞⟮I, N; ℝ⟯ := ⟨ΔG (I := I) g f, Δ_g_contMDiff g f⟩
  have hgp : Continuous (fun x : N => g.inner x (gradFun (I := I) g f x)
      (gradFun (I := I) g d x)) :=
    (contMDiff_g_inner_of_smooth_sections (I := I) g
      (gradG (I := I) g f) (gradG (I := I) g d)).continuous
  have hc := (((Δ_g_contMDiff g n).continuous.const_mul (1 / 2 : ℝ)).sub
    (((metricScalar_smooth g).continuous.mul
      (normGradSqFun_continuous g f.contMDiff)).const_mul (1 / 2 : ℝ))).sub hgp
  exact hc.congr (fun x => (hessian_normSq_pointwise hdim g f x).symm)


end HessianNormSq

end DifferentialGeometry.Geometry
