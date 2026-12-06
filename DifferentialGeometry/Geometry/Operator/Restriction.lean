module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private theorem grad_restrict_identified (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (F : M → ℝ) (x : U)
    (hF : MDifferentiableAt I 𝓘(ℝ) F (x : M)) :
    gradFun (g.restrictOpen U) (fun y : U => F (y : M)) x = gradFun g F (x : M) := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro v
  change (g.restrictOpen U).inner x
    (gradFun (g.restrictOpen U) (fun y : U => F (y : M)) x) v =
      g.inner (x : M) (gradFun g F (x : M)) v
  erw [inner_gradFun, inner_gradFun]
  exact mvfderiv_restrictOpen U F x v hF

theorem gradFun_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (F : M → ℝ) (x : U)
    (hF : MDifferentiableAt I 𝓘(ℝ) F (x : M)) :
    mfderiv I I (Subtype.val : U → M) x
      (gradFun (g.restrictOpen U) (fun y : U => F (y : M)) x) = gradFun g F (x : M) := by
  rw [mfderiv_subtype_val_apply]
  exact grad_restrict_identified g U F x hF

section

variable [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem inner_cov_gradient_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {f : M → ℝ} {x : U} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (x : M))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    (g.restrictOpen U).inner x
      (leviCivitaConnection (g.restrictOpen U) (fun y => gradientFun (g.restrictOpen U)
        (fun z : U => f (z : M)) y) x v) (X (x : M)) =
      g.inner (x : M) (leviCivitaConnection g (fun y => gradientFun g f y) (x : M) v) (X (x : M)) := by
  let h := g.restrictOpen U
  let Y := restrictOpenTangentSection U X
  have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y : U => f (y : M)) x :=
    hf.comp x (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  have hg1 := (gradientFun_contMDiffAt_one h hcomp).mdifferentiableAt (by decide)
  have hg2 := (gradientFun_contMDiffAt_one g hf).mdifferentiableAt (by decide)
  have hc1 := (leviCivitaConnection_isMetricCompatible h).apply hg1 Y.mdifferentiableAt v
  have hc2 := (leviCivitaConnection_isMetricCompatible g).apply hg2 X.mdifferentiableAt v
  have heq : (fun y : U => h.inner y (gradientFun h (fun z : U => f (z : M)) y) (Y y)) =ᶠ[𝓝 x]
      (fun y : U => mfderiv I 𝓘(ℝ, ℝ) f (y : M) (X (y : M))) := by
    have hfe : ∀ᶠ y in 𝓝 (x : M), MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hf).mono
        fun _ hy => hy.mdifferentiableAt (by decide)
    apply (continuous_subtype_val.continuousAt.tendsto.eventually hfe).mono
    intro y hy
    exact (inner_gradientFun h (fun z : U => f (z : M)) y (Y y)).trans
      ((mvfderiv_restrictOpen U f y (Y y) hy).trans
        (congrArg (mfderiv I 𝓘(ℝ, ℝ) f (y : M))
          (restrictOpenTangentSection_apply U X y)))
  have hdir : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => mfderiv I 𝓘(ℝ, ℝ) f y (X y)) (x : M) :=
    (mvfderiv_apply_contMDiffAt_of_section_one hf
      (X.contMDiff.contMDiffAt.of_le (by decide))).mdifferentiableAt (by decide)
  have hd : (mfderiv I 𝓘(ℝ, ℝ) (fun y : U => h.inner y
      (gradientFun h (fun z : U => f (z : M)) y) (Y y)) x : TangentSpace I x →L[ℝ] ℝ) =
      mfderiv I 𝓘(ℝ, ℝ) (fun y : U => mfderiv I 𝓘(ℝ, ℝ) f (y : M) (X (y : M))) x := heq.mfderiv_eq
  have hdv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hd
  have hchain := mvfderiv_restrictOpen U (fun y => mfderiv I 𝓘(ℝ, ℝ) f y (X y)) x v hdir
  have hdv' := hdv.trans hchain
  have hinner : (fun y => g.inner y (gradientFun g f y) (X y)) =
      (fun y => mfderiv I 𝓘(ℝ, ℝ) f y (X y)) := by funext y; exact inner_gradientFun g f y (X y)
  have hd2 := congrArg
    (fun F : M → ℝ => mfderiv I 𝓘(ℝ, ℝ) F (x : M) v) hinner
  have hconn : h.inner x (gradientFun h (fun y : U => f (y : M)) x) (leviCivitaConnection h Y x v) =
      g.inner (x : M) (gradientFun g f (x : M)) (leviCivitaConnection g X (x : M) v) := by
    exact (inner_gradientFun h (fun y : U => f (y : M)) x (leviCivitaConnection h Y x v)).trans
      ((mvfderiv_restrictOpen U f x (leviCivitaConnection h Y x v)
        (hf.mdifferentiableAt (by decide))).trans
        ((congrArg (mfderiv I 𝓘(ℝ, ℝ) f (x : M))
          (metricCov_restrictOpen_globalSection g U X x v)).trans
          (inner_gradientFun g f (x : M) (leviCivitaConnection g X (x : M) v)).symm))
  have hY : Y x = X (x : M) := restrictOpenTangentSection_apply U X x
  have hterm := congrArg
    (h.inner x (leviCivitaConnection h
      (fun y => gradientFun h (fun z : U => f (z : M)) y) x v)) hY
  exact add_right_cancel
    ((congrArg₂ (fun a b : ℝ => a + b) hterm hconn).symm.trans
      (hc1.symm.trans (hdv'.trans (hd2.symm.trans hc2))))

omit [BoundarylessManifold I M] in
theorem laplacian_restrictOpen_of_contMDiffAt
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {f : M → ℝ} {x : U} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (x : M)) :
    laplacian (leviCivitaConnection (g.restrictOpen U)) (g.restrictOpen U)
      (fun y : U => f (y : M)) x = laplacian (leviCivitaConnection g) g f (x : M) := by
  have hcov : (leviCivitaConnection (g.restrictOpen U)
      (fun y => gradientFun (g.restrictOpen U) (fun z : U => f (z : M)) y) x : E →L[ℝ] E) =
      leviCivitaConnection g (fun y => gradientFun g f y) (x : M) := by
    apply ContinuousLinearMap.ext
    intro v
    apply SmoothRiemannianMetric.eq_of_inner_eq (g.restrictOpen U)
    intro w
    obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := TangentSpace I) (n := (⊤ : ℕ∞)) (x : M) w
    have hinner := inner_cov_gradient_restrictOpen g U hf X v
    rw [hX] at hinner
    exact hinner
  exact congrArg (fun L : E →L[ℝ] E => LinearMap.trace ℝ E L.toLinearMap) hcov

end

variable [I.Boundaryless]

theorem hessFun_restrictOpen_of_contMDiff (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (x : U) (v w : TangentSpace I x) :
    hessFun (g.restrictOpen U) (fun y : U => F (y : M)) x v w =
      hessFun g F (x : M) (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) := by
  rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  have hFU : ContMDiff I 𝓘(ℝ) ∞ (fun y : U => F (y : M)) :=
    hF.comp (contMDiff_subtype_val (I := I) (U := U))
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    ⟨fun y => gradFun g F y, gradFun_contMDiff_total g hF⟩
  have hgrad : (fun y : U => gradFun (g.restrictOpen U) (fun z : U => F (z : M)) y) =
      restrictOpenTangentField U (fun y : M => Y y) := by
    funext y
    rw [restrictOpenTangentField_apply]
    exact grad_restrict_identified g U F y (hF.mdifferentiable (by simp) (y : M))
  erw [hessFun_eq_cov_grad _ hFU, hessFun_eq_cov_grad _ hF, hgrad,
    SmoothRiemannianMetric.restrictOpen_inner]
  exact congrArg (fun a : TangentSpace I (x : M) => g.inner (x : M) a w)
    (metricCov_restrictOpen_globalSection g U Y x v)

omit [I.Boundaryless] in
theorem laplacian_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : U) :
    laplacian (leviCivitaConnection (g.restrictOpen U)) (g.restrictOpen U)
      (fun y : U => F (y : M)) x = laplacian (leviCivitaConnection g) g F (x : M) := by
  exact laplacian_restrictOpen_of_contMDiffAt g U (x := x)
    (hF.contMDiffAt.of_le (by decide))

end DifferentialGeometry.Geometry.Operator
