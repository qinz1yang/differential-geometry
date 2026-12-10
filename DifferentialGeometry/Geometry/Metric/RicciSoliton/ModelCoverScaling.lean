module

public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Geometry.Metric.PullbackScaling
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCover
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open scoped EuclideanSpace
namespace DifferentialGeometry.Geometry

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A]
variable {n : ℕ} [Fact (Module.finrank ℝ A = n + 1)]

omit [FiniteDimensional ℝ A] in
theorem scaleMetric_inv_roundSphereShrinkerMetric
    (hn : 2 ≤ n) {sigma : ℝ} (hsigma : 0 < sigma) :
    scaleMetric sigma⁻¹ (inv_pos.mpr hsigma) (roundSphereShrinkerMetric (A := A) hn) =
      scaleMetric ((roundSphereShrinkerRadius n / Real.sqrt sigma) ^ 2)
        (sq_pos_of_pos (div_pos (roundSphereShrinkerRadius_pos hn) (Real.sqrt_pos.mpr hsigma)))
        (roundMetric (E := A) (n := n)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner, roundSphereShrinkerMetric]
  rw [div_pow, Real.sq_sqrt hsigma.le, div_eq_mul_inv, mul_assoc]
  exact mul_left_comm _ _ _

theorem roundSphereShrinkerRadius_three_div_sqrt {sigma : ℝ} :
    roundSphereShrinkerRadius 3 / Real.sqrt sigma = 2 / Real.sqrt sigma := by
  rw [roundSphereShrinkerRadius_three]

theorem roundThreeCylinderShrinkerPotential_dilation
    {sigma : ℝ} (hsigma : 0 < sigma)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    roundThreeCylinderShrinkerPotential (x.1, Real.sqrt sigma * x.2) =
      1 + sigma * x.2 ^ 2 / 4 := by
  rw [roundThreeCylinderShrinkerPotential_apply, mul_pow, Real.sq_sqrt hsigma.le]

private noncomputable def cylinderDilation {sigma : ℝ} (hsigma : 0 < sigma) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) ≃ₘ⟮
      (𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
  (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt sigma) (Real.sqrt_pos.mpr hsigma).ne').toContinuousLinearEquiv.toDiffeomorph

private theorem cylinderDilation_apply {sigma : ℝ} (hsigma : 0 < sigma)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    cylinderDilation hsigma x = (x.1, Real.sqrt sigma * x.2) := rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
private theorem cylinderDilation_pullbackMetric {sigma : ℝ} (hsigma : 0 < sigma) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (scaleMetric sigma⁻¹ (inv_pos.mpr hsigma) roundThreeCylinderShrinkerMetric)
      (cylinderDilation hsigma) =
    (scaleMetric sigma⁻¹ (inv_pos.mpr hsigma) roundTwoSphereShrinkerMetric).prod
      (euclideanMetric (E := ℝ)) := by
  let T := (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt sigma)
    (Real.sqrt_pos.mpr hsigma).ne').toContinuousLinearEquiv
  have hline : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (euclideanMetric (E := ℝ)) T.toDiffeomorph =
      scaleMetric sigma hsigma (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, ContinuousLinearEquiv.coe_toDiffeomorph,
      T.mfderiv_eq, scaleMetric_inner, euclideanMetric_inner, euclideanMetric_inner]
    change inner ℝ (Real.sqrt sigma • v) (Real.sqrt sigma • w) = sigma * inner ℝ v w
    rw [real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, ← sq, Real.sq_sqrt hsigma.le]
  rw [DifferentialGeometry.Geometry.Metric.Diffeomorph.pullbackMetricCross_scaleMetric,
    roundThreeCylinderShrinkerMetric, cylinderDilation,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl, hline]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner, SmoothRiemannianMetric.prod_inner]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hsigma.ne', one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

theorem solitonModelCovering_roundThreeSphere_unscaled_metric
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {sigma C : ℝ} (hsigma : 0 < sigma)
    {cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hcover : solitonModelCovering roundThreeSphereShrinkerMetric roundThreeSphereShrinkerPotential
      (scaleMetric sigma hsigma g) (f + ContMDiffMap.const (C / sigma)) cover) :
    localPullMetric g cover (solitonModelCovering_isLocalDiffeomorph hcover) =
      scaleMetric ((2 / Real.sqrt sigma) ^ 2)
        (sq_pos_of_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr hsigma)))
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hm := solitonModelCovering_metric hcover x v w
  simp only [roundThreeSphereShrinkerMetric, roundSphereShrinkerMetric,
    scaleMetric_inner, roundSphereShrinkerRadius_three] at hm
  rw [localPullMetric_inner, scaleMetric_inner, div_pow, Real.sq_sqrt hsigma.le,
    div_eq_mul_inv, mul_comm ((2 : ℝ) ^ 2) sigma⁻¹, mul_assoc, hm,
    ← mul_assoc, inv_mul_cancel₀ hsigma.ne', one_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private theorem scaleMetric_inv_scaleMetric (sigma : ℝ) (hsigma : 0 < sigma)
    (g : SmoothRiemannianMetric I M) :
    scaleMetric sigma⁻¹ (inv_pos.mpr hsigma) (scaleMetric sigma hsigma g) = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inv_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private theorem localPullMetric_comp_diffeomorph
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric I M) (cover : N → M)
    (hc : IsLocalDiffeomorph J I ∞ cover) (d : N ≃ₘ⟮J, J⟯ N) :
    localPullMetric g (cover ∘ d) (isLocalDiffeomorph_comp hc d.isLocalDiffeomorph) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (localPullMetric g cover hc) d := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hchain : mfderiv J I (cover ∘ d) x =
      (mfderiv J I cover (d x)).comp (mfderiv J J d x) :=
    mfderiv_comp x (hc.contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))
  rw [localPullMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    localPullMetric_inner, hchain]
  rfl

theorem solitonModelCovering_roundThreeCylinder_unscaled_metric
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {sigma C : ℝ} (hsigma : 0 < sigma)
    {cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
      (scaleMetric sigma hsigma g) (f + ContMDiffMap.const (C / sigma)) cover) :
    localPullMetric g (cover ∘ ((Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
        (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt sigma)
          (Real.sqrt_pos.mpr hsigma).ne').toContinuousLinearEquiv.toDiffeomorph))
      (isLocalDiffeomorph_comp (solitonModelCovering_isLocalDiffeomorph hcover)
        ((Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
        (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt sigma)
          (Real.sqrt_pos.mpr hsigma).ne').toContinuousLinearEquiv.toDiffeomorph).isLocalDiffeomorph) =
      (scaleMetric ((Real.sqrt (2 / sigma)) ^ 2)
        (sq_pos_of_pos (by positivity))
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
        (euclideanMetric (E := ℝ)) := by
  have hm := solitonModelCovering_metric_eq_localPull hcover
  rw [localPullMetric_scaleMetric] at hm
  have hscale := (scaleMetric_inv_scaleMetric sigma hsigma
    (localPullMetric g cover (solitonModelCovering_isLocalDiffeomorph hcover))).symm.trans
      (congrArg (scaleMetric sigma⁻¹ (inv_pos.mpr hsigma)) hm).symm
  have hcomp := localPullMetric_comp_diffeomorph g cover
    (solitonModelCovering_isLocalDiffeomorph hcover) (cylinderDilation hsigma)
  exact hcomp.trans ((congrArg
    (fun gCylinder : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) =>
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gCylinder (cylinderDilation hsigma)) hscale).trans
    ((cylinderDilation_pullbackMetric hsigma).trans (congrArg
      (fun gSphere : SmoothRiemannianMetric (𝓡 2)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
        gSphere.prod (euclideanMetric (E := ℝ))) (by
        have hrad : roundSphereShrinkerRadius 2 / Real.sqrt sigma = Real.sqrt (2 / sigma) := by
          rw [roundSphereShrinkerRadius_two, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        simpa only [roundTwoSphereShrinkerMetric, hrad] using
          (scaleMetric_inv_roundSphereShrinkerMetric
            (A := EuclideanSpace ℝ (Fin 3)) (n := 2) (by decide) hsigma)))))

theorem solitonModelCovering_roundThreeCylinder_unscaled_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {sigma C : ℝ} (hsigma : 0 < sigma)
    {cover : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}
    (hcover : solitonModelCovering roundThreeCylinderShrinkerMetric roundThreeCylinderShrinkerPotential
      (scaleMetric sigma hsigma g) (f + ContMDiffMap.const (C / sigma)) cover)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    f (cover (((Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
        (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt sigma)
          (Real.sqrt_pos.mpr hsigma).ne').toContinuousLinearEquiv.toDiffeomorph) x)) + C / sigma =
      1 + sigma * x.2 ^ 2 / 4 := by
  have hp := solitonModelCovering_potential hcover (cylinderDilation hsigma x)
  change roundThreeCylinderShrinkerPotential (cylinderDilation hsigma x) =
    f (cover (cylinderDilation hsigma x)) + C / sigma at hp
  rw [cylinderDilation_apply, roundThreeCylinderShrinkerPotential_dilation hsigma] at hp
  exact hp.symm

end DifferentialGeometry.Geometry
