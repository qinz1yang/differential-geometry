import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Geometry.Bundle.TangentSpace
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem lVelocity_comp_affine_time
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {gamma : ℝ → N} {q birth t : ℝ} (hq : q ≠ 0)
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) J gamma
      (q * (birth + t / q - birth))) :
    lVelocity (I := J) (fun s => gamma (q * (s - birth))) (birth + t / q) =
      q • lVelocity (I := J) gamma (q * (birth + t / q - birth)) := by
  have hclock : q * (birth + t / q - birth) = t := by field_simp; ring
  let u : ℝ := birth + t / q
  let r : ℝ → ℝ := fun s => q * (s - birth)
  have hr : r u = q * (birth + t / q - birth) := rfl
  have hshift : HasDerivAt r q u := by
    dsimp [r, u]
    simpa using ((hasDerivAt_id (birth + t / q)).sub_const birth).const_mul q
  let A : TangentSpace 𝓘(ℝ, ℝ) u →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (r u) :=
    modelLinearMapToTangent (x := u) (y := r u)
      (A := ContinuousLinearMap.toSpanSingleton ℝ q)
  have hrM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r u A :=
    HasFDerivAt.hasMFDerivAt_model hshift.hasFDerivAt
  have hgamma' : MDifferentiableAt 𝓘(ℝ, ℝ) J gamma (r u) := by
    rw [hr]
    exact hgamma
  have hcomp := hgamma'.hasMFDerivAt.comp u hrM
  have hmodel := congrArg tangentLinearMapToModel hcomp.mfderiv
  rw [tangentLinearMapToModel_comp] at hmodel
  have hA : tangentLinearMapToModel A = ContinuousLinearMap.toSpanSingleton ℝ q :=
    tangentLinearMapToModel_modelLinearMapToTangent
  rw [hA] at hmodel
  have happ := congrArg (fun L : ℝ →L[ℝ] F => L 1) hmodel
  have hscalar : (tangentLinearMapToModel (mfderiv 𝓘(ℝ, ℝ) J gamma (r u))) q =
      q • tangentLinearMapToModel (mfderiv 𝓘(ℝ, ℝ) J gamma (r u)) 1 := by
    let D := tangentLinearMapToModel (mfderiv 𝓘(ℝ, ℝ) J gamma (r u))
    exact (congrArg D (mul_one q).symm).trans (map_smul D q (1 : ℝ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at happ
  have h := happ.trans hscalar
  rw [hr] at h
  change ((mfderiv 𝓘(ℝ, ℝ) J (fun s => gamma (q * (s - birth)))
    (birth + t / q)) 1) =
    q • ((mfderiv 𝓘(ℝ, ℝ) J gamma (q * (birth + t / q - birth))) 1)
  exact h

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem scalar_add_speedSq_eq_of_parabolic_localPullMetric
    {gM : SmoothRiemannianMetric I M} {gN : SmoothRiemannianMetric J N}
    (Phi : M → N) (hPhi : IsLocalDiffeomorph I J ∞ Phi)
    {q birth t : ℝ} (hq : 0 < q)
    (hmetric : gM = localPullMetric (scaleMetric q hq gN) Phi hPhi)
    (beta : ℝ → M) (hbeta : MDifferentiableAt 𝓘(ℝ, ℝ) I beta t) :
    metricScalarAt gN (Phi (beta t)) +
        gN.inner (Phi (beta t))
          (lVelocity (I := J) (fun s => Phi (beta (q * (s - birth))))
            (birth + t / q))
          (lVelocity (I := J) (fun s => Phi (beta (q * (s - birth))))
            (birth + t / q)) =
      q * (metricScalarAt gM (beta t) +
        gM.inner (beta t) (lVelocity (I := I) beta t)
          (lVelocity (I := I) beta t)) := by
  have hclock : q * (birth + t / q - birth) = t := by field_simp; ring
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) J (Phi ∘ beta) t :=
    ((hPhi (beta t)).mdifferentiableAt (by simp)).comp t hbeta
  have hvel : lVelocity (I := J) (fun s => Phi (beta (q * (s - birth))))
        (birth + t / q) = q • lVelocity (I := J) (Phi ∘ beta) t := by
    have hcomp' : MDifferentiableAt 𝓘(ℝ, ℝ) J (Phi ∘ beta)
        (q * (birth + t / q - birth)) := by
      rw [hclock]
      exact hcomp
    have h := lVelocity_comp_affine_time (gamma := Phi ∘ beta) (q := q)
      (birth := birth) (t := t) (ne_of_gt hq) hcomp'
    rw [hclock] at h ⊢
    simpa only [Function.comp_def] using h
  have hpush : lVelocity (I := J) (Phi ∘ beta) t =
      mfderiv I J Phi (beta t) (lVelocity (I := I) beta t) := by
    unfold lVelocity
    rw [mfderiv_comp t ((hPhi (beta t)).mdifferentiableAt (by simp)) hbeta]
    rfl
  have hscalar : metricScalarAt gM (beta t) =
      q⁻¹ * metricScalarAt gN (Phi (beta t)) := by
    rw [hmetric, metricScalarAt_localPull, metricScalarAt_scaleMetric]
  rw [hvel]
  change metricScalarAt gN (Phi (beta t)) +
      gN.inner (Phi (beta t)) (q • lVelocity (I := J) (Phi ∘ beta) t)
        (q • lVelocity (I := J) (Phi ∘ beta) t) =
    q * (metricScalarAt gM (beta t) +
      gM.inner (beta t) (lVelocity (I := I) beta t)
        (lVelocity (I := I) beta t))
  rw [hpush, hscalar, hmetric]
  simp only [localPullMetric_inner, scaleMetric_inner, map_smul, smul_apply, smul_eq_mul]
  field_simp

end DifferentialGeometry.Geometry.Metric
