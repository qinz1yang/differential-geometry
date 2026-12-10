module

public import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
public import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.MetricExtension
public import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian


public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Hessian

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Operator

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem extension_inner_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ} (hB : 0 ≤ B)
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (v w : E) : gExt.inner (0 : E) v w = inner ℝ v w := by
  rw [hmetric 0 (by simpa only [norm_zero] using hB)]
  have h0 : normalFrame g p (0 : E) ∈ expDomain g p := by
    simpa only [map_zero] using zero_mem_expDomain g p
  have hF0 : framedExpMap g p (0 : E) = p := by
    rw [framedExpMap_apply, map_zero, expMap_zero]
  have hD0 : mfderiv 𝓘(ℝ, E) I (framedExpMap g p) (0 : E) =
      (normalFrame g p).toContinuousLinearMap := by
    rw [Smoothness.mfderiv_framedExpMap g p h0, map_zero]
    have hraw := Smoothness.AtZero.mfderiv_expMap_at_zero g p
    have hcomp := congrArg
      (fun D : E →L[ℝ] E => D.comp (normalFrame g p).toContinuousLinearMap) hraw
    simpa only [ContinuousLinearMap.id_comp] using! hcomp
  rw [hF0, hD0]
  exact normalFrame_inner g p v w

end Radial

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem hess_half_norm_sq_pos_of_curvature_le
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    {z : E} (hz : ‖z‖ < B) (hsmall : K * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2)
    (v : E) (hv : v ≠ 0) :
    0 < hessFun gExt (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) z v v := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : IsMetricNorm gExt :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let hom : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := PartialEquiv.ofSet (Metric.ball (0 : E) B)
      open_source := Metric.isOpen_ball
      open_target := Metric.isOpen_ball
      contMDiffOn_toFun := contMDiff_id.contMDiffOn
      contMDiffOn_invFun := contMDiff_id.contMDiffOn }
  let β : Inverse.Branch.ExponentialInverseBranch gExt hExt (0 : E) :=
    { hom := hom
      hom_eq := by
        intro y hy
        have hy' : ‖y‖ < B := by
          simpa only [hom, PartialEquiv.ofSet_source, Metric.mem_ball, dist_zero_right] using hy
        change Intrinsic.Geodesic.intrinsicGeodesic gExt hExt (0 : E) y 1 = y
        simpa only [one_smul] using!
          intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric
            (z := y) (t := 1) (by simpa only [one_smul] using hy') }
  have henergy : Inverse.branchEnergy gExt β = fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    funext y
    change (1 / 2 : ℝ) * gExt.inner (0 : E) y y = (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [extension_inner_zero g p gExt ((norm_nonneg z).trans hz.le) hmetric,
      real_inner_self_eq_norm_sq]
  have hlaunch : Intrinsic.Geodesic.expMapIntrinsic gExt hExt (0 : E) z = z := by
    change Intrinsic.Geodesic.intrinsicGeodesic gExt hExt (0 : E) z 1 = z
    simpa only [one_smul] using!
      intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric
        (z := z) (t := 1) (by simpa only [one_smul] using hz)
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (0 : E) z ∈
      β.hom.source := by
    change z ∈ Metric.ball (0 : E) B
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hpos := Variation.branchEnergy_hess_pos β hsrc hsmall (fun t ht w => ?_) v hv
  · rw [henergy, hlaunch] at hpos
    exact hpos
  let γ := Intrinsic.Geodesic.intrinsicGeodesic gExt hExt (0 : E) z
  have hγt : γ t = t • z :=
    intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p gExt hcomplete hdom hmetric
      (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz)
  have hfence : ‖γ t‖ < B := by
    rw [hγt, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz
  have hspeed : gExt.inner (γ t)
      (Connection.ParallelTransport.curveVelocity γ t) (Connection.ParallelTransport.curveVelocity γ t) = ‖z‖ ^ 2 := by
    rw [show gExt.inner (γ t) (Connection.ParallelTransport.curveVelocity γ t)
        (Connection.ParallelTransport.curveVelocity γ t) = gExt.inner (0 : E) z z from by
      simpa only [γ, Connection.ParallelTransport.curveVelocity] using!
        intrinsicGeodesic_speedSq_eq gExt hExt (0 : E) z t]
    rw [extension_inner_zero g p gExt ((norm_nonneg z).trans hz.le) hmetric,
      real_inner_self_eq_norm_sq]
  calc
    _ ≤ K * gExt.inner (γ t) w w *
        gExt.inner (γ t) (Connection.ParallelTransport.curveVelocity γ t) (Connection.ParallelTransport.curveVelocity γ t) :=
      hcurv (γ t) hfence w (Connection.ParallelTransport.curveVelocity γ t)
    _ = (K * ‖z‖ ^ 2) * gExt.inner (γ t) w w := by rw [hspeed]; ring

theorem strictConvexOn_half_norm_sq_of_curvature_le
    (g : SmoothRiemannianMetric I M) (p : M)
    (gExt : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (hcomplete : RiemannianMetricComplete gExt) {B K : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.closedBall (0 : E) B) (expDomain g p))
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      gExt.inner z v w = g.inner (framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w))
    (hcurv : ∀ z : E, ‖z‖ < B → ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      gExt.inner z
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection gExt) z) v w w) v ≤
        K * gExt.inner z v v * gExt.inner z w w)
    {γ : ℝ → E} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) {D : Set ℝ}
    (hgeo : IsGeodesicOn gExt γ (interior D)) (hD : Convex ℝ D)
    (hfence : ∀ t ∈ interior D, ‖γ t‖ < B)
    (hsmall : ∀ t ∈ interior D, K * ‖γ t‖ ^ 2 < (Real.pi / 2) ^ 2)
    (hvel : ∀ t ∈ interior D, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) : E) ≠ 0) :
    StrictConvexOn ℝ D ((fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) ∘ γ) := by
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  exact strictConvex_geo_on gExt isOpen_univ hf.contMDiffOn hγ hgeo hD
    (hf.continuous.comp hγ.continuous).continuousOn (fun _ _ => mem_univ _)
    (fun t ht => hess_half_norm_sq_pos_of_curvature_le
      g p gExt hcomplete hdom hmetric hcurv (hfence t ht) (hsmall t ht) _ (hvel t ht))


end Hessian

end DifferentialGeometry.Geometry.Comparison.Hessian
