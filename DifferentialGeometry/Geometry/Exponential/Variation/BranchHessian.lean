module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.PairPositivity
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Exponential.Inverse.Radius
public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointShape

@[expose] public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Exponential.Variation




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem curveVelocity_comp_mul
    (γ : Real → M) (c t : Real)
    (hγ : MDifferentiableAt 𝓘(Real, Real) I γ (c * t)) :
    curveVelocity (I := I) (fun s => γ (c * s)) t =
      c • curveVelocity (I := I) γ (c * t) := by
  let a : Real → Real := fun s => c * s
  have ha : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, Real) a t := by
    have haInf : ContMDiff 𝓘(Real, Real) 𝓘(Real, Real) ∞ a :=
      contMDiff_const.mul contMDiff_id
    exact haInf.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (f := a) (g := γ) (x := t)
    hγ ha (1 : Real)
  have ha_one :
      mfderiv 𝓘(Real, Real) 𝓘(Real, Real) a t (1 : Real) = c := by
    rw [mfderiv_eq_fderiv]
    have hfd : HasDerivAt a c t := by
      simpa only [a] using hasDerivAt_const_mul (x := t) c
    rw [hfd.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one Real c
  change mfderiv 𝓘(Real, Real) I (γ ∘ a) t (1 : Real) =
    c • mfderiv 𝓘(Real, Real) I γ (a t) (1 : Real)
  rw [hcomp, ha_one]
  apply eq_of_heq
  have h := map_smul (mfderiv 𝓘(Real, Real) I γ (a t)) c (1 : Real)
  have hc : c • (1 : Real) = c := by
    rw [smul_eq_mul, mul_one]
  rw [hc] at h
  exact heq_of_eq h

variable [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable [I.Boundaryless]
variable [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

noncomputable def intrinsicJacobi
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (s : Real) :
    TangentSpace I
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u s) :=
  mfderiv 𝓘(Real, Real) I
    (fun r : Real =>
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + r • w) s)
    0 1

theorem intrinsicJacobi_smul
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (c t : Real) :
    (intrinsicJacobi (I := I) g hEnorm p (c • u) (c • w) t : E) =
      intrinsicJacobi (I := I) g hEnorm p u w (c * t) := by
  have hfun :
      (fun r : Real =>
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          ((c • u) + r • (c • w)) t) =
        fun r : Real =>
          Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
            (u + r • w) (c * t) := by
    funext r
    have hvec : (c • u) + r • (c • w) = c • (u + r • w) := by
      module
    rw [hvec]
    rw [← Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (c • (u + r • w)) t]
    rw [← Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (u + r • w) (c * t)]
    apply congrArg (fun v : TangentSpace I p =>
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v 1)
    module
  unfold intrinsicJacobi
  rw [hfun]
  rfl

@[simp] theorem intrinsicJacobi_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) :
    intrinsicJacobi (I := I) g hEnorm p u w 0 = 0 := by
  have hconst :
      (fun r : Real =>
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + r • w) 0) =
        fun _ : Real => p := by
    funext r
    exact Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p _
  unfold intrinsicJacobi
  rw [hconst, mfderiv_const]
  rfl

theorem intrinsicJacobi_eq_radialJacobiField
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) :
    (fun t => (⟨Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t,
      intrinsicJacobi (I := I) g hEnorm p u w t⟩ : TangentBundle I M)) =
    (fun t => (⟨radialCurve (I := I) g p u t,
      radialJacobiField (I := I) g p u w t⟩ : TangentBundle I M)) := by
  funext t
  apply TotalSpace.ext (congrFun
    (Intrinsic.radialCurve_eq_intrinsicGeodesic (I := I) g hEnorm p u) t).symm
  apply heq_of_eq
  have hvar :
      (fun s : ℝ => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w) t) =
      (fun s : ℝ => expMap (I := I) g p
        (show TangentSpace I p from t • ((u : E) + s • (w : E)))) := by
    funext s
    exact (congrFun (Intrinsic.radialCurve_eq_intrinsicGeodesic (I := I) g hEnorm p
      (u + s • w)) t).symm
  change (intrinsicJacobi (I := I) g hEnorm p u w t : E) =
    (radialJacobiField (I := I) g p u w t : E)
  exact (congrArg (fun f : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I f 0 1 : E)) hvar).trans
    (radialJacobiField_eq (I := I) g p (u : E) (w : E) t).symm

open DifferentialGeometry.Geometry.Exponential.Variation (linearIndependent_radialJacobiField radialJacobiField) in
theorem linearIndependent_intrinsicJacobi_of_not_isConjVec
    {ι : Type*}
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (v : ι → TangentSpace I p)
    (hv : LinearIndependent Real v) {t : Real} (ht : t ≠ 0)
    (hno : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p (t • (u : E))) :
    LinearIndependent Real fun i ↦
      intrinsicJacobi (I := I) g hEnorm p u (v i) t := by
  have hdom : (show TangentSpace I p from t • (u : E)) ∈ expDomain (I := I) g p := by
    rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact Set.mem_univ _
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun x : E => expMap (I := I) g p x) (t • (u : E))) := by
    rw [Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
    exact Classical.not_not.mp hno
  have hLI := linearIndependent_radialJacobiField (I := I) g p (u : E) hv ht hdom hinj
  have heq : (fun i => (intrinsicJacobi (I := I) g hEnorm p u (v i) t : E)) =
      fun i => (radialJacobiField (I := I) g p u (v i) t : E) := by
    funext i
    exact congrArg (fun z : TangentBundle I M => (z.snd : E))
      (congrFun (intrinsicJacobi_eq_radialJacobiField g hEnorm p u (v i)) t)
  rw [heq]
  exact hLI

theorem intrinsicJacobi_diff
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (t : Real) :
    DifferentiableAt Real
        (chartRepAt (I := I)
          (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (intrinsicJacobi (I := I) g hEnorm p u w) t) t ∧
      DifferentiableAt Real
        (chartRepAt (I := I)
          (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
          (fun s => covDerivAlong (I := I) g
            (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
            (intrinsicJacobi (I := I) g hEnorm p u w) s) t) t := by
  let F : Real → Real → M := fun s r =>
    Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w) r
  have hF : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) F := by
    change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
      (fun q : Real × Real =>
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + q.1 • w) q.2)
    exact (Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w : E)).of_le
      ENat.LEInfty.out
  have hbase :
      (fun r : Real => F 0 r) =
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u := by
    funext r
    simp only [F, zero_smul, add_zero]
  have hfield :
      (fun r : Real =>
        mfderiv 𝓘(Real, Real) I (fun s : Real => F s r) 0 (1 : Real)) =
        intrinsicJacobi (I := I) g hEnorm p u w := by
    funext r
    rfl
  have h :=
    DifferentialGeometry.Geometry.Comparison.variationField_and_covDeriv_chartRep_differentiableAt
      (I := I) g F hF t
  rw [hbase, hfield] at h
  exact h

theorem intrinsicJacobi_perp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) :
    g.inner
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u 1)
        (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p u 1).snd
        (intrinsicJacobi (I := I) g hEnorm p u w 1)
      = g.inner p u w := by
  have hgauss :=
    Intrinsic.intrinsic_gauss (I := I) g hEnorm p (u : E) (w : E)
  have hjac :=
    intrinsic_jacobi_one (I := I) g hEnorm p (u : E) (w : E)
  rw [← hjac] at hgauss
  unfold intrinsicJacobi
  rw [← Intrinsic.Geodesic.expMapIntrinsic_def]
  exact hgauss

private theorem intrinsicVelocity_smul
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (c : Real) :
    ((Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (c • u) 1).snd : E) =
      c • ((Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p u c).snd : E) := by
  let γ : Real → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  have hfun :
      (fun s : Real =>
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (c • u) s) =
        fun s => γ (c * s) := by
    funext s
    calc
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (c • u) s =
          Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (s • (c • u)) 1 :=
        (Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p (c • u) s).symm
      _ = Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p ((c * s) • u) 1 := by
        rw [smul_smul, mul_comm]
      _ = γ (c * s) := by
        simpa only [γ] using
          Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u (c * s)
  have hγ :
      MDifferentiableAt 𝓘(Real, Real) I γ (c * 1) :=
    ((Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
      Filter.univ_mem).mdifferentiableAt (by norm_num)
  have hvel := curveVelocity_comp_mul (I := I) γ c 1 hγ
  change
    (curveVelocity (I := I)
      (fun s => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (c • u) s) 1 : E) =
      c • (curveVelocity (I := I) γ c : E)
  rw [hfun]
  have hct : c * 1 = c := mul_one c
  rw [hct] at hvel
  exact hvel

theorem intrinsicJacobi_perp_ne
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) {t : Real}
    (ht : t ≠ 0) (hperp : g.inner p u w = 0) :
    g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
        (curveVelocity (I := I)
          (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t)
        (intrinsicJacobi (I := I) g hEnorm p u w t) = 0 := by
  have hfield :
      (intrinsicJacobi (I := I) g hEnorm p u w t : E) =
        (intrinsicJacobi (I := I) g hEnorm p (t • u) (t • w) 1 : E) := by
    have hleft :
        (intrinsicJacobi (I := I) g hEnorm p u w t : E) =
          mfderiv 𝓘(Real, E) I
            (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from z))
            (t • (u : E)) (t • (w : E)) :=
      intrinsic_jacobi_at (I := I) g hEnorm p (u : E) (w : E) t
    have hright :
        (intrinsicJacobi (I := I) g hEnorm p (t • u) (t • w) 1 : E) =
          mfderiv 𝓘(Real, E) I
            (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from z))
            (t • (u : E)) (t • (w : E)) := by
      change
        mfderiv 𝓘(Real, Real) I
            (fun s : Real =>
              Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
                (show TangentSpace I p from
                  t • (u : E) + s • (t • (w : E))) 1)
            0 (1 : Real) =
          mfderiv 𝓘(Real, E) I
            (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from z))
            (t • (u : E)) (t • (w : E))
      exact intrinsic_jacobi_one (I := I) g hEnorm p
        (t • (u : E)) (t • (w : E))
    exact hleft.trans hright.symm
  have hscaled :=
    intrinsicJacobi_perp (I := I) g hEnorm p (t • u) (t • w)
  rw [Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p u t,
    intrinsicVelocity_smul (I := I) g hEnorm p u t, ← hfield] at hscaled
  have hright : g.inner p (t • u) (t • w) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul,
      hperp, mul_zero]
  rw [hright] at hscaled
  change
    g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
        (t • curveVelocity (I := I)
          (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t)
        (intrinsicJacobi (I := I) g hEnorm p u w t) = 0 at hscaled
  have hmul :
      t * g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
          (curveVelocity (I := I)
            (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t)
          (intrinsicJacobi (I := I) g hEnorm p u w t) = 0 := by
    simpa only [map_smul, smul_apply, smul_eq_mul] using
      hscaled
  exact (mul_eq_zero.mp hmul).resolve_left ht

theorem intrinsicJacobi_self
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) :
    intrinsicJacobi (I := I) g hEnorm p u u 1 =
      curveVelocity (I := I)
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) 1 := by
  let γ : Real → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  have hrepar :
      (fun r : Real =>
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + r • u) 1) =
        fun r : Real => γ (1 + r) := by
    funext r
    have hsmul : u + r • u = (1 + r) • u := by
      rw [add_smul, one_smul]
    rw [hsmul, Intrinsic.Geodesic.intrinsicGeodesic_smul
      (I := I) g hEnorm p u (1 + r)]
  have hγdiff : MDifferentiableAt 𝓘(Real, Real) I γ 1 :=
    ((Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
      Filter.univ_mem).mdifferentiableAt (by norm_num)
  have hshift :
      HasMFDerivAt 𝓘(Real, Real) 𝓘(Real, Real)
        (fun r : Real => 1 + r) 0 (ContinuousLinearMap.id Real Real) := by
    exact (((hasFDerivAt_id (0 : Real)).const_add (1 : Real))).hasMFDerivAt
  have hγat :
      HasMFDerivAt 𝓘(Real, Real) I γ (1 + (0 : Real))
        (mfderiv 𝓘(Real, Real) I γ 1) := by
    rw [add_zero]
    exact hγdiff.hasMFDerivAt
  have hcomp :
      HasMFDerivAt 𝓘(Real, Real) I
        (fun r : Real => γ (1 + r)) 0
        ((mfderiv 𝓘(Real, Real) I γ 1).comp
          (ContinuousLinearMap.id Real Real)) :=
    hγat.comp 0 hshift
  have hJ :
      HasMFDerivAt 𝓘(Real, Real) I
        (fun r : Real =>
          Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + r • u) 1) 0
        ((mfderiv 𝓘(Real, Real) I γ 1).comp
          (ContinuousLinearMap.id Real Real)) := by
    rw [hrepar]
    exact hcomp
  change
    mfderiv 𝓘(Real, Real) I
        (fun r : Real =>
          Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + r • u) 1)
        0 1 = mfderiv 𝓘(Real, Real) I γ 1 1
  rw [hJ.mfderiv]
  rfl

private theorem intrinsicGeodesic_smooth
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) :
    ContMDiff 𝓘(Real, Real) I (8 : Nat)
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) := by
  let F : Real → Real → M := fun s t =>
    Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • (0 : TangentSpace I p)) t
  have hF : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) F := by
    change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
      (fun q : Real × Real =>
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (u + q.1 • (0 : TangentSpace I p)) q.2)
    exact (Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (0 : E)).of_le
      ENat.LEInfty.out
  have hincl : ContMDiff 𝓘(Real, Real)
      (𝓘(Real, Real).prod 𝓘(Real, Real)) (8 : Nat)
      (fun t : Real => ((0 : Real), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := (hF : ContMDiff _ _ _ _).comp hincl
  have heq :
      ((fun q : Real × Real => F q.1 q.2) ∘
          fun t : Real => ((0 : Real), t)) =
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u := by
    funext t
    simp only [F, Function.comp_apply, zero_smul, add_zero]
  rw [heq] at hcomp
  exact hcomp

theorem intrinsicJacobi_dperp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) {t : Real}
    (ht : t ≠ 0) (hperp : g.inner p u w = 0) :
    g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
      (curveVelocity (I := I)
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u) t)
      (covDerivAlong (I := I) g
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u)
        (intrinsicJacobi (I := I) g hEnorm p u w) t) = 0 := by
  let γ := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  let J := intrinsicJacobi (I := I) g hEnorm p u w
  have hγInf : ContMDiff 𝓘(Real, Real) I (8 : Nat) γ :=
    intrinsicGeodesic_smooth (I := I) g hEnorm p u
  have hγ : ContMDiffAt 𝓘(Real, Real) I 2 γ t :=
    hγInf.contMDiffAt.of_le (by norm_num)
  have hgeo : HasGeodesicEquationAt (I := I) g γ t := by
    simpa only [γ] using
      Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u t
  have hvelDiff : DifferentiableAt Real
      (chartRepAt (I := I) γ (curveVelocity (I := I) γ) t) t := by
    have hcoord : chartRepAt (I := I) γ (curveVelocity (I := I) γ) t =
        fun u => (trivializationAt E (TangentSpace I) (γ t)).continuousLinearMapAt ℝ (γ u)
          (mfderiv 𝓘(Real, Real) I γ u (1 : Real)) := by
      funext u
      rfl
    rw [hcoord]
    exact Derivative.velocity_coord_diff (I := I) γ t hγ
  have hJdiff : DifferentiableAt Real
      (chartRepAt (I := I) γ J t) t := by
    simpa only [γ, J] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w t).1
  have hinner := Comparison.Variation.FirstVariation.inner_deriv_at (I := I) (n := (2 : WithTop ℕ∞))
    (by norm_num) g γ (curveVelocity (I := I) γ) J t hγ hvelDiff hJdiff
  have hne : ∀ᶠ s in 𝓝 t, s ≠ 0 := eventually_ne_nhds ht
  have hzeroEv :
      (fun s : Real =>
        g.inner (γ s) (curveVelocity (I := I) γ s) (J s)) =ᶠ[𝓝 t]
        (fun _ : Real => 0) := by
    filter_upwards [hne] with s hs
    simpa only [γ, J] using
      intrinsicJacobi_perp_ne (I := I) g hEnorm p u w hs hperp
  have hzero : HasDerivAt
      (fun s : Real =>
        g.inner (γ s) (curveVelocity (I := I) γ s) (J s)) 0 t :=
    (hasDerivAt_const (x := t) (c := (0 : Real))).congr_of_eventuallyEq hzeroEv
  have hvelZero :
      covDerivAlong (I := I) g γ (curveVelocity (I := I) γ) t = 0 := by
    have hvel : curveVelocity (I := I) γ =
        fun s => mfderiv 𝓘(Real, Real) I γ s (1 : Real) := by
      funext s
      rfl
    rw [hvel]
    exact Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
      (I := I) g γ t hγ hgeo
  have huniq := hinner.unique hzero
  simp only [hvelZero, map_zero, zero_apply, zero_add] at huniq
  simpa only [γ, J] using huniq

theorem endpointJacobi_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {u w : TangentSpace I p}
    (hu_pos : 0 < g.inner p u u) :
    let F : Real → Real → M := fun s t =>
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w) t
    let γ : Real → M := fun t => F 0 t
    let η : Real → M := fun s => F s 1
    let V : ∀ s, TangentSpace I (η s) := fun s =>
      (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w) 1).snd
    let a : Real → Real := fun s =>
      Real.sqrt (g.inner p (u + s • w) (u + s • w))
    covDerivAlong (I := I) g η (fun s => (a s)⁻¹ • V s) 0 =
      (Real.sqrt (g.inner p u u))⁻¹ •
          covDerivAlong (I := I) g γ
            (intrinsicJacobi (I := I) g hEnorm p u w) 1
        - (g.inner p u w / (Real.sqrt (g.inner p u u)) ^ 3) • V 0 := by
  dsimp only
  let F : Real → Real → M := fun s t =>
    Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w) t
  let γ : Real → M := fun t => F 0 t
  let η : Real → M := fun s => F s 1
  let V : ∀ s, TangentSpace I (η s) := fun s =>
    (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w) 1).snd
  let a : Real → Real := fun s =>
    Real.sqrt (g.inner p (u + s • w) (u + s • w))
  have hF : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) F := by
    change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
      (fun q : Real × Real => F q.1 q.2)
    exact
      (Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w : E)).of_le
        ENat.LEInfty.out
  have hF0 : ∀ s : ℝ, F s 0 = p := by
    intro s
    exact Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p (u + s • w)
  have hV0 : ∀ s : ℝ,
      mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 0 (1 : ℝ) = u + s • w := by
    intro s
    exact Intrinsic.Geodesic.intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p (u + s • w)
  have hgeo : ∀ s : ℝ, IsGeodesic (I := I) g (fun t : ℝ => F s t) := by
    intro s
    exact Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p (u + s • w)
  have hnorm : ∀ s : ℝ,
      Real.sqrt (g.inner (F s 1) (V s) (V s)) = a s := by
    intro s
    have hslice : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => F s t) Set.univ := by
      have hincl : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 8
          (fun t : ℝ => (s, t)) :=
        contMDiff_const.prodMk contMDiff_id
      exact ((hF : ContMDiff _ _ _ _).comp hincl).contMDiffOn.of_le (by norm_num)
    have hconst := DifferentialGeometry.Geometry.Comparison.HopfRinow.isGeodesicOn_speedSq_const (I := I) g
      (γ := fun t : ℝ => F s t) (s := Set.univ) (t₀ := 1) (t₁ := 0)
      isOpen_univ (fun t _ => hgeo s t) hslice (by simp)
    have hval : g.inner (F s 1) (V s) (V s) =
        g.inner p (u + s • w) (u + s • w) := by
      change g.inner (F s 1)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ)) =
        g.inner p (u + s • w) (u + s • w)
      calc
        _ = g.inner (F s 0)
            (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 0 (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 0 (1 : ℝ)) := hconst
        _ = g.inner p (u + s • w) (u + s • w) := by
          rw [hF0 s]
          exact congrArg₂ (fun x y => g.inner p x y) (hV0 s) (hV0 s)
    simp only [a, hval]
  have hgen :=
    DifferentialGeometry.Geometry.Comparison.covDerivAlong_normalized_longitudinal_eq
      (I := I) (g := g) (F := F) (p := p) (u := u) (w := w)
      hF hF0 hV0 hgeo hu_pos
  rw [show (fun s : ℝ => (a s)⁻¹ • V s) =
      fun s => (Real.sqrt (g.inner (F s 1) (V s) (V s)))⁻¹ • V s by
    funext s
    rw [hnorm]]
  have hVeq : ∀ s : ℝ, V s =
      mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ) := fun s => rfl
  have hJeq : (fun t : ℝ => intrinsicJacobi (I := I) g hEnorm p u w t) =
      fun t => mfderiv (𝓘(ℝ, ℝ)) I (fun s : ℝ => F s t) 0 (1 : ℝ) := by
    funext t
    rfl
  have hvel : ∀ s : ℝ,
      (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w) 1).snd =
        mfderiv (𝓘(ℝ, ℝ)) I (fun t : ℝ => F s t) 1 (1 : ℝ) := fun s => rfl
  simp only [F, hVeq, hJeq, hvel] at hgen ⊢
  simpa only [zero_smul, add_zero] using hgen

theorem branchEnergy_hess
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u w₁ w₂ : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source) :
    let γ : Real → M := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let J := fun w => intrinsicJacobi (I := I) g hEnorm p u w
    hessFun (I := I) g
        (Inverse.branchEnergy (I := I) g B)
        (γ 1) (J w₁ 1) (J w₂ 1) =
      g.inner (γ 1)
        (covDerivAlong (I := I) g γ (J w₁) 1)
        (J w₂ 1) := by
  dsimp only
  let F : Real → Real → M := fun s t =>
    Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w₁) t
  let γ : Real → M := fun t => F 0 t
  let η : Real → M := fun s => F s 1
  let J : TangentSpace I p → ∀ t, TangentSpace I (γ t) := fun w t =>
    intrinsicJacobi (I := I) g hEnorm p u w t
  let V : ∀ s, TangentSpace I (η s) := fun s =>
    (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w₁) 1).snd
  let q : M := Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u
  have hF : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) F := by
    change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
      (fun z : Real × Real => F z.1 z.2)
    exact
      (Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w₁ : E)).of_le
        ENat.LEInfty.out
  have hη : ContMDiff 𝓘(Real, Real) I ∞ η := by
    have hincl : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) ∞
        (fun s : Real => (s, (1 : Real))) :=
      contMDiff_id.prodMk contMDiff_const
    exact (Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w₁ : E)).comp
      hincl
  let U : Set M := B.dom
  have hUopen : IsOpen U := B.hom.open_target
  have hqU : q ∈ U := by
    rw [show q = B.hom (u : E) from B.hom_eq hu]
    exact B.hom.map_source hu
  have hinv : ContMDiffOn I 𝓘(Real, E) ∞ B.inv U := by
    simpa only [U] using B.inv_contMDiffOn
  let gp : E →L[Real] E →L[Real] Real := g.inner p
  have hinner : ContMDiffOn I 𝓘(Real, Real) ∞
      (fun z : M => g.inner p (B.inv z) (B.inv z)) U := by
    have hgp : ContMDiffOn I
        𝓘(Real, E →L[Real] E →L[Real] Real) ∞
        (fun _ : M => gp) U :=
      contMDiffOn_const
    refine ((hgp.clm_apply hinv).clm_apply hinv).congr ?_
    intro z hz
    rfl
  have heU : ContMDiffOn I 𝓘(Real, Real) ∞
      (Inverse.branchEnergy (I := I) g B) U := by
    have hhalf : ContMDiffOn I 𝓘(Real, Real) ∞ (fun _ : M => (1 / 2 : Real)) U :=
      contMDiffOn_const
    refine (hhalf.mul hinner).congr ?_
    intro z hz
    rfl
  obtain ⟨eSmooth, heSmooth, he_eq⟩ :=
    DifferentialGeometry.exists_smooth_germ (I := I) hUopen hqU heU
  have hgrad_eq :
      (fun z => gradientFun (I := I) g eSmooth z) =ᶠ[𝓝 q]
        fun z => gradientFun (I := I) g
          (Inverse.branchEnergy (I := I) g B) z := by
    filter_upwards [he_eq.eventuallyEq_nhds] with z hz
    unfold gradientFun mvfderiv
    rw [hz.eq_of_nhds]
    rw [hz.mfderiv_eq]
    have hcast :
        (tangentSpaceCast 𝓘(ℝ, ℝ) (Inverse.branchEnergy (I := I) g B z) (eSmooth z) :
          TangentSpace 𝓘(ℝ, ℝ) (Inverse.branchEnergy (I := I) g B z) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ) (eSmooth z)) =
        ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro w
      rfl
    rw [hcast]
    congr 1
  have hgrad_total :
      (T% fun z => gradientFun (I := I) g eSmooth z) =ᶠ[𝓝 q]
        (T% fun z => gradientFun (I := I) g
          (Inverse.branchEnergy (I := I) g B) z) := by
    filter_upwards [hgrad_eq] with z hz
    change TotalSpace.mk' E z (gradientFun (I := I) g eSmooth z) =
      TotalSpace.mk' E z
        (gradientFun (I := I) g (Inverse.branchEnergy (I := I) g B) z)
    rw [hz]
  have hgradSmooth : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (T% fun z => gradientFun (I := I) g eSmooth z) := by
    simpa only [gradient_eq_gradFun] using
      gradFun_contMDiff_total (I := I) g heSmooth
  have hgradAt : MDiffAt
      (T% fun z => gradientFun (I := I) g
        (Inverse.branchEnergy (I := I) g B) z) q := by
    have hsmoothAt :=
      hgradSmooth.contMDiffAt.congr_of_eventuallyEq hgrad_total.symm
    exact hsmoothAt.mdifferentiableAt (by simp)
  have hlaunch : Continuous (fun s : Real =>
      tangentSpaceModelContinuousLinearEquiv (I := I) p (u + s • w₁)) := by
    fun_prop
  have hsrc_ev : ∀ᶠ s in 𝓝 (0 : Real),
      tangentSpaceModelContinuousLinearEquiv (I := I) p (u + s • w₁) ∈
        B.hom.source := by
    have hsrc0 :
        tangentSpaceModelContinuousLinearEquiv (I := I) p
          (u + (0 : Real) • w₁) ∈ B.hom.source := by
      simpa only [zero_smul, add_zero] using hu
    exact hlaunch.continuousAt (B.hom.open_source.mem_nhds hsrc0)
  have hgrad_ev :
      (fun s => gradientFun (I := I) g
        (Inverse.branchEnergy (I := I) g B) (η s)) =ᶠ[𝓝 (0 : Real)] V := by
    filter_upwards [hsrc_ev] with s hs
    change gradientFun (I := I) g
        (Inverse.branchEnergy (I := I) g B)
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w₁) 1) =
      (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w₁) 1).snd
    rw [← Intrinsic.Geodesic.expMapIntrinsic_def]
    exact Inverse.grad_branchEnergy (I := I) B hs
  have hcov_grad :=
    ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g η hgrad_ev
  have hchain := Comparison.Variation.Covariant.covDerivAlong_restrict_eq_leviCivita
    (I := I) g η
      (fun z => gradientFun (I := I) g
        (Inverse.branchEnergy (I := I) g B) z) 0 hη
      (by
        simpa only [η, F, q, zero_smul, add_zero, Intrinsic.Geodesic.expMapIntrinsic_def] using
          hgradAt)
  have hηvelocity :
      (mfderiv 𝓘(Real, Real) I η 0 : Real →L[Real] TangentSpace I (η 0)) 1 =
        J w₁ 1 := by
    rfl
  have hη0 : η 0 = q := by
    simp only [η, F, q, zero_smul, add_zero, Intrinsic.Geodesic.expMapIntrinsic_def]
  have hchain' :
      covDerivAlong (I := I) g η
          (fun s => gradientFun (I := I) g
            (Inverse.branchEnergy (I := I) g B) (η s)) 0 =
        (leviCivitaConnection (I := I) g).toFun
          (fun z => gradientFun (I := I) g
            (Inverse.branchEnergy (I := I) g B) z)
          q (J w₁ 1) := by
    rw [hη0] at hηvelocity hchain
    exact hchain.trans
      (congrArg
        (fun Z : TangentSpace I q =>
          (leviCivitaConnection (I := I) g).toFun
            (fun z => gradientFun (I := I) g
              (Inverse.branchEnergy (I := I) g B) z) q Z)
        hηvelocity)
  have hcomm := Comparison.Variation.FirstVariation.commute_ds_dt_intrinsic (I := I) g F hF 1
  have hbase :
      (fun t : Real => F 0 t) =
        fun t => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t := by
    funext t
    simp only [F, zero_smul, add_zero]
  have hfield :
      (fun t : Real =>
        mfderiv 𝓘(Real, Real) I (fun s : Real => F s t) 0 (1 : Real)) =
        intrinsicJacobi (I := I) g hEnorm p u w₁ := by
    funext t
    rfl
  have hcomm' :
      covDerivAlong (I := I) g η V 0 =
        covDerivAlong (I := I) g
          (fun t => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
          (intrinsicJacobi (I := I) g hEnorm p u w₁) 1 := by
    rw [hbase, hfield] at hcomm
    change
      covDerivAlong (I := I) g (fun s : Real => F s 1)
          (fun s : Real =>
            mfderiv 𝓘(Real, Real) I (fun t : Real => F s t) 1 (1 : Real)) 0 =
        covDerivAlong (I := I) g
          (fun t => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
          (intrinsicJacobi (I := I) g hEnorm p u w₁) 1
    exact hcomm
  have hvec :
      (leviCivitaConnection (I := I) g).toFun
          (fun z => gradientFun (I := I) g
            (Inverse.branchEnergy (I := I) g B) z)
          q (J w₁ 1) =
        covDerivAlong (I := I) g
          (fun t => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
          (intrinsicJacobi (I := I) g hEnorm p u w₁) 1 :=
    hchain'.symm.trans (hcov_grad.trans hcomm')
  have hpair :
      g.inner q
          ((leviCivitaConnection (I := I) g).toFun
            (fun z => gradientFun (I := I) g
              (Inverse.branchEnergy (I := I) g B) z)
            q (J w₁ 1))
          (J w₂ 1) =
        g.inner q
          (covDerivAlong (I := I) g
            (fun t => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u t)
            (intrinsicJacobi (I := I) g hEnorm p u w₁) 1)
          (J w₂ 1) :=
    congrArg (fun Z : TangentSpace I q => g.inner q Z (J w₂ 1)) hvec
  have hhess :=
    hessFun_eq_cov_local (I := I) g hUopen heU hqU (J w₁ 1) (J w₂ 1)
  simp only [q, J, Intrinsic.Geodesic.expMapIntrinsic_def] at hhess hpair ⊢
  exact hhess.trans hpair

theorem branchHess_eq_covDeriv_endpoint
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u w₁ w₂ : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u) :
    let γ : Real → M :=
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let J := fun w =>
      intrinsicJacobi (I := I) g hEnorm p u w
    hessFun (I := I) g
        (Inverse.branchRadius (I := I) g B)
        (γ 1) (J w₁ 1) (J w₂ 1)
      =
        g.inner (γ 1)
          (covDerivAlong (I := I) g γ (J w₁) 1)
          (J w₂ 1) / Real.sqrt (g.inner p u u)
        -
        (g.inner p u w₁ * g.inner p u w₂) /
          (Real.sqrt (g.inner p u u)) ^ 3 := by
  dsimp only
  let F : Real → Real → M := fun s t =>
    Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w₁) t
  let γ : Real → M := fun t => F 0 t
  let η : Real → M := fun s => F s 1
  let J : TangentSpace I p → ∀ t, TangentSpace I (γ t) := fun w t =>
    intrinsicJacobi (I := I) g hEnorm p u w t
  let V : ∀ s, TangentSpace I (η s) := fun s =>
    (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w₁) 1).snd
  let a : Real → Real := fun s =>
    Real.sqrt (g.inner p (u + s • w₁) (u + s • w₁))
  let q : M := Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u
  have hη : ContMDiff 𝓘(Real, Real) I ∞ η := by
    have hincl : ContMDiff 𝓘(Real, Real)
        (𝓘(Real, Real).prod 𝓘(Real, Real)) ∞
        (fun s : Real => (s, (1 : Real))) :=
      contMDiff_id.prodMk contMDiff_const
    exact (Intrinsic.intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w₁ : E)).comp
      hincl
  obtain ⟨U, hUopen, hqU, hrU⟩ :=
    Inverse.branchRadius_open (I := I) B hu hu_pos
  obtain ⟨rSmooth, hrSmooth, hr_eq⟩ :=
    DifferentialGeometry.exists_smooth_germ (I := I) hUopen hqU hrU
  have hgrad_eq :
      (fun z => gradientFun (I := I) g rSmooth z) =ᶠ[𝓝 q]
        fun z => gradientFun (I := I) g
          (Inverse.branchRadius (I := I) g B) z := by
    filter_upwards [hr_eq.eventuallyEq_nhds] with z hz
    unfold gradientFun mvfderiv
    rw [hz.eq_of_nhds]
    rw [hz.mfderiv_eq]
    have hcast :
        (tangentSpaceCast 𝓘(ℝ, ℝ) (Inverse.branchRadius (I := I) g B z)
            (rSmooth z) :
          TangentSpace 𝓘(ℝ, ℝ) (Inverse.branchRadius (I := I) g B z) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ) (rSmooth z)) =
        ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro w
      rfl
    rw [hcast]
    congr 1
  have hgrad_total :
      (T% fun z => gradientFun (I := I) g rSmooth z) =ᶠ[𝓝 q]
        (T% fun z => gradientFun (I := I) g
          (Inverse.branchRadius (I := I) g B) z) := by
    filter_upwards [hgrad_eq] with z hz
    change
      TotalSpace.mk' E z (gradientFun (I := I) g rSmooth z) =
        TotalSpace.mk' E z
          (gradientFun (I := I) g
            (Inverse.branchRadius (I := I) g B) z)
    rw [hz]
  have hgradSmooth : ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (T% fun z => gradientFun (I := I) g rSmooth z) := by
    simpa only [gradient_eq_gradFun] using
      gradFun_contMDiff_total (I := I) g hrSmooth
  have hgradAt : MDiffAt
      (T% fun z => gradientFun (I := I) g
        (Inverse.branchRadius (I := I) g B) z) q := by
    have hsmoothAt :=
      hgradSmooth.contMDiffAt.congr_of_eventuallyEq hgrad_total.symm
    exact hsmoothAt.mdifferentiableAt (by simp)
  have hlaunch : Continuous (fun s : Real =>
      tangentSpaceModelContinuousLinearEquiv (I := I) p (u + s • w₁)) := by
    fun_prop
  have hsrc_ev : ∀ᶠ s in 𝓝 (0 : Real),
      tangentSpaceModelContinuousLinearEquiv (I := I) p (u + s • w₁) ∈
        B.hom.source := by
    have hsrc0 :
        tangentSpaceModelContinuousLinearEquiv (I := I) p
          (u + (0 : Real) • w₁) ∈ B.hom.source := by
      simpa only [zero_smul, add_zero] using hu
    exact hlaunch.continuousAt (B.hom.open_source.mem_nhds hsrc0)
  have hsq_cont : Continuous
      (fun s : Real => g.inner p (u + s • w₁) (u + s • w₁)) := by
    fun_prop
  have hpos_ev : ∀ᶠ s in 𝓝 (0 : Real),
      0 < g.inner p (u + s • w₁) (u + s • w₁) := by
    have hpos0 :
        0 <
          g.inner p (u + (0 : Real) • w₁)
            (u + (0 : Real) • w₁) := by
      simpa only [zero_smul, add_zero] using hu_pos
    exact hsq_cont.continuousAt (isOpen_Ioi.mem_nhds hpos0)
  have hgrad_ev :
      (fun s => gradientFun (I := I) g
        (Inverse.branchRadius (I := I) g B) (η s)) =ᶠ[𝓝 (0 : Real)]
      (fun s => (a s)⁻¹ • V s) := by
    filter_upwards [hsrc_ev, hpos_ev] with s hs hsp
    change gradientFun (I := I) g
        (Inverse.branchRadius (I := I) g B)
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (u + s • w₁) 1) =
      (Real.sqrt (g.inner p (u + s • w₁) (u + s • w₁)))⁻¹ •
        (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p (u + s • w₁) 1).snd
    rw [← Intrinsic.Geodesic.expMapIntrinsic_def]
    exact Inverse.grad_branchRadius (I := I) B hs hsp
  have hcov_grad :=
    ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq (I := I) g η hgrad_ev
  have hchain := Comparison.Variation.Covariant.covDerivAlong_restrict_eq_leviCivita
    (I := I) g η
      (fun z => gradientFun (I := I) g
        (Inverse.branchRadius (I := I) g B) z) 0 hη
      (by
        simpa only [η, F, q, zero_smul, add_zero, Intrinsic.Geodesic.expMapIntrinsic_def] using
          hgradAt)
  have hηvelocity :
      (mfderiv 𝓘(Real, Real) I η 0 : Real →L[Real] TangentSpace I (η 0)) 1 =
        J w₁ 1 := by
    rfl
  have hη0 : η 0 = q := by
    simp only [η, F, q, zero_smul, add_zero, Intrinsic.Geodesic.expMapIntrinsic_def]
  have hchain' :
      covDerivAlong (I := I) g η
          (fun s => gradientFun (I := I) g
            (Inverse.branchRadius (I := I) g B) (η s)) 0 =
        (leviCivitaConnection (I := I) g).toFun
          (fun z => gradientFun (I := I) g
            (Inverse.branchRadius (I := I) g B) z)
          q (J w₁ 1) := by
    rw [hη0] at hηvelocity hchain
    exact hchain.trans
      (congrArg
        (fun Z : TangentSpace I q =>
          (leviCivitaConnection (I := I) g).toFun
            (fun z => gradientFun (I := I) g
              (Inverse.branchRadius (I := I) g B) z) q Z)
        hηvelocity)
  have hend := endpointJacobi_eq (I := I) g hEnorm p
    (u := u) (w := w₁) hu_pos
  have hend' :
      covDerivAlong (I := I) g η (fun s => (a s)⁻¹ • V s) 0 =
        (Real.sqrt (g.inner p u u))⁻¹ •
            covDerivAlong (I := I) g γ (J w₁) 1
          - (g.inner p u w₁ /
              (Real.sqrt (g.inner p u u)) ^ 3) • V 0 := by
    simpa only [F, γ, η, V, a, J, zero_smul, add_zero] using hend
  have hV0 :
      V 0 =
        (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p u 1).snd := by
    change
      (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p
          (u + (0 : Real) • w₁) 1).snd =
        (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p u 1).snd
    rw [zero_smul, add_zero]
  have hgauss :
      g.inner q (V 0) (J w₂ 1) = g.inner p u w₂ := by
    rw [hV0]
    change
      g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u 1)
          (Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p u 1).snd
          (intrinsicJacobi (I := I) g hEnorm p u w₂ 1) =
        g.inner p u w₂
    exact intrinsicJacobi_perp (I := I) g hEnorm p u w₂
  have hvec :
      (leviCivitaConnection (I := I) g).toFun
          (fun z => gradientFun (I := I) g
            (Inverse.branchRadius (I := I) g B) z)
          q (J w₁ 1) =
        (Real.sqrt (g.inner p u u))⁻¹ •
            covDerivAlong (I := I) g γ (J w₁) 1
          - (g.inner p u w₁ /
              (Real.sqrt (g.inner p u u)) ^ 3) • V 0 :=
    hchain'.symm.trans (hcov_grad.trans hend')
  have hinner_sub (X Y Z : TangentSpace I q) :
      g.inner q (X - Y) Z = g.inner q X Z - g.inner q Y Z := by
    rw [g.symm q (X - Y) Z, g.symm q X Z, g.symm q Y Z]
    exact ContinuousLinearMap.map_sub (g.inner q Z) X Y
  have hinner_smul (r : Real) (X Z : TangentSpace I q) :
      g.inner q (r • X) Z = r * g.inner q X Z := by
    rw [g.symm q (r • X) Z, g.symm q X Z]
    simpa only [smul_eq_mul] using
      (g.inner q Z).map_smul r X
  have hpair :
      g.inner q
          ((leviCivitaConnection (I := I) g).toFun
            (fun z => gradientFun (I := I) g
              (Inverse.branchRadius (I := I) g B) z)
            q (J w₁ 1))
          (J w₂ 1) =
        (Real.sqrt (g.inner p u u))⁻¹ *
            g.inner q
              (covDerivAlong (I := I) g γ (J w₁) 1)
              (J w₂ 1)
          - (g.inner p u w₁ /
              (Real.sqrt (g.inner p u u)) ^ 3) *
              g.inner q (V 0) (J w₂ 1) := by
    calc
      _ = g.inner q
          ((Real.sqrt (g.inner p u u))⁻¹ •
              covDerivAlong (I := I) g γ (J w₁) 1
            - (g.inner p u w₁ /
                (Real.sqrt (g.inner p u u)) ^ 3) • V 0)
          (J w₂ 1) :=
        congrArg
          (fun Z : TangentSpace I q => g.inner q Z (J w₂ 1)) hvec
      _ = g.inner q
            ((Real.sqrt (g.inner p u u))⁻¹ •
              covDerivAlong (I := I) g γ (J w₁) 1)
            (J w₂ 1)
          - g.inner q
            ((g.inner p u w₁ /
              (Real.sqrt (g.inner p u u)) ^ 3) • V 0)
            (J w₂ 1) :=
        hinner_sub _ _ _
      _ = _ := by
        exact congrArg₂ (fun x y : Real => x - y)
          (hinner_smul _ _ _)
          (hinner_smul _ _ _)
  rw [hgauss] at hpair
  have hγeq :
      γ = Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u := by
    funext t
    simp only [γ, F, zero_smul, add_zero]
  rw [hγeq] at hpair
  simp only [q, J, Intrinsic.Geodesic.expMapIntrinsic_def] at hpair
  have hJeq :
      (fun t : Real => intrinsicJacobi (I := I) g hEnorm p u w₁ t) =
        intrinsicJacobi (I := I) g hEnorm p u w₁ := by
    funext t
    rfl
  rw [hJeq] at hpair
  have hhess :=
    hessFun_eq_cov_local (I := I) g hUopen hrU hqU
      (J w₁ 1) (J w₂ 1)
  simp only [J, Intrinsic.Geodesic.expMapIntrinsic_def] at hhess ⊢
  refine hhess.trans ?_
  have hpair' := hpair
  simp only [gradient_eq_gradFun] at hpair'
  rw [hpair']
  have hroot_ne : Real.sqrt (g.inner p u u) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hu_pos)
  have halgebra (A b c r : Real) (hr : r ≠ 0) :
      r⁻¹ * A - b / r ^ 3 * c = A / r - (b * c) / r ^ 3 := by
    field_simp [hr]
  exact halgebra _ _ _ _ hroot_ne


theorem branchHess_jacobi
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u w₁ w₂ : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u) :
    let γ : Real → M :=
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let J := fun w =>
      intrinsicJacobi (I := I) g hEnorm p u w
    let a := Real.sqrt (g.inner p u u)
    hessFun (I := I) g
        (Inverse.branchRadius (I := I) g B)
        (γ 1) (J w₁ 1) (J w₂ 1)
      =
        g.inner (γ 1)
          (covDerivAlong (I := I) g γ (J w₁) 1)
          (J w₂ 1) / a
        -
        (g.inner p u w₁ * g.inner p u w₂) / a ^ 3 := by
  dsimp only
  simpa only using
    branchHess_eq_covDeriv_endpoint (I := I) B hu hu_pos

theorem branchHess_shape
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u w₁ w₂ : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (hu_pos : 0 < g.inner p u u)
    (hw₁ : g.inner p u w₁ = 0)
    (hw₂ : g.inner p u w₂ = 0) :
    let γ : Real → M :=
      Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
    let J := fun w =>
      intrinsicJacobi (I := I) g hEnorm p u w
    hessFun (I := I) g
        (Inverse.branchRadius (I := I) g B)
        (γ 1) (J w₁ 1) (J w₂ 1)
      =
        g.inner (γ 1)
          (covDerivAlong (I := I) g γ (J w₁) 1)
          (J w₂ 1) /
        Real.sqrt (g.inner p u u) := by
  dsimp only
  rw [branchHess_jacobi (I := I) B hu hu_pos
    (w₁ := w₁) (w₂ := w₂), hw₁, hw₂]
  ring

theorem intrinsicJacobi_li
    {ι : Type*}
    {g : SmoothRiemannianMetric I M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g}
    {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (v : ι → TangentSpace I p)
    (hv : LinearIndependent Real v) :
    LinearIndependent Real fun i =>
      intrinsicJacobi (I := I) g hEnorm p u (v i) 1 := by
  apply linearIndependent_intrinsicJacobi_of_not_isConjVec g hEnorm p u v hv one_ne_zero
  simp only [one_smul]
  intro hnot
  apply hnot
  exact Function.LeftInverse.injective (fun w : E => Inverse.inv_exp_mfderiv B hu w)

open Set in
theorem branchEnergy_hess_pos
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g} {p : M}
    (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    {κ : ℝ} (hκ : κ < (Real.pi / 2) ^ 2)
    (hcurv : let γ := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
        g.inner (γ t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) (γ t))
            v (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) v ≤
          κ * g.inner (γ t) v v)
    (Y : TangentSpace I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u)) (hY : Y ≠ 0) :
    0 < hessFun (I := I) g (Inverse.branchEnergy (I := I) g B)
      (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u) Y Y := by
  classical
  let γ := Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u
  let q := Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u
  let w : E := mfderiv I 𝓘(ℝ, E) B.inv q Y
  let J := intrinsicJacobi (I := I) g hEnorm p u (show TangentSpace I p from w)
  let expf : E → M := fun z => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
    (show TangentSpace I p from z)
  have hqDom : q ∈ B.dom := by
    have he := B.hom_eq hu
    dsimp only at he
    rw [ContinuousLinearEquiv.symm_apply_apply] at he
    rw [show q = B.hom (u : E) from he]
    exact B.hom.map_source hu
  have hinv : B.inv q = (u : E) := by
    have he := B.left_inv hu
    rw [ContinuousLinearEquiv.symm_apply_apply] at he
    exact he
  have hJw : J 1 = Y := by
    have hright := Inverse.exp_inv_mfderiv (I := I) B hqDom Y
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hright
    change (mfderiv 𝓘(ℝ, E) I expf (B.inv q) w : E) = (Y : E) at hright
    rw [hinv] at hright
    have hj := intrinsic_jacobi_one (I := I) g hEnorm p (u : E) w
    change (J 1 : E) = (mfderiv 𝓘(ℝ, E) I expf (u : E) w : E) at hj
    exact hj.trans hright
  have hJ_ne : ¬ ∀ t ∈ Icc (0 : ℝ) 1, J t = 0 := by
    intro hz
    exact hY (hJw.symm.trans (hz 1 (right_mem_Icc.mpr zero_le_one)))
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    Intrinsic.Geodesic.intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hpos := Comparison.Variation.Jacobi.jacobi_pair_pos g γ J zero_le_one isOpen_univ (subset_univ _)
    (hγ.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contMDiffOn
    (fun t _ => (intrinsicJacobi_diff (I := I) g hEnorm p u
      (show TangentSpace I p from w) t).1)
    (fun t _ => (intrinsicJacobi_diff (I := I) g hEnorm p u
      (show TangentSpace I p from w) t).2)
    (fun t _ => intrinsic_jacobi (I := I) g hEnorm p (u : E) w t)
    (intrinsicJacobi_zero (I := I) g hEnorm p u (show TangentSpace I p from w))
    hJ_ne (by simpa only [sub_zero, one_pow, mul_one] using hκ)
    (fun t ht => hcurv t ht (J t))
  have hh := branchEnergy_hess (I := I) B
    (u := u) (w₁ := (show TangentSpace I p from w))
    (w₂ := (show TangentSpace I p from w)) hu
  change hessFun (I := I) g (Inverse.branchEnergy (I := I) g B) (γ 1) (J 1) (J 1) =
    g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) at hh
  rw [← hh] at hpos
  simpa only [hJw, γ, Intrinsic.Geodesic.expMapIntrinsic_def] using! hpos

theorem branchEnergy_hess_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    (p : M) (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    (hzero : (0 : E) ∈ B.hom.source) (Y Z : TangentSpace I p) :
    hessFun (I := I) g (Inverse.branchEnergy (I := I) g B) p Y Z =
      g.inner p Y Z := by
  classical
  let γ : Real → M :=
    Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (0 : TangentSpace I p)
  let J : TangentSpace I p → ∀ t, TangentSpace I (γ t) := fun W =>
    intrinsicJacobi (I := I) g hEnorm p (0 : TangentSpace I p) W
  have hγ (t : Real) : γ t = p := by
    have hs :=
      Intrinsic.Geodesic.intrinsicGeodesic_smul
        (I := I) g hEnorm p (0 : TangentSpace I p) t
    rw [smul_zero] at hs
    have hzero :
        Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
            (0 : TangentSpace I p) 1 = p := by
      simpa only [Intrinsic.Geodesic.expMapIntrinsic_def] using!
        expMapIntrinsic_zero (I := I) g hEnorm p
    exact hs.symm.trans hzero
  have hJ (W : TangentSpace I p) (t : Real) :
      (J W t : E) = t • (W : E) := by
    have hraw :=
      intrinsic_jacobi_at
        (I := I) g hEnorm p (0 : E) (W : E) t
    rw [smul_zero] at hraw
    change
      (J W t : E) =
        (mfderiv 𝓘(Real, E) I
          (fun v : E =>
            Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
              (show TangentSpace I p from v))
          (0 : E)) (t • (W : E)) at hraw
    rw [Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero
      (I := I) g hEnorm p] at hraw
    simpa only [ContinuousLinearMap.id_apply] using! hraw
  have hcurve :
      γ =ᶠ[𝓝 (1 : Real)] fun _ : Real => p :=
    Filter.Eventually.of_forall hγ
  have hfield :
      ∀ᶠ t in 𝓝 (1 : Real),
        (J Y t : E) =
          ((show TangentSpace I p from t • (Y : E)) : E) :=
    Filter.Eventually.of_forall (hJ Y)
  have hcongr :=
    Derivative.covDerivAlong_congr_curve
      (I := I) g (J Y)
        (fun t : Real => show TangentSpace I p from t • (Y : E))
        hcurve hfield
  have hline :
      HasDerivAt (fun t : Real => t • (Y : E)) (Y : E) 1 := by
    simpa only [one_smul, id_eq] using!
      ((hasDerivAt_id (1 : Real)).smul_const (Y : E))
  have hconst :=
    Derivative.covDerivAlong_const
      (I := I) g p
        (fun t : Real => show TangentSpace I p from t • (Y : E))
        1 hline.differentiableAt
  have hcov :
      (covDerivAlong (I := I) g γ (J Y) 1 : E) = (Y : E) :=
    hcongr.trans (hconst.trans hline.deriv)
  have hh :=
    branchEnergy_hess
      (I := I) B (u := (0 : TangentSpace I p))
        (w₁ := Y) (w₂ := Z) hzero
  change
    hessFun (I := I) g (Inverse.branchEnergy (I := I) g B)
        (γ 1) (J Y 1) (J Z 1) =
      g.inner (γ 1) (covDerivAlong (I := I) g γ (J Y) 1) (J Z 1) at hh
  rw [hγ 1, hJ Y 1, hJ Z 1, one_smul, one_smul, hcov] at hh
  exact hh

theorem exists_intrinsicJacobi_one_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p)
    {u : TangentSpace I p}
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (Y : TangentSpace I (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p u 1)) :
    ∃ w : TangentSpace I p,
      intrinsicJacobi (I := I) g hEnorm p u w 1 = Y := by
  let eP : TangentSpace I p ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) p
  let uE : E := eP u
  let expf : E → M := fun v =>
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (eP.symm v)
  let q : M := expf uE
  let eU : TangentSpace 𝓘(Real, E) uE ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) uE
  let eQ : TangentSpace I q ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) q
  have hq : q ∈ B.dom := by
    rw [show q = B.hom uE from B.hom_eq hu]
    exact B.hom.map_source hu
  have hinv : B.inv q = uE := by
    simpa only [q, expf, uE, eP] using B.left_inv hu
  let dInv : E := eU (mfderiv I 𝓘(Real, E) B.inv q Y)
  let w : TangentSpace I p := eP.symm dInv
  refine ⟨w, ?_⟩
  have hexpInv := Inverse.exp_inv_mfderiv (I := I) B hq Y
  rw [hinv] at hexpInv
  have hmodel :
      eQ (mfderiv 𝓘(Real, E) I expf uE (eU.symm dInv)) = eQ Y := by
    dsimp only [q, expf, uE, eP, eU, eQ, dInv] at hexpInv ⊢
    exact hexpInv
  have hexp :
      mfderiv 𝓘(Real, E) I expf uE (eU.symm dInv) = Y :=
    eQ.injective hmodel
  let expOld : E → M := fun v =>
    Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
      (show TangentSpace I p from v)
  have hexpFun : expOld = expf := by
    funext v
    simp only [expOld, expf, eP,
      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  have hcurve :
      (fun s : Real => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from uE + s • dInv) 1) =
        fun s => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (u + s • w) 1 := by
    funext s
    congr 2
  have hj := intrinsic_jacobi_one (I := I) g hEnorm p uE dInv
  change
    mfderiv 𝓘(Real, Real) I
        (fun s : Real => Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (show TangentSpace I p from uE + s • dInv) 1)
        0 (1 : Real) =
      mfderiv 𝓘(Real, E) I expOld uE
        (show TangentSpace 𝓘(Real, E) uE from dInv) at hj
  rw [hexpFun] at hj
  have hdir :
      (show TangentSpace 𝓘(Real, E) uE from dInv) = eU.symm dInv := by
    with_unfolding_all rfl
  have hrhs :
      mfderiv 𝓘(Real, E) I expf uE
          (show TangentSpace 𝓘(Real, E) uE from dInv) = Y := by
    rw [hdir]
    exact hexp
  rw [hrhs] at hj
  rw [hcurve] at hj
  with_unfolding_all exact hj




end DifferentialGeometry.Geometry.Exponential.Variation
