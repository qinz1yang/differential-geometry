module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJet
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Jacobi
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.JacobiJets
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJ_scale
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (u a b : E) (r t : ℝ) :
    (intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t) : E) =
      t • (intrinsicLaunchJ (I := I) g hEnorm p
        (t • u) (t • a) b (r, 1) : E) := by
  have hJL :
      (intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t) : E) =
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from u + r • a) b t : E) :=
    congrArg (fun z ↦ (z : E))
      (intrinsicLaunchJ_at (I := I) g hEnorm p u a b r t)
  have hJR :
      (intrinsicLaunchJ (I := I) g hEnorm p
        (t • u) (t • a) b (r, 1) : E) =
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from t • u + r • (t • a)) b 1 : E) :=
    congrArg (fun z ↦ (z : E))
      (intrinsicLaunchJ_at (I := I) g hEnorm p (t • u) (t • a) b r 1)
  have hleft := Exponential.Variation.intrinsic_jacobi_at (I := I) g hEnorm p
    (u + r • a) b t
  have hright := Exponential.Variation.intrinsic_jacobi_one (I := I) g hEnorm p
    (t • u + r • (t • a)) b
  have hleftE :
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from u + r • a) b t : E) =
        (mfderiv (modelWithCornersSelf ℝ E) I
          (fun z : E ↦ Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from z))
          (t • (u + r • a)) (t • b) : E) :=
    congrArg (fun z ↦ (z : E)) hleft
  have hrightE :
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from t • u + r • (t • a)) b 1 : E) =
        (mfderiv (modelWithCornersSelf ℝ E) I
          (fun z : E ↦ Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from z))
          (t • u + r • (t • a)) b : E) :=
    congrArg (fun z ↦ (z : E)) hright
  have hbase : t • (u + r • a) = t • u + r • (t • a) := by
    module
  let D := mfderiv (modelWithCornersSelf ℝ E) I
    (fun z : E ↦ Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
      (show TangentSpace I p from z)) (t • u + r • (t • a))
  have hDbase :
      (mfderiv (modelWithCornersSelf ℝ E) I
          (fun z : E ↦ Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from z))
          (t • (u + r • a)) (t • b) : E) = D (t • b) := by
    rw [hbase]
  have hDlin : D (t • b) = t • D b := D.map_smul t b
  have hR : D b =
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
        (show TangentSpace I p from t • u + r • (t • a)) b 1 : E) := by
    exact (show D b = D b from rfl).trans hrightE.symm
  have hRsmul := congrArg (fun z : E ↦ t • z) hR
  have hJRsmul := congrArg (fun z : E ↦ t • z) hJR.symm
  exact hJL.trans (hleftE.trans
    (hDbase.trans (hDlin.trans (hRsmul.trans hJRsmul))))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJ_zero_scale
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (r t : ℝ) :
    (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (r, t) : E) =
      t • (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (t * r, 1) : E) := by
  have hscale := intrinsicLaunchJ_scale (I := I) g hEnorm p 0 a b r t
  have hleft := congrArg (fun z ↦ (z : E))
    (intrinsicLaunchJ_at (I := I) g hEnorm p (t • (0 : E)) (t • a) b r 1)
  have hright := congrArg (fun z ↦ (z : E))
    (intrinsicLaunchJ_at (I := I) g hEnorm p 0 a b (t * r) 1)
  have hbase : t • (0 : E) + r • (t • a) = (0 : E) + (t * r) • a := by
    module
  have hJac :
      (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from t • (0 : E) + r • (t • a)) b 1 : E) =
        (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from (0 : E) + (t * r) • a) b 1 : E) :=
    congrArg
      (fun x : E ↦ (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
        (show TangentSpace I p from x) b 1 : E)) hbase
  have hlaunch :
      (intrinsicLaunchJ (I := I) g hEnorm p
          (t • (0 : E)) (t • a) b (r, 1) : E) =
        (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (t * r, 1) : E) :=
    hleft.trans (hJac.trans hright.symm)
  exact hscale.trans (congrArg (fun z : E ↦ t • z) hlaunch)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJ_zero_base_one
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) :
    id (α := E) (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (0, 1)) = b := by
  have hJ := congrArg (fun z ↦ id (α := E) z)
    (intrinsicLaunchJ_zero (I := I) g hEnorm p 0 a b 1)
  have hOne := congrArg (fun z ↦ id (α := E) z)
    (Exponential.Variation.intrinsic_jacobi_one (I := I) g hEnorm p
      (show TangentSpace I p from (0 : E))
      (show TangentSpace I p from b))
  have hD := Exponential.Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero (I := I) g hEnorm p
  have happ := congrArg
    (fun D ↦ id (α := E)
      (D (show TangentSpace (modelWithCornersSelf ℝ E) (0 : E)
        from b))) hD
  calc
    id (α := E) (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (0, 1)) =
        id (α := E) (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
          (show TangentSpace I p from (0 : E))
          (show TangentSpace I p from b) 1) := hJ
    _ = id (α := E)
        ((mfderiv (modelWithCornersSelf ℝ E) I
          (fun z : E ↦ Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from z)) (0 : E))
          (show TangentSpace (modelWithCornersSelf ℝ E) (0 : E)
            from b)) := hOne
    _ = b := happ.trans (by rfl)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJet_zero_scale
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (n : ℕ) (r t : ℝ) :
    (intrinsicLaunchJet (I := I) g hEnorm p 0 a b n (r, t) : E) =
      t ^ (n + 1) •
        (intrinsicLaunchJet (I := I) g hEnorm p 0 a b n (t * r, 1) : E) := by
  induction n generalizing r with
  | zero =>
      simpa only [intrinsicLaunchJet_zero, Nat.zero_add, pow_one] using
        intrinsicLaunchJ_zero_scale (I := I) g hEnorm p a b r t
  | succ n ih =>
      let f : ℝ → ℝ → M := fun s v ↦
        intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((s, 0), v)
      let W : ∀ s v : ℝ, TangentSpace I (f s v) := fun s v ↦
        intrinsicLaunchJet (I := I) g hEnorm p 0 a b n (s, v)
      let γ : ℝ → M := fun s ↦ f s t
      let γ1 : ℝ → M := fun s ↦ f s 1
      let Wt : ∀ s : ℝ, TangentSpace I (γ s) := fun s ↦ W s t
      let W1 : ∀ s : ℝ, TangentSpace I (γ1 s) := fun s ↦ W s 1
      have hcurveEq : γ = fun s : ℝ ↦ γ1 (t * s) := by
        funext s
        dsimp only [γ, γ1, f, intrinsicLaunch3]
        have hgeo := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
          (show TangentSpace I p from s • a) t
        have hvec :
            t • (show TangentSpace I p from s • a) =
              (show TangentSpace I p from (t * s) • a) := by
          apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
          change t • (s • a) = (t * s) • a
          rw [smul_smul]
        have hzeroL :
            (show TangentSpace I p from (0 : E) + s • a + (0 : ℝ) • b) =
              (show TangentSpace I p from s • a) := by
          apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
          change (0 : E) + s • a + (0 : ℝ) • b = s • a
          module
        have hzeroR :
            (show TangentSpace I p from (0 : E) + (t * s) • a + (0 : ℝ) • b) =
              (show TangentSpace I p from (t * s) • a) := by
          apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
          change (0 : E) + (t * s) • a + (0 : ℝ) • b = (t * s) • a
          module
        convert hgeo.symm.trans (congrArg
          (fun v : TangentSpace I p ↦ Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v 1) hvec) using 1
        · exact congrArg
            (fun v : TangentSpace I p ↦ Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v t) hzeroL
        · exact congrArg
            (fun v : TangentSpace I p ↦ Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v 1) hzeroR
      have hfield : ∀ s : ℝ,
          (Wt s : E) = t ^ (n + 1) • (W1 (t * s) : E) := by
        intro s
        exact ih s
      have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := r)
        Wt (fun s : ℝ ↦ t ^ (n + 1) • W1 (t * s))
        (Filter.Eventually.of_forall (fun s ↦ congrFun hcurveEq s))
        (Filter.Eventually.of_forall hfield)
      have hsmul := Connection.ParallelTransport.Derivative.covDerivAlong_smul (I := I) g
        (fun s : ℝ ↦ γ1 (t * s)) (t ^ (n + 1))
        (fun s : ℝ ↦ W1 (t * s)) r
      have hcomp := Connection.ParallelTransport.Derivative.covDeriv_comp_mul (I := I) g γ1 W1 t r
      have hcongrE := congrArg (fun z ↦ (z : E)) hcongr
      have hsmulE := congrArg (fun z ↦ (z : E)) hsmul
      have hcompE := congrArg (fun z ↦ (z : E)) hcomp
      rw [intrinsicLaunchJet_succ]
      change (covDerivAlong (I := I) g γ Wt r : E) = _
      rw [hcongrE, hsmulE, hcompE]
      change t ^ (n + 1) • (t • (covDerivAlong (I := I) g γ1 W1 (t * r) : E)) = _
      rw [smul_smul]
      congr 1

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem covDerivAlong_const_linear
    (g : SmoothRiemannianMetric I M) (p : M) (X : TangentSpace I p) (t : ℝ) :
    (covDerivAlong (I := I) g (fun _ : ℝ ↦ p)
        (fun s : ℝ ↦ (show TangentSpace I p from s • (X : E))) t : E) =
      (X : E) := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ s • (X : E)) t := by
    fun_prop
  rw [Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
    (fun s : ℝ ↦ (show TangentSpace I p from s • (X : E))) t hdiff]
  simpa using ((hasDerivAt_id t).smul_const (X : E)).deriv

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem covDerivAlong_const_cubic
    (g : SmoothRiemannianMetric I M) (p : M) (X : TangentSpace I p) (t : ℝ) :
    (covDerivAlong (I := I) g (fun _ : ℝ ↦ p)
        (fun s : ℝ ↦ (show TangentSpace I p from s ^ 3 • (X : E))) t : E) =
      (3 * t ^ 2) • (X : E) := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 3 • (X : E)) t := by
    fun_prop
  rw [Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
    (fun s : ℝ ↦ (show TangentSpace I p from s ^ 3 • (X : E))) t hdiff]
  have hpow := (hasDerivAt_id t).pow 3
  have hsmul := hpow.smul_const (X : E)
  convert hsmul.deriv using 1 <;> norm_num

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
theorem covDerivAlong_const_cubic_first
    (g : SmoothRiemannianMetric I M) (p : M) (X : TangentSpace I p) (t : ℝ) :
    (covDerivAlong (I := I) g (fun _ : ℝ ↦ p)
        (fun s : ℝ ↦
          (show TangentSpace I p from (3 * s ^ 2) • (X : E))) t : E) =
      (6 * t) • (X : E) := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ (3 * s ^ 2) • (X : E)) t := by
    fun_prop
  rw [Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
    (fun s : ℝ ↦
      (show TangentSpace I p from (3 * s ^ 2) • (X : E))) t hdiff]
  have hscalar : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
    have hraw := ((hasDerivAt_id t).pow 2).const_mul 3
    have hraw' : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) * s ^ 2)
        ((3 : ℝ) * (2 * t)) t := by
      simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, mul_one] using hraw
    have hcoef : (3 : ℝ) * (2 * t) = 6 * t := by ring
    rw [← hcoef]
    exact hraw'
  exact (hscalar.smul_const (X : E)).deriv

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

section

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrJetResidual_two_zero_eq_six
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (a b : E) :
    (intrinsicJetResidual (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
      (6 : ℝ) •
        (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E) := by
  let f : ℝ → ℝ → M := fun r t ↦
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, 0), t)
  let V : ∀ r t : ℝ, TangentSpace I (f r t) := fun r t ↦
    intrinsicLaunchJ (I := I) g hEnorm p 0 a b (r, t)
  let W : ∀ r t : ℝ, TangentSpace I (f r t) := fun r t ↦
    intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (r, t)
  let γ : ℝ → M := fun t ↦ f 0 t
  let W0 : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ W 0 t
  let X : TangentSpace I p :=
    show TangentSpace I p from
      (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E)
  have hcurve : γ = fun _ : ℝ ↦ p := by
    funext t
    dsimp only [γ, f, intrinsicLaunch3]
    have hz :
        (show TangentSpace I p from (0 : E) + (0 : ℝ) • a + (0 : ℝ) • b) =
          (0 : TangentSpace I p) := by
      apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
      change (0 : E) + (0 : ℝ) • a + (0 : ℝ) • b = 0
      module
    have hcast := congrArg
      (fun v : TangentSpace I p ↦ Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p v t) hz
    have hscale0 := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (0 : TangentSpace I p) t
    rw [smul_zero] at hscale0
    have hzero1 : Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (0 : TangentSpace I p) 1 = p := by
      change Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (0 : TangentSpace I p) = p
      exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
    exact hcast.trans (hscale0.symm.trans hzero1)
  have hW : ∀ t : ℝ, (W0 t : E) = t ^ 3 • (X : E) := by
    intro t
    have hs := intrinsicLaunchJet_zero_scale (I := I) g hEnorm p a b 2 0 t
    dsimp only [W0, W, X]
    rw [mul_zero] at hs
    exact hs
  have hD1 : ∀ t : ℝ,
      (covDerivAlong (I := I) g γ W0 t : E) =
        (3 * t ^ 2) • (X : E) := by
    intro t
    let P : ℝ → TangentSpace I p := fun s ↦
      show TangentSpace I p from s ^ 3 • (X : E)
    have hc := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := t)
      W0 P
      (Filter.Eventually.of_forall (fun s ↦ congrFun hcurve s))
      (Filter.Eventually.of_forall (fun s ↦ hW s))
    have hcE := congrArg (fun z ↦ (z : E)) hc
    exact hcE.trans (covDerivAlong_const_cubic (I := I) g p X t)
  have hD2 :
      (covDerivAlong (I := I) g γ
        (fun t ↦ covDerivAlong (I := I) g γ W0 t) 1 : E) =
        (6 : ℝ) • (X : E) := by
    let P1 : ℝ → TangentSpace I p := fun s ↦
      show TangentSpace I p from (3 * s ^ 2) • (X : E)
    have hc := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := (1 : ℝ))
      (fun t ↦ covDerivAlong (I := I) g γ W0 t) P1
      (Filter.Eventually.of_forall (fun s ↦ congrFun hcurve s))
      (Filter.Eventually.of_forall (fun s ↦ hD1 s))
    have hcE := congrArg (fun z ↦ (z : E)) hc
    have hp :
        (covDerivAlong (I := I) g (fun _ : ℝ ↦ p) P1 1 : E) =
          (6 : ℝ) • (X : E) := by
      simpa only [mul_one] using
        (covDerivAlong_const_cubic_first (I := I) g p X 1)
    exact hcE.trans hp
  have hT : varSnd (I := I) f 0 1 = 0 := by
    unfold varSnd
    have hconst : (fun t : ℝ ↦ f 0 t) = fun _ : ℝ ↦ p := hcurve
    rw [hconst, mfderiv_const]
    rfl
  have hcurv : jacobianCurv (I := I) g f W 0 1 = 0 := by
    let : CovariantDerivative.ContMDiffCovariantDerivative
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) g)
    unfold jacobianCurv curvAlong
    simp only [DifferentialGeometry.Geometry.Curvature.riemannOp_apply_fun]
    change
      (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (f 0 1)) (W 0 1) (varSnd (I := I) f 0 1) (varSnd (I := I) f 0 1) = 0
    rw [hT]
    exact map_zero _
  change
    (Variation.Covariant.jacobianResidual (I := I) g f
      (Variation.Covariant.covFstIter (I := I) g f 2 V) 0 1 : E) = _
  have hWV : Variation.Covariant.covFstIter (I := I) g f 2 V = W := by
    funext r t
    rfl
  rw [hWV]
  unfold Variation.Covariant.jacobianResidual covSnd2 covSnd
  rw [hcurv, add_zero]
  change
    (covDerivAlong (I := I) g γ
      (fun t ↦ covDerivAlong (I := I) g γ W0 t) 1 : E) = _
  exact hD2

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant.TwoParameterFields

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJ_base_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (t : ℝ) :
    (intrinsicLaunchJ (I := I) g hEnorm p 0 a b (0, t) : E) = t • b := by
  rw [intrinsicLaunchJ_zero]
  have hraw := Exponential.Variation.intrinsic_jacobi_at (I := I) g hEnorm p (0 : E) b t
  rw [smul_zero] at hraw
  change
    (Exponential.Variation.intrinsicJacobi (I := I) g hEnorm p
        (show TangentSpace I p from (0 : E))
        (show TangentSpace I p from b) t : E) =
      (mfderiv (modelWithCornersSelf ℝ E) I
        (fun v : E =>
          Exponential.Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p
            (show TangentSpace I p from v))
        (0 : E)) (t • b) at hraw
  rw [Exponential.Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero (I := I) g hEnorm p] at hraw
  with_unfolding_all exact hraw

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrAtom_pathT_base_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (t : ℝ) :
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT.eval
      (I := I) g hEnorm p 0 a b (0, t) : E) = 0 := by
  let f : ℝ → ℝ → M := fun r v =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, 0), v)
  change (Variation.Covariant.TwoParameterFields.varSnd (I := I) f 0 t : E) = 0
  unfold Variation.Covariant.TwoParameterFields.varSnd
  have hconst : (fun v : ℝ => f 0 v) = fun _ : ℝ => p := by
    funext v
    have hs := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (0 : TangentSpace I p) v
    rw [smul_zero] at hs
    have hzero : Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (0 : TangentSpace I p) 1 = p := by
      with_unfolding_all exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
    dsimp only [f, intrinsicLaunch3]
    simp only [zero_smul, add_zero]
    exact hs.symm.trans hzero
  rw [hconst, mfderiv_const]
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrJetResidual_one_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (t : ℝ) :
    (intrinsicJetResidual (I := I) g hEnorm p 0 a b 1 (0, t) : E) = 0 := by
  have heval := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsic_jacobi_residual_term_eval
    (I := I) g hEnorm p 0 a b 1
  have hpoint := congrFun (congrFun heval 0) t
  rw [hpoint]
  let T := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT
  let dT := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathDt
  let A := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aJet 0)
  let dA := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aTime 0)
  let B := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bJet 0)
  let dB := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 0)
  let s3 (x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      Fin 3 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm :=
    Fin.cons x (Fin.cons y (fun _ ↦ z))
  let s4 (w x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      Fin 4 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm :=
    Fin.cons w (s3 x y z)
  have hterm : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiResidualTerm 1 =
      0 + (-1 : ℝ) •
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 T A T B) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 dA T B) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 A dT B) +
          (2 : ℝ) • DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 A T dB) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 A B T T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B dA T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B T dA)) := by
    rfl
  rw [hterm]
  have hevalAdd (x y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      (x + y).eval (I := I) g hEnorm p 0 a b (0, t) =
        x.eval (I := I) g hEnorm p 0 a b (0, t) +
          y.eval (I := I) g hEnorm p 0 a b (0, t) := rfl
  have hevalScale (c : ℝ)
      (x : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      (c • x).eval (I := I) g hEnorm p 0 a b (0, t) =
        c • x.eval (I := I) g hEnorm p 0 a b (0, t) := rfl
  have hT : (T.eval (I := I) g hEnorm p 0 a b (0, t) : E) = 0 :=
    intrAtom_pathT_base_zero (I := I) g hEnorm p a b t
  have hdT : (dT.eval (I := I) g hEnorm p 0 a b (0, t) : E) = 0 := by
    exact congrArg (fun z ↦ (z : E))
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.path_dt_zero
        (I := I) g hEnorm p 0 a b 0 t)
  have hz (k : ℕ)
      (slots : Fin (k + 3) → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm)
      (i : Fin (k + 3))
      (hi : (slots i).eval (I := I) g hEnorm p 0 a b (0, t) = 0) :
      (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv k slots).eval
          (I := I) g hEnorm p 0 a b (0, t) = 0 := by
    exact DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvOpN_zero_at
      (I := I) g k _ _ i hi
  have hzeroEval : ((0 : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm).eval (I := I) g hEnorm p 0 a b (0, t)) = 0 := rfl
  simp only [hevalAdd, hevalScale, hzeroEval,
    hz 1 (s4 T A T B) 0 (by exact hT),
    hz 0 (s3 dA T B) 1 (by exact hT),
    hz 0 (s3 A dT B) 1 (by exact hdT),
    hz 0 (s3 A T dB) 1 (by exact hT),
    hz 1 (s4 A B T T) 2 (by exact hT),
    hz 0 (s3 B dA T) 2 (by exact hT),
    hz 0 (s3 B T dA) 1 (by exact hT),
    add_zero, smul_zero]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJet_one_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) :
    intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) = 0 := by
  let f : ℝ → ℝ → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, 0), t)
  let W : ∀ r t : ℝ, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (r, t)
  let C : E := (W 0 1 : E)
  have hcurve (t : ℝ) : f 0 t = p := by
    have hs := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (0 : TangentSpace I p) t
    rw [smul_zero] at hs
    have hzero : Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (0 : TangentSpace I p) 1 = p := by
      with_unfolding_all exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
    dsimp only [f, intrinsicLaunch3]
    simp only [zero_smul, add_zero]
    exact hs.symm.trans hzero
  have hW (t : ℝ) : (W 0 t : E) = t ^ 2 • C := by
    have hs := intrinsicLaunchJet_zero_scale (I := I) g hEnorm p a b 1 0 t
    dsimp only [W, C]
    rw [mul_zero] at hs
    exact hs
  have hpoly (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 • C)
      ((2 * t) • C) t := by
    have h := (hasDerivAt_pow 2 t).smul_const C
    simpa using h
  have hDW (t : ℝ) :
      (Variation.Covariant.TwoParameterFields.covSnd (I := I) g f W 0 t : E) = (2 * t) • C := by
    have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := t)
      (fun s : ℝ => W 0 s)
      (fun s : ℝ => (show TangentSpace I p from s ^ 2 • C))
      (Filter.Eventually.of_forall hcurve)
      (Filter.Eventually.of_forall hW)
    have hconst := Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
      (fun s : ℝ => (show TangentSpace I p from s ^ 2 • C)) t
      (hpoly t).differentiableAt
    have hcongrE := congrArg (fun z ↦ (z : E)) hcongr
    have hconstE := congrArg (fun z ↦ (z : E)) hconst
    change (covDerivAlong (I := I) g (fun s : ℝ => f 0 s)
      (fun s : ℝ => W 0 s) t : E) = _
    exact hcongrE.trans (hconstE.trans (hpoly t).deriv)
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ => (2 * s) • C)
      ((2 : ℝ) • C) t := by
    simpa only [id_eq, one_mul, mul_comm] using
      (((hasDerivAt_id t).const_mul 2).smul_const C)
  have hDDW (t : ℝ) :
      (Variation.Covariant.TwoParameterFields.covSnd2 (I := I) g f W 0 t : E) = (2 : ℝ) • C := by
    have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := t)
      (fun s : ℝ => Variation.Covariant.TwoParameterFields.covSnd (I := I) g f W 0 s)
      (fun s : ℝ => (show TangentSpace I p from (2 * s) • C))
      (Filter.Eventually.of_forall hcurve)
      (Filter.Eventually.of_forall hDW)
    have hconst := Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
      (fun s : ℝ => (show TangentSpace I p from (2 * s) • C)) t
      (hlin t).differentiableAt
    have hcongrE := congrArg (fun z ↦ (z : E)) hcongr
    have hconstE := congrArg (fun z ↦ (z : E)) hconst
    change (covDerivAlong (I := I) g (fun s : ℝ => f 0 s)
      (fun s : ℝ => Variation.Covariant.TwoParameterFields.covSnd (I := I) g f W 0 s) t : E) = _
    exact hcongrE.trans (hconstE.trans (hlin t).deriv)
  have hT : Variation.Covariant.TwoParameterFields.varSnd (I := I) f 0 1 = 0 := by
    change DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT.eval
      (I := I) g hEnorm p 0 a b (0, 1) = 0
    exact intrAtom_pathT_base_zero (I := I) g hEnorm p a b 1
  have hcurv : Variation.Covariant.TwoParameterFields.jacobianCurv (I := I) g f W 0 1 = 0 := by
    unfold Variation.Covariant.TwoParameterFields.jacobianCurv Variation.Covariant.TwoParameterFields.curvAlong
    change
      (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
        (f 0 1)) (W 0 1) (Variation.Covariant.TwoParameterFields.varSnd (I := I) f 0 1)
          (Variation.Covariant.TwoParameterFields.varSnd (I := I) f 0 1) = 0
    rw [hT]
    exact map_zero _
  have hres := intrJetResidual_one_zero (I := I) g hEnorm p a b 1
  change Variation.Covariant.TwoParameterFields.covSnd2 (I := I) g f W 0 1 +
      Variation.Covariant.TwoParameterFields.jacobianCurv (I := I) g f W 0 1 = 0 at hres
  have hD2zero : Variation.Covariant.TwoParameterFields.covSnd2 (I := I) g f W 0 1 = 0 := by
    rw [hcurv] at hres
    exact (add_eq_zero_iff_eq_neg.mp hres).trans neg_zero
  have hD2zeroRaw := congrArg (fun z ↦ (z : E)) hD2zero
  have hzP : ((0 : TangentSpace I (f 0 1)) : E) = (0 : E) := by rfl
  have hD2zeroE : (Variation.Covariant.TwoParameterFields.covSnd2 (I := I) g f W 0 1 : E) = (0 : E) :=
    hD2zeroRaw.trans hzP
  have htwoC : (2 : ℝ) • C = 0 := (hDDW 1).symm.trans hD2zeroE
  have hC : C = 0 := by
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp htwoC).resolve_left htwo
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (f 0 1)).injective
  change C = ((0 : TangentSpace I (f 0 1)) : E)
  exact hC.trans hzP.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrAtom_bTime_zero_base
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (t : ℝ) :
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 0).eval
        (I := I) g hEnorm p 0 a b (0, t) =
      (show TangentSpace I p from b) := by
  let f : ℝ → ℝ → M := fun r s =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, 0), s)
  let J : ∀ s : ℝ, TangentSpace I (f 0 s) := fun s =>
    intrinsicLaunchJ (I := I) g hEnorm p 0 a b (0, s)
  have hcurve (s : ℝ) : f 0 s = p := by
    have hs := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (0 : TangentSpace I p) s
    rw [smul_zero] at hs
    have hzero : Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (0 : TangentSpace I p) 1 = p := by
      with_unfolding_all exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
    dsimp only [f, intrinsicLaunch3]
    simp only [zero_smul, add_zero]
    exact hs.symm.trans hzero
  have hJ (s : ℝ) : (J s : E) = s • b :=
    intrinsicLaunchJ_base_zero (I := I) g hEnorm p a b s
  have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := t) J
    (fun s : ℝ => (show TangentSpace I p from s • b))
    (Filter.Eventually.of_forall hcurve)
    (Filter.Eventually.of_forall hJ)
  have hline : HasDerivAt (fun s : ℝ => s • b) b t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const b
  have hconst := Connection.ParallelTransport.Derivative.covDerivAlong_const (I := I) g p
    (fun s : ℝ => (show TangentSpace I p from s • b)) t
    hline.differentiableAt
  have hcongrE := congrArg (fun z ↦ (z : E)) hcongr
  have hconstE := congrArg (fun z ↦ (z : E)) hconst
  change covDerivAlong (I := I) g (fun s : ℝ => f 0 s) J t = _
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
  change (covDerivAlong (I := I) g (fun s : ℝ => f 0 s) J t : E) = b
  exact hcongrE.trans (hconstE.trans hline.deriv)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrAtom_bTime_one_base_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) (t : ℝ) :
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 1).eval
        (I := I) g hEnorm p 0 a b (0, t) = 0 := by
  let f : ℝ → ℝ → M := fun r s =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, 0), s)
  let W : ∀ s : ℝ, TangentSpace I (f 0 s) := fun s =>
    intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, s)
  have hcurve (s : ℝ) : f 0 s = p := by
    have hs := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (0 : TangentSpace I p) s
    rw [smul_zero] at hs
    have hzero : Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (0 : TangentSpace I p) 1 = p := by
      with_unfolding_all exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
    dsimp only [f, intrinsicLaunch3]
    simp only [zero_smul, add_zero]
    exact hs.symm.trans hzero
  have hW (s : ℝ) : W s = 0 := by
    have hs := intrinsicLaunchJet_zero_scale (I := I) g hEnorm p a b 1 0 s
    rw [mul_zero] at hs
    have hone := intrinsicLaunchJet_one_zero (I := I) g hEnorm p a b
    dsimp only [W]
    rw [hs, hone, smul_zero]
    rfl
  have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := t) W
    (fun _ : ℝ => (0 : TangentSpace I p))
    (Filter.Eventually.of_forall hcurve)
    (Filter.Eventually.of_forall (fun s => congrArg (fun z => (z : E)) (hW s)))
  have hzero := Connection.ParallelTransport.Derivative.covDerivAlong_zero (I := I) g (fun _ : ℝ => p) t
  change covDerivAlong (I := I) g (fun s : ℝ => f 0 s) W t = 0
  exact hcongr.trans hzero

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJet_one_swap_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) :
    intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) =
      intrinsicLaunchJet (I := I) g hEnorm p 0 b a 1 (0, 1) := by
  let f : ℝ → ℝ → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, 0), t)
  let V : ∀ r t : ℝ, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p 0 a b (r, t)
  let f' : ℝ → ℝ → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 b a ((r, 0), t)
  let V' : ∀ r t : ℝ, TangentSpace I (f' r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p 0 b a (r, t)
  have hcomm := intrinsicLaunch_commute (I := I) g hEnorm p 0 a b 1
  dsimp only at hcomm
  have hcurve : (fun s : ℝ =>
      intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, s), 1)) =
      (fun s : ℝ => f' s 1) := by
    funext s
    simp [f', intrinsicLaunch3]
  have hfield : ∀ s : ℝ,
      (mfderiv (modelWithCornersSelf ℝ ℝ) I
          (fun r : ℝ => intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, s), 1))
          0 1 : E) = (V' s 1 : E) := by
    intro s
    have hfun :
        (fun r : ℝ => intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, s), 1)) =
        (fun r : ℝ => intrinsicLaunch3 (I := I) g hEnorm p 0 b a ((s, r), 1)) := by
      funext r
      simp [intrinsicLaunch3, add_comm]
    rw [hfun]
    exact congrArg (fun z => (z : E))
      (intrinsicLaunchJ_eq (I := I) g hEnorm p 0 b a (s, 1)).symm
  have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := (0 : ℝ))
    (fun s : ℝ => mfderiv (modelWithCornersSelf ℝ ℝ) I
      (fun r : ℝ => intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((r, s), 1)) 0 1)
    (fun s : ℝ => V' s 1)
    (Filter.Eventually.of_forall (fun s => congrFun hcurve s))
    (Filter.Eventually.of_forall hfield)
  change covFst (I := I) g f V 0 1 = covFst (I := I) g f' V' 0 1
  simp only [f, V, f', V', covFst, intrinsicLaunchJ_eq]
  exact hcomm.trans (by simpa only [f', V', intrinsicLaunchJ_eq] using hcongr)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJet_one_diag_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a : E) :
    intrinsicLaunchJet (I := I) g hEnorm p 0 a a 1 (0, 1) = 0 := by
  let f : ℝ → ℝ → M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p 0 a a ((r, 0), t)
  let V : ∀ r t : ℝ, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p 0 a a (r, t)
  let γ : ℝ → M := Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
    (show TangentSpace I p from a)
  have hfV : ∀ r t, Variation.Covariant.TwoParameterFields.varFst (I := I) f r t = V r t := by
    intro r t
    exact intrinsicLaunchA_self (I := I) g hEnorm p 0 a r t
  have hcurve : (fun r : ℝ => f r 1) = γ := by
    funext r
    simp only [f, intrinsicLaunch3, zero_add, zero_smul, add_zero]
    exact Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (show TangentSpace I p from a) r
  have hfield : ∀ r : ℝ, (V r 1 : E) =
      (Connection.ParallelTransport.curveVelocity (I := I) γ r : E) := by
    intro r
    rw [← hfV r 1]
    unfold Variation.Covariant.TwoParameterFields.varFst Connection.ParallelTransport.curveVelocity
    have hfun : (fun s : ℝ => f s 1) = γ := hcurve
    rw [hfun]
    rfl
  have hcongr := Connection.ParallelTransport.Derivative.covDerivAlong_congr_curve (I := I) g (t := (0 : ℝ))
    (fun r : ℝ => V r 1) (fun r : ℝ => Connection.ParallelTransport.curveVelocity (I := I) γ r)
    (Filter.Eventually.of_forall (fun r => congrFun hcurve r))
    (Filter.Eventually.of_forall hfield)
  have hγsmooth : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I 2 γ 0 :=
    ((Exponential.Intrinsic.Geodesic.intrinsicGeodesic_contMDiffOn_infty (I := I) g hEnorm p
      (show TangentSpace I p from a)).contMDiffAt Filter.univ_mem).of_le
        ENat.LEInfty.out
  have hgeo :
      DifferentialGeometry.Geometry.Geodesic.Equation.HasGeodesicEquationAt
        (I := I) g γ 0 :=
    Exponential.Intrinsic.Geodesic.intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from a) 0
  have hzero := Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
    (I := I) g γ 0 hγsmooth hgeo
  change covFst (I := I) g f V 0 1 = 0
  change covDerivAlong (I := I) g (fun r : ℝ => f r 1)
    (fun r : ℝ => V r 1) 0 = 0
  exact hcongr.trans hzero

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicFrameMetric_radial
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (z w : E) :
    Coordinates.intrinsicFrameMetric (I := I) g hEnorm p z z w = Inner.inner ℝ z w := by
  let hNorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := hEnorm
  change Coordinates.intrinsicFrameMetric (I := I) g hNorm p z z w = _
  rw [intrinsic_metric_jacobi (I := I) g hNorm p z z w,
    Exponential.Variation.intrinsicJacobi_self (I := I) g hNorm p (normalFrame (I := I) g p z),
    intrinsicFrame_apply (I := I) g hNorm p z]
  have h := Exponential.Variation.intrinsicJacobi_perp (I := I) g hNorm p
    (normalFrame (I := I) g p z) (normalFrame (I := I) g p w)
  rw [normalFrame_inner] at h
  with_unfolding_all exact h

private theorem neg_one_smul_add_self_eq_neg_two_smul
    {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (-1 : ℝ) • (v + v) = (-2 : ℝ) • v := by
  rw [← two_smul ℝ v, smul_smul, show (-1 : ℝ) * 2 = (-2 : ℝ) by norm_num]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrJetResidual_two_zero_internal
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M)
    (a b : E) :
    (intrinsicJetResidual (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
      (-2 : ℝ) •
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p)
          (show TangentSpace I p from b)
          (show TangentSpace I p from a)
          (show TangentSpace I p from a) := by
  let R : E := show E from
    (DifferentialGeometry.Geometry.Curvature.riemannOp
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p)
      (show TangentSpace I p from b)
      (show TangentSpace I p from a)
      (show TangentSpace I p from a)
  change (intrinsicJetResidual (I := I) g hEnorm p 0 a b 2 (0, 1) : E) =
    (-2 : ℝ) • R
  let termEval : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm → E :=
    fun x => (x.eval (I := I) g hEnorm p 0 a b (0, 1) : E)
  let atomEval : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom → E :=
    fun x => (x.eval (I := I) g hEnorm p 0 a b (0, 1) : E)
  have hevalAdd (x y : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval (x + y) = termEval x + termEval y := rfl
  have hevalScale (c : ℝ)
      (x : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval (c • x) = c • termEval x := rfl
  have hAtom (x : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom) :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom x) =
        atomEval x := rfl
  have hzeroEvalT : termEval (0 : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) = 0 := rfl
  have htermEval (x : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      ((x.eval (I := I) g hEnorm p 0 a b (0, 1) : E)) = termEval x := rfl
  have hcurvUnfold (k : ℕ)
      (slots : Fin (k + 3) → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv k slots) =
        DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvOpN (I := I) g k
          (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))
          (fun i => termEval (slots i)) := rfl
  let T := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT
  let pathD := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathDt
  let A := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aJet 0)
  let dA := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aTime 0)
  let B := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bJet 0)
  let dB := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 0)
  let s3 (x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      Fin 3 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm :=
    Fin.cons x (Fin.cons y (fun _ ↦ z))
  have hbase : intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1) = p := by
    have hs := Exponential.Intrinsic.Geodesic.intrinsicGeodesic_smul (I := I) g hEnorm p
      (0 : TangentSpace I p) 1
    rw [smul_zero] at hs
    have hzero : Exponential.Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (0 : TangentSpace I p) 1 = p := by
      with_unfolding_all exact Exponential.expMapIntrinsic_zero (I := I) g hEnorm p
    simp only [intrinsicLaunch3, zero_smul, add_zero]
    exact hs.symm.trans hzero
  have hTzero :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0 := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I)
      (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))).injective
    exact intrAtom_pathT_base_zero (I := I) g hEnorm p a b 1
  have hBzero :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bJet 1) = 0 := by
    change intrinsicLaunchJet (I := I) g hEnorm p 0 a b 1 (0, 1) = 0
    exact intrinsicLaunchJet_one_zero (I := I) g hEnorm p a b
  have hPathDzero :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathDt) = 0 :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.path_dt_zero
      (I := I) g hEnorm p 0 a b 0 1
  have hdAonezero :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aTime 1) = 0 := by
    dsimp only [atomEval]
    rw [DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.a_time_eq_self]
    exact intrAtom_bTime_one_base_zero (I := I) g hEnorm p a a 1
  have hBval :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bJet 0) =
        (show TangentSpace I p from b) := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
    change (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 0 (0, 1) : E) = b
    rw [intrinsicLaunchJet_zero]
    simpa only [one_smul] using intrinsicLaunchJ_base_zero (I := I) g hEnorm p a b 1
  have hAval :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aJet 0) =
        (show TangentSpace I p from a) := by
    dsimp only [atomEval]
    rw [DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.a_jet_eq_self]
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
    change (intrinsicLaunchJet (I := I) g hEnorm p 0 a a 0 (0, 1) : E) = a
    rw [intrinsicLaunchJet_zero]
    simpa only [one_smul] using intrinsicLaunchJ_base_zero (I := I) g hEnorm p a a 1
  have hdAval :
      atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aTime 0) =
        (show TangentSpace I p from a) := by
    dsimp only [atomEval]
    rw [DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.a_time_eq_self]
    exact intrAtom_bTime_zero_base (I := I) g hEnorm p a a 1
  have hBtermval : termEval B = (show TangentSpace I p from b) := hBval
  have hdAtermval : termEval dA = (show TangentSpace I p from a) := hdAval
  have hAdA :
      termEval (A) =
        termEval (dA) := by
    exact hAval.trans hdAval.symm
  have hcurv3Eval (x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 x y z)).launchDeriv) =
        termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
          (Fin.cons A (s3 x y z))) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
          (Function.update (s3 x y z) 0 x.launchDeriv)) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
          (Function.update (s3 x y z) 1 y.launchDeriv)) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
          (Function.update (s3 x y z) 2 z.launchDeriv)) + 0))) := by
    rfl
  have hcurv4Eval (w x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
        (Fin.cons w (s3 x y z))).launchDeriv) =
        termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 2
          (Fin.cons A (Fin.cons w (s3 x y z)))) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
          (Function.update (Fin.cons w (s3 x y z)) 0 w.launchDeriv)) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
          (Function.update (Fin.cons w (s3 x y z)) 1 x.launchDeriv)) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
          (Function.update (Fin.cons w (s3 x y z)) 2 y.launchDeriv)) +
        (termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
          (Function.update (Fin.cons w (s3 x y z)) 3 z.launchDeriv)) + 0)))) := by
    rfl
  have hz (k : ℕ)
      (slots : Fin (k + 3) → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm)
      (i : Fin (k + 3))
      (hi : termEval (slots i) = 0) :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv k slots) = 0 := by
    exact DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvOpN_zero_at
      (I := I) g k _ _ i hi
  have hcurvA := hz 0 (s3 A T A) (1 : Fin 3) (by
    change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
    exact hTzero)
  have hdAunfold : dA.launchDeriv =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aTime 1) +
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 A T A) := rfl
  have hdAlaunchZero : termEval (dA.launchDeriv) = 0 := by
    rw [hdAunfold, hevalAdd, hAtom]
    rw [hdAonezero, hcurvA, add_zero]
  have hBlaunchZero : termEval (B.launchDeriv) = 0 := by
    change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bJet 1) = 0
    exact hBzero
  have hAlaunchZero : termEval (A.launchDeriv) = 0 := by
    change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.aJet 1) = 0
    dsimp only [atomEval]
    rw [DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.a_jet_eq_self]
    change intrinsicLaunchJet (I := I) g hEnorm p 0 a a 1 (0, 1) = 0
    exact intrinsicLaunchJet_one_zero (I := I) g hEnorm p a a
  have hPathDlaunchZero : termEval (pathD.launchDeriv) = 0 := by
    rfl
  have hdBlaunchZero : termEval (dB.launchDeriv) = 0 := by
    have htime :
        atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 1) = 0 :=
      intrAtom_bTime_one_base_zero (I := I) g hEnorm p a b 1
    have hcurvAB := hz 0 (s3 A T B) (1 : Fin 3) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero)
    have hdBunfold : dB.launchDeriv =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 1) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 A T B) := rfl
    rw [hdBunfold, hevalAdd, hAtom]
    rw [htime, hcurvAB, add_zero]
  have heqNegZero
      (v : E)
      (hv : v = -v) : v = 0 := by
    have hsum : v + v = 0 := (eq_neg_iff_add_eq_zero.mp hv)
    have htwo : (2 : ℝ) • v = 0 := by
      simpa only [two_smul ℝ] using hsum
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
  have hcurvEval (x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 x y z)) =
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
          (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1)))
          (termEval x) (termEval y) (termEval z) := by
    rw [hcurvUnfold 0 (s3 x y z)]
    have hslots :
        (fun i => termEval (s3 x y z i)) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (M := M)
          (show TangentSpace I (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))
            from termEval x)
          (show TangentSpace I (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))
            from termEval y)
          (show TangentSpace I (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))
            from termEval z) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots]
    convert DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvOpN_zero
      (I := I) g (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))
      (termEval x) (termEval y) (termEval z) using 1
    rfl
  have hcurvRepeated (X Z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 X X Z)) = 0 := by
    rw [hcurvEval]
    exact heqNegZero _ (DifferentialGeometry.Geometry.Curvature.riemannOp_swap
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
      (intrinsicLaunch3 (I := I) g hEnorm p 0 a b ((0, 0), 1))
      (termEval X) (termEval X) (termEval Z))
  have hcurvAdA (Z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 A dA Z)) = 0 := by
    have h := hcurvRepeated dA Z
    rw [hcurvEval] at h
    rw [hcurvEval, hAdA]
    exact h
  have hlast :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 B T dA)).launchDeriv) =
        R := by
    rw [hcurv3Eval]
    simp only [hz 1 (Fin.cons A (s3 B T dA)) (2 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (Function.update (s3 B T dA) 0 B.launchDeriv) (0 : Fin 3) (by
      change termEval (B.launchDeriv) = 0
      exact hBlaunchZero),
      hz 0 (Function.update (s3 B T dA) 2 dA.launchDeriv) (2 : Fin 3) (by
      change termEval (dA.launchDeriv) = 0
      exact hdAlaunchZero),
      zero_add, add_zero]
    have hlastUpdate :
        Function.update (s3 B T dA) 1 T.launchDeriv = s3 B dA dA := by
      funext i
      fin_cases i <;> rfl
    rw [hlastUpdate]
    rw [hcurvEval, hBtermval, hdAtermval, hbase]
  have hpenult :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 B dA T)).launchDeriv) =
        R := by
    rw [hcurv3Eval]
    simp only [hz 1 (Fin.cons A (s3 B dA T)) (3 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (Function.update (s3 B dA T) 0 B.launchDeriv) (0 : Fin 3) (by
      change termEval (B.launchDeriv) = 0
      exact hBlaunchZero),
      hz 0 (Function.update (s3 B dA T) 1 dA.launchDeriv) (1 : Fin 3) (by
      change termEval (dA.launchDeriv) = 0
      exact hdAlaunchZero),
      zero_add]
    have hpenultUpdate :
        Function.update (s3 B dA T) 2 T.launchDeriv = s3 B dA dA := by
      funext i
      fin_cases i <;> rfl
    rw [hpenultUpdate, add_zero]
    rw [hcurvEval, hBtermval, hdAtermval, hbase]
  have hfirstLaunch :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
        (Fin.cons T (s3 A T B))).launchDeriv) = 0 := by
    rw [hcurv4Eval]
    simp only [hz 2 (Fin.cons A (Fin.cons T (s3 A T B))) (1 : Fin 5) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 1 (Function.update (Fin.cons T (s3 A T B)) 0 T.launchDeriv)
      (2 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      hz 1 (Function.update (Fin.cons T (s3 A T B)) 1 A.launchDeriv)
      (0 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      hz 1 (Function.update (Fin.cons T (s3 A T B)) 2 T.launchDeriv)
      (0 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      hz 1 (Function.update (Fin.cons T (s3 A T B)) 3 B.launchDeriv)
      (0 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      add_zero]
  have hfifthLaunch :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
        (Fin.cons A (s3 B T T))).launchDeriv) = 0 := by
    rw [hcurv4Eval]
    simp only [hz 2 (Fin.cons A (Fin.cons A (s3 B T T))) (3 : Fin 5) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 1 (Function.update (Fin.cons A (s3 B T T)) 0 A.launchDeriv)
      (2 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      hz 1 (Function.update (Fin.cons A (s3 B T T)) 1 B.launchDeriv)
      (2 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      hz 1 (Function.update (Fin.cons A (s3 B T T)) 2 T.launchDeriv)
      (3 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      hz 1 (Function.update (Fin.cons A (s3 B T T)) 3 T.launchDeriv)
      (2 : Fin 4) (by
        change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
        exact hTzero),
      add_zero]
  have hsecondLaunch :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 dA T B)).launchDeriv) = 0 := by
    have hmiddle :
        termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
          (Function.update (s3 dA T B) 1 T.launchDeriv)) = 0 := by
      have hmiddleUpdate :
          Function.update (s3 dA T B) 1 T.launchDeriv = s3 dA dA B := by
        funext i
        fin_cases i <;> rfl
      rw [hmiddleUpdate]
      exact hcurvRepeated dA B
    rw [hcurv3Eval]
    simp only [hz 1 (Fin.cons A (s3 dA T B)) (2 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (Function.update (s3 dA T B) 0 dA.launchDeriv) (0 : Fin 3) (by
      change termEval (dA.launchDeriv) = 0
      exact hdAlaunchZero),
      hmiddle,
      hz 0 (Function.update (s3 dA T B) 2 B.launchDeriv) (2 : Fin 3) (by
      change termEval (B.launchDeriv) = 0
      exact hBlaunchZero),
      add_zero]
  have hthirdLaunch :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 A pathD B)).launchDeriv) = 0 := by
    rw [hcurv3Eval]
    simp only [hz 1 (Fin.cons A (s3 A pathD B)) (2 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathDt) = 0
      exact hPathDzero),
      hz 0 (Function.update (s3 A pathD B) 0 A.launchDeriv) (0 : Fin 3) (by
      change termEval (A.launchDeriv) = 0
      exact hAlaunchZero),
      hz 0 (Function.update (s3 A pathD B) 1 pathD.launchDeriv) (1 : Fin 3) (by
      change termEval (pathD.launchDeriv) = 0
      exact hPathDlaunchZero),
      hz 0 (Function.update (s3 A pathD B) 2 B.launchDeriv) (2 : Fin 3) (by
      change termEval (B.launchDeriv) = 0
      exact hBlaunchZero),
      add_zero]
  have hfourthLaunch :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
        (s3 A T dB)).launchDeriv) = 0 := by
    have hmiddle :
        termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
          (Function.update (s3 A T dB) 1 T.launchDeriv)) = 0 := by
      have hmiddleUpdate :
          Function.update (s3 A T dB) 1 T.launchDeriv = s3 A dA dB := by
        funext i
        fin_cases i <;> rfl
      rw [hmiddleUpdate]
      exact hcurvAdA dB
    rw [hcurv3Eval]
    simp only [hz 1 (Fin.cons A (s3 A T dB)) (2 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (Function.update (s3 A T dB) 0 A.launchDeriv) (0 : Fin 3) (by
      change termEval (A.launchDeriv) = 0
      exact hAlaunchZero),
      hmiddle,
      hz 0 (Function.update (s3 A T dB) 2 dB.launchDeriv) (2 : Fin 3) (by
      change termEval (dB.launchDeriv) = 0
      exact hdBlaunchZero),
      add_zero]
  let s4 (w x y z : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm) :
      Fin 4 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm :=
    Fin.cons w (s3 x y z)
  have hcorr0Launch :
      termEval ((DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiCorrectionTerm 0).launchDeriv) =
          R +
          R := by
    have hterm : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiCorrectionTerm 0 =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 T A T B) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 dA T B) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 A pathD B) +
          (2 : ℝ) • DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 A T dB) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 A B T T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B dA T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B T dA) := by
      rfl
    rw [hterm]
    have hlaunchTerm :
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 T A T B) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 dA T B) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 A pathD B) +
          (2 : ℝ) • DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 A T dB) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 A B T T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B dA T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 B T dA)).launchDeriv =
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
            (s4 T A T B)).launchDeriv +
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 dA T B)).launchDeriv +
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 A pathD B)).launchDeriv +
          (2 : ℝ) • (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 A T dB)).launchDeriv +
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1
            (s4 A B T T)).launchDeriv +
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 B dA T)).launchDeriv +
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 B T dA)).launchDeriv := by
      rfl
    rw [hlaunchTerm]
    simp only [hevalAdd, hevalScale, s4, hfirstLaunch, hsecondLaunch, hthirdLaunch, hfourthLaunch,
      hfifthLaunch, hpenult, hlast, smul_zero, zero_add, add_zero]
  let B1 := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bJet 1)
  let dB1 := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.atom
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.bTime 1)
  have hdB1zero : termEval (dB1) = 0 := by
    exact intrAtom_bTime_one_base_zero (I := I) g hEnorm p a b 1
  have hcorr1 :
      termEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiCorrectionTerm 1) = 0 := by
    have hterm : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiCorrectionTerm 1 =
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 T A T B1) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 dA T B1) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 A pathD B1) +
          (2 : ℝ) • DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0
            (s3 A T dB1) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 1 (s4 A B1 T T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B1 dA T) +
          DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.CurvatureJetTerm.curv 0 (s3 B1 T dA) := by
      rfl
    rw [hterm]
    simp only [hevalAdd, hevalScale,
      hz 1 (s4 T A T B1) (0 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (s3 dA T B1) (1 : Fin 3) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (s3 A pathD B1) (1 : Fin 3) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathDt) = 0
      exact hPathDzero),
      hz 0 (s3 A T dB1) (1 : Fin 3) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 1 (s4 A B1 T T) (2 : Fin 4) (by
      change atomEval (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.IntrinsicJacobiJetAtom.pathT) = 0
      exact hTzero),
      hz 0 (s3 B1 dA T) (0 : Fin 3) (by
      change termEval (B1) = 0
      exact hBzero),
      hz 0 (s3 B1 T dA) (0 : Fin 3) (by
      change termEval (B1) = 0
      exact hBzero),
      add_zero, smul_zero]
  have heval := DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsic_jacobi_residual_term_eval
    (I := I) g hEnorm p 0 a b 2
  have hpoint := congrFun (congrFun heval 0) 1
  rw [hpoint]
  have hterm : DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiResidualTerm 2 =
      (0 + (-1 : ℝ) •
          (DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiCorrectionTerm 0).launchDeriv) +
        (-1 : ℝ) • DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Jacobi.intrinsicJacobiCorrectionTerm 1 := by
    rfl
  rw [hterm]
  simp only [htermEval, hevalAdd, hevalScale, hzeroEvalT]
  rw [hcorr0Launch, hcorr1, smul_zero, add_zero, zero_add]
  exact neg_one_smul_add_self_eq_neg_two_smul
    (R)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
theorem intrinsicLaunchJet_two_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) (a b : E) :
    intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) =
      -(1 / 3 : ℝ) •
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p)
          (show TangentSpace I p from b)
          (show TangentSpace I p from a)
          (show TangentSpace I p from a) := by
  let X : E :=
    (intrinsicLaunchJet (I := I) g hEnorm p 0 a b 2 (0, 1) : E)
  let R : E := show E from
    (DifferentialGeometry.Geometry.Curvature.riemannOp
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) p)
      (show TangentSpace I p from b)
      (show TangentSpace I p from a)
      (show TangentSpace I p from a)
  change X = -(1 / 3 : ℝ) • R
  have hsix : (6 : ℝ) • X = (-2 : ℝ) • R :=
    (intrJetResidual_two_zero_eq_six (I := I) g hEnorm p a b).symm.trans
      (intrJetResidual_two_zero_internal (I := I) g hEnorm p a b)
  have hscaled := congrArg (fun v : E => (1 / 6 : ℝ) • v) hsix
  simpa only [smul_smul, one_smul,
    show (1 / 6 : ℝ) * 6 = 1 by norm_num,
    show (1 / 6 : ℝ) * (-2) = -(1 / 3 : ℝ) by norm_num] using hscaled

end DifferentialGeometry.Geometry.Comparison.Volume
