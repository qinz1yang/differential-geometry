module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import DifferentialGeometry.Geometry.Comparison.Toponogov.SquaredDistanceDefectConvexity
public import DifferentialGeometry.Geometry.Comparison.Variation.NoConjugatePoints.MinimizingSegment
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Exponential.Inverse.Radius
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Connection.ParallelTransport

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem prescribed_tail_curve
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (s : ℝ) :
    let z := Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s
    intrinsicGeodesic (I := I) g hEnorm z.proj ((1 - s) • z.snd) =
      fun t => intrinsicGeodesic (I := I) g hEnorm p v ((1 - s) * t + s) := by
  dsimp only
  funext t
  calc
    _ = intrinsicGeodesic (I := I) g hEnorm
        (Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s).proj
        (Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s).snd ((1 - s) * t) :=
      intrinsicGeo_smul_apply (I := I) g hEnorm
        (Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s).proj
        (Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s).snd (1 - s) t
    _ = _ := (congrFun (Exponential.intrinsicGeodesic_continuation (I := I) g hEnorm p v s)
      ((1 - s) * t)).symm

private theorem prescribed_tail_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (s : ℝ) :
    let z := Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s
    ((Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm z.proj ((1 - s) • z.snd) 1).snd : E) =
      (1 - s) • ((Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v 1).snd : E) := by
  dsimp only
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p v
  let eta : ℝ → M := intrinsicGeodesic (I := I) g hEnorm
    (Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s).proj
    ((1 - s) • (Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s).snd)
  have heta : eta = fun t => gamma ((1 - s) * t + s) :=
    prescribed_tail_curve (I := I) g hEnorm p v s
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma ((1 - s) * 1 + s) :=
    (intrinsicGeodesic_contMDiff (I := I) g hEnorm p v).contMDiffAt.mdifferentiableAt
      (by simp)
  have hvel := curveVelocity_comp_affine (I := I) gamma (1 - s) s 1 hdiff
  have htime : (1 - s) * 1 + s = 1 := by ring
  rw [htime] at hvel
  change (curveVelocity (I := I) eta 1 : E) =
    (1 - s) • (curveVelocity (I := I) gamma 1 : E)
  rw [heta]
  exact hvel

theorem smooth_distance_upper_support_of_minimizing_exp
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) (hv : 0 < g.inner p v v)
    (hmin : Real.sqrt (g.inner p v v) =
      (riemannianEDist I p (intrinsicGeodesic (I := I) g hEnorm p v 1)).toReal) :
    let x := intrinsicGeodesic (I := I) g hEnorm p v 1
    ∃ rho : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho x ∧
      rho x = Real.sqrt (g.inner p v v) ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDist I p y).toReal ≤ rho y) ∧
      gradientFun (I := I) g rho x = (Real.sqrt (g.inner p v v))⁻¹ •
        curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p v) 1 := by
  dsimp only
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p v
  let x : M := gamma 1
  let r : ℝ := Real.sqrt (g.inner p v v)
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hexp : expMapIntrinsic (I := I) g hEnorm p v = x := rfl
  have hr_def : r = (riemannianEDist I p x).toReal := hmin
  have hfin : riemannianEDist I p x ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hr_def
    linarith
  let s : ℝ := 1 / 2
  have hs : s ∈ Ioo (0 : ℝ) 1 := by norm_num [s]
  let z := Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm p v s
  let u : TangentSpace I z.proj := (1 - s) • z.snd
  have hnot : ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm z.proj
      (tangentSpaceModelContinuousLinearEquiv (I := I) z.proj u) := by
    with_unfolding_all
      exact Variation.NoConjugatePoints.tail_not_conj_of_min (I := I) g hEnorm v hexp hmin (hr_def ▸ hr) hs
  obtain ⟨B, hsource⟩ := Exponential.Inverse.branch_of_not_conj (I := I) g hEnorm hnot
  have htail : intrinsicGeodesic (I := I) g hEnorm z.proj u =
      fun t => gamma ((1 - s) * t + s) :=
    prescribed_tail_curve (I := I) g hEnorm p v s
  have hexp_tail : expMapIntrinsic (I := I) g hEnorm z.proj u = x := by
    change intrinsicGeodesic (I := I) g hEnorm z.proj u 1 = x
    rw [htail]
    change gamma ((1 - s) * 1 + s) = x
    have htime : (1 - s) * 1 + s = 1 := by ring
    rw [htime]
  have hspeed : g.inner z.proj z.snd z.snd = g.inner p v v := by
    with_unfolding_all exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p v s
  have hunorm : Real.sqrt (g.inner z.proj u u) = (1 - s) * r := by
    dsimp only [u]
    rw [Exponential.sqrt_gInner_smul_self (I := I) g z.proj (sub_nonneg.mpr hs.2.le), hspeed]
  have hu_pos : 0 < g.inner z.proj u u :=
    Real.sqrt_pos.mp (hunorm.symm ▸ mul_pos (sub_pos.mpr hs.2) hr)
  have hleft : riemannianEDist I p z.proj = ENNReal.ofReal (s * r) := by
    change riemannianEDist I p
      (intrinsicGeodesic (I := I) g hEnorm p v s) = ENNReal.ofReal (s * r)
    exact Variation.NoConjugatePoints.minSegment_edist (I := I) g hEnorm v hexp rfl hr_def hfin
      ⟨hs.1.le, hs.2.le⟩
  have hmap : B.hom (tangentSpaceModelContinuousLinearEquiv (I := I) z.proj u) = x :=
    (B.hom_eq hsource).symm.trans hexp_tail
  have hxB : x ∈ B.hom.target := by
    rw [← hmap]
    exact B.hom.map_source hsource
  have hbr : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (Exponential.Inverse.branchRadius (I := I) g B) x := by
    have h := Exponential.Inverse.branchRadius_infAt (I := I) B hsource hu_pos
    rwa [hexp_tail] at h
  let rho : M → ℝ := fun y => s * r + Exponential.Inverse.branchRadius (I := I) g B y
  have hrho : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ rho x := contMDiffAt_const.add hbr
  have hrad : Exponential.Inverse.branchRadius (I := I) g B x = (1 - s) * r := by
    rw [← hexp_tail, Exponential.Inverse.branchRadius_exp (I := I) B hsource]
    exact hunorm
  have hvalue : rho x = r := by
    dsimp only [rho]
    rw [hrad]
    ring
  have hupper : ∀ᶠ y in 𝓝 x, (riemannianEDist I p y).toReal ≤ rho y := by
    filter_upwards [B.hom.open_target.mem_nhds hxB] with y hy
    have hdist : riemannianEDist I p y ≤
        ENNReal.ofReal (s * r) + ENNReal.ofReal (Exponential.Inverse.branchRadius (I := I) g B y) := by
      calc
        _ ≤ riemannianEDist I p z.proj + riemannianEDist I z.proj y :=
          riemannianEDist_triangle
        _ ≤ _ := add_le_add hleft.le (B.edist_le_radius hy)
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist
    have hrad_nonneg : 0 ≤ Exponential.Inverse.branchRadius (I := I) g B y := Real.sqrt_nonneg _
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hs.1.le hr.le),
      ENNReal.toReal_ofReal hrad_nonneg] at hreal
  have hgrad_rho : gradientFun (I := I) g rho x =
      gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) x := by
    dsimp only [rho]
    rw [gradientFun_add (I := I) g mdifferentiableAt_const
      (hbr.mdifferentiableAt (by simp)), gradientFun_const, zero_add]
  have hgrad_br : gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) x =
      ((1 - s) * r)⁻¹ • ((1 - s) • curveVelocity (I := I) gamma 1) := by
    have h := Exponential.Inverse.grad_branchRadius (I := I) B hsource hu_pos
    rw [hexp_tail, hunorm] at h
    have hvel := prescribed_tail_velocity (I := I) g hEnorm p v s
    change (gradientFun (I := I) g (Exponential.Inverse.branchRadius (I := I) g B) x : E) = _ at h ⊢
    change ((Exponential.Intrinsic.intrinsicVelocityLift (I := I) g hEnorm z.proj u 1).snd : E) =
      (1 - s) • (curveVelocity (I := I) gamma 1 : E) at hvel
    rw [hvel] at h
    exact h
  refine ⟨rho, hrho, hvalue, hupper, ?_⟩
  rw [hgrad_rho, hgrad_br, smul_smul]
  have hcoeff : ((1 - s) * r)⁻¹ * (1 - s) = r⁻¹ := by
    field_simp [hr.ne', (sub_pos.mpr hs.2).ne']
  rw [hcoeff]

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Toponogov

open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [BoundarylessManifold I M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)]
    [BoundarylessManifold I M] in
theorem eq_of_riemannianDistance_eq_zero
    (g : SmoothRiemannianMetric I M) {p q : M}
    (hfinite : riemannianEDistOf (I := I) g p q ≠ ⊤)
    (hzero : riemannianDistance (I := I) g p q = 0) : p = q := by
  have hedist : riemannianEDistOf (I := I) g p q = 0 := by
    unfold riemannianDistance at hzero
    rw [ENNReal.toReal_eq_zero_iff] at hzero
    exact hzero.resolve_right hfinite
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  apply Exponential.riemannianEDist_eq_zero_imp_eq (I := I) p q
  simpa only [riemannianEDistOf] using hedist

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem eventually_riemannianDistance_le_abs_sub_of_unitSpeed
    (g : SmoothRiemannianMetric I M) (p : M) {beta : ℝ → M}
    {J : Set ℝ} {r₀ : ℝ} (hJ : Convex ℝ J)
    (hbeta : UnitSpeedGeodesicOn (I := I) g beta J)
    (hr₀ : r₀ ∈ interior J) (hp : p = beta r₀) :
    ∀ᶠ r in 𝓝 r₀,
      riemannianDistance (I := I) g p (beta r) ≤ |r - r₀| := by
  filter_upwards [isOpen_interior.mem_nhds hr₀] with r hr
  rw [hp]
  rcases le_total r₀ r with hle | hle
  · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using
      riemannianDistance_le_sub_of_unitSpeed
        (I := I) g hJ hbeta hr₀ hr hle
  · rw [riemannianDistance_comm (I := I)]
    simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using
      riemannianDistance_le_sub_of_unitSpeed
        (I := I) g hJ hbeta hr hr₀ hle

omit [T2Space (TangentBundle I M)] in
theorem exists_squaredDistanceC2LowerSupport
    (g : SmoothRiemannianMetric I M)
    (hsec : HasNonnegativeSectionalCurvature (I := I) g)
    (p : M) (beta : ℝ → M) (J : Set ℝ) (r₀ : ℝ)
    (hJconvex : Convex ℝ J) (hr₀ : r₀ ∈ interior J)
    (hbeta : UnitSpeedGeodesicOn (I := I) g beta J)
    (hfinite : riemannianEDistOf (I := I) g p (beta r₀) ≠ ⊤)
    (hconnector : 0 < riemannianDistance (I := I) g p (beta r₀) →
      Nonempty (RealizedMinimizingConnector (I := I) g p (beta r₀))) :
    ∃ C : C2LowerSupportAt
        (squaredRiemannianDistanceDefect (I := I) g p beta) J r₀,
      (riemannianDistance (I := I) g p (beta r₀) = 0 →
        deriv C.support r₀ = 2 * r₀ ∧
          deriv (deriv C.support) r₀ = 0) ∧
      (0 < riemannianDistance (I := I) g p (beta r₀) →
        ∃ c : RealizedMinimizingConnector (I := I) g p (beta r₀),
          c.length = riemannianDistance (I := I) g p (beta r₀) ∧
          ∃ gamma : SmoothGeodesicRepresentative (I := I) c,
            deriv C.support r₀ =
              2 * r₀ - 2 * c.length * g.inner (gamma.curve c.length)
                (mfderiv 𝓘(ℝ, ℝ) I gamma.curve c.length (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta r₀ (1 : ℝ))) := by
  let L := riemannianDistance (I := I) g p (beta r₀)
  have hLnonneg : 0 ≤ L := riemannianDistance_nonneg (I := I) g p (beta r₀)
  rcases hLnonneg.eq_or_lt with hzero | hpositive
  · have hzero' : riemannianDistance (I := I) g p (beta r₀) = 0 := by
      exact hzero.symm
    have hp : p = beta r₀ :=
      eq_of_riemannianDistance_eq_zero (I := I) g hfinite hzero'
    have hlocal := eventually_riemannianDistance_le_abs_sub_of_unitSpeed
      (I := I) g p hJconvex hbeta hr₀ hp
    obtain ⟨_S, _hfirst, _hsecond, C, hCfirst, hCsecond⟩ :=
      exists_squaredDistanceLowerSupport_of_zero
        (I := I) g p beta J r₀ hr₀ hzero' hlocal
    refine ⟨C, ?_, ?_⟩
    · intro _
      exact ⟨hCfirst, hCsecond⟩
    · intro hpos
      exact (hpos.ne' hzero').elim
  · obtain ⟨c⟩ := hconnector hpositive
    have hcLength : c.length = L := by
      rw [← c.riemannianDistance_eq_length]
    let gamma := Classical.choice c.exists_smoothGeodesicRepresentative
    have hbetaDiff : MDifferentiableAt 𝓘(ℝ, ℝ) I beta r₀ :=
      ((hbeta.smoothOn_interior r₀ hr₀).mdifferentiableWithinAt
        (by norm_num)).mdifferentiableAt (isOpen_interior.mem_nhds hr₀)
    have htarget : gamma.curve c.length = beta r₀ :=
      gamma.toSmoothRepresentative.target
    let v : TangentSpace I (gamma.curve c.length) :=
      (mfderiv 𝓘(ℝ, ℝ) I beta r₀ (1 : ℝ) : E)
    have hv : g.inner (gamma.curve c.length) v v = 1 := by
      rw [htarget]
      exact hbeta.unitSpeed r₀ (interior_subset hr₀)
    have hvel :
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ beta (r₀ + s)) 0 (1 : ℝ) : E) = v := by
      simpa only [v] using mfderiv_shift_zero_apply_one hbetaDiff
    obtain ⟨_S, _hfirst, C, hCfirst⟩ :=
      exists_squaredDistanceLowerSupport_of_positive
        (I := I) g hsec p beta gamma.curve J r₀ c.length hr₀
          (hcLength.symm ▸ hpositive) gamma.smooth gamma.geodesicOn
          (gamma.unitSpeed_Icc (hcLength.symm ▸ hpositive))
          gamma.toSmoothRepresentative.source gamma.toSmoothRepresentative.target
          c.riemannianDistance_eq_length v hv
          (hbeta.geodesicAt_shift r₀ (interior_subset hr₀)) hvel
    refine ⟨C, ?_, ?_⟩
    · intro hzero'
      exact (hpositive.ne' hzero').elim
    · intro _
      refine ⟨c, hcLength, gamma, ?_⟩
      simpa only [v] using hCfirst

end DifferentialGeometry.Toponogov

end

end
end
