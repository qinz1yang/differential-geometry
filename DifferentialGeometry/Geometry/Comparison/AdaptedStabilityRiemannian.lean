module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Comparison.AdaptedCoordinateTransfer
public import DifferentialGeometry.Geometry.Comparison.Busemann.Ray.CalibratedCoray
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Operator.Gradient.Comparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Instances

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem abs_mvfderiv_le_of_lipschitzOn (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {h : ℝ} (hlip : ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ h * dist y z)
    (w : TangentSpace I x) (hw : g.inner x w w = 1) : |mvfderiv (I := I) f x w| ≤ h := by
  let c := intrinsicGeodesic g hEnorm x w
  have hc0 : c 0 = x := intrinsicGeodesic_zero g hEnorm x w
  have hc := intrinsicGeodesic_contMDiff g hEnorm x w
  have hcU : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := by
    have ht := hc.continuous.tendsto 0
    change Tendsto c (𝓝 0) (𝓝 (c 0)) at ht
    rw [hc0] at ht
    exact ht.eventually (hU.mem_nhds hx)
  have hvel : mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) = w :=
    intrinsicGeodesic_mfderiv_zero g hEnorm x w
  by_cases hh : 0 ≤ h
  · have hd := hasDerivAt_comp_mfderiv_along I f c 0
      (by simpa only [hc0] using hf) (hc.contMDiffAt.mdifferentiableAt (by simp))
    change HasDerivAt (fun t => f (c t))
      (mvfderiv (I := I) f (c 0) (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ))) 0 at hd
    rw [hvel, hc0] at hd
    have he := hd.le_of_lip' hh (show ∀ᶠ t in 𝓝 (0 : ℝ),
        ‖f (c t) - f (c 0)‖ ≤ h * ‖t - 0‖ from by
      filter_upwards [hcU] with t ht
      have hdist := (lipschitzWith_one_intrinsicGeodesic g hEnorm x w hw).dist_le_mul t 0
      change dist (c t) (c 0) ≤ ((1 : NNReal) : ℝ) * dist t 0 at hdist
      simp only [NNReal.coe_one, one_mul, hc0] at hdist
      rw [hc0, Real.norm_eq_abs]
      exact (hlip (c t) ht x hx).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hdist) hh))
    simpa only [Real.norm_eq_abs] using he
  · have heq : c =ᶠ[𝓝 (0 : ℝ)] fun _t => x := by
      filter_upwards [hcU] with t ht
      have hb := (abs_nonneg _).trans (hlip (c t) ht x hx)
      have hz : dist (c t) x = 0 := by
        nlinarith [dist_nonneg (x := c t) (y := x)]
      exact dist_eq_zero.mp hz
    have hd0 : mfderiv 𝓘(ℝ, ℝ) I c 0 = 0 := by
      rw [heq.mfderiv_eq]
      simp only [mfderiv_const, ContinuousLinearMap.comp_zero]
    have hw0 : w = 0 := by rw [← hvel, hd0]; rfl
    simp only [hw0, map_zero] at hw
    norm_num at hw

theorem adapted_of_lipschitz_perturbation (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (q : M) {φ ψ Φ : M → ℝ} {γ h ζ : ℝ}
    (hγ : 0 < γ) (hh : 0 ≤ h) (hζ : γ + h ≤ ζ)
    (hφs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ (Metric.ball q 1))
    (hψs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ (Metric.ball q 1))
    (hφq : φ q = 0) (hψq : ψ q = 0)
    (hφlip : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |φ x - φ y| ≤ (1 + γ) * dist x y)
    (hφ1 : ∀ x ∈ Metric.ball q 1, Metric.infDist (φ x) (Ioo (-1 : ℝ) 1) ≤ γ)
    (hφ2 : ∀ t ∈ Ioo (-1 : ℝ) 1, Metric.infDist t (φ '' Metric.ball q 1) ≤ γ)
    (hφtest : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q γ⁻¹, 1 < dist x y →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x y) = y →
      |mvfderiv (I := I) φ x w - (Φ y - Φ x) / dist x y| < γ)
    (hdiff : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |(ψ x - φ x) - (ψ y - φ y)| ≤ h * dist x y) :
    (∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |ψ x - ψ y| ≤ (1 + ζ) * dist x y) ∧
    (∀ x ∈ Metric.ball q 1, Metric.infDist (ψ x) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, Metric.infDist t (ψ '' Metric.ball q 1) ≤ ζ) ∧
    ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q ζ⁻¹, 1 < dist x y →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x y) = y →
      |mvfderiv (I := I) ψ x w - (Φ y - Φ x) / dist x y| < ζ := by
  have hval : ∀ x ∈ Metric.ball q 1, |ψ x - φ x| ≤ h := by
    intro x hx
    have he := hdiff x hx q (Metric.mem_ball_self (by norm_num))
    rw [hψq, hφq, sub_self, sub_zero] at he
    exact he.trans (by nlinarith [show dist x q < 1 from Metric.mem_ball.mp hx])
  obtain ⟨h1, h2⟩ := image_clauses_of_perturbation hζ hh hval hφ1 hφ2
  refine ⟨lipschitz_clause_of_perturbation hζ hφlip hdiff, h1, h2, ?_⟩
  intro x hx y hy hxy w hw hend
  have hxnhds := Metric.isOpen_ball.mem_nhds hx
  have hφd := (hφs.contMDiffAt hxnhds).mdifferentiableAt (by simp)
  have hψd := (hψs.contMDiffAt hxnhds).mdifferentiableAt (by simp)
  have hder := abs_mvfderiv_le_of_lipschitzOn g hEnorm Metric.isOpen_ball hx
    (hψd.sub hφd) hdiff w hw
  have hder' : |mvfderiv (I := I) ψ x w - mvfderiv (I := I) φ x w| ≤ h := by
    simpa only [_root_.mvfderiv_sub hψd hφd, sub_apply] using hder
  exact derivative_clause_of_perturbation hζ
    (hφtest x hx y (ball_inv_subset_of_le q hγ (by linarith) hy) hxy w hw hend) hder'

end Instances

section RiemannianEDistOfAbs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [SigmaCompactSpace M]

theorem abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {L : ℝ} (hlip : ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ L * dist y z) (v : TangentSpace I x) :
    |mvfderiv I f x v| ≤ L * Real.sqrt (g.inner x v v) := by
  let hRB : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hRM : IsRiemannianManifold I M := ⟨fun a b => by
    change edist a b = riemannianEDistOf g a b
    rw [edist_dist, hmetric]⟩
  have hcont : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hEnorm : IsMetricNorm (I := I) g := isMetricNorm_of_riemannianBundle g
  have hunit : ∀ w : TangentSpace I x, g.inner x w w = 1 → |mvfderiv (I := I) f x w| ≤ L :=
    fun w hw => DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn g hEnorm
      hU hx hf hlip w hw
  exact DifferentialGeometry.Geometry.Operator.abs_mvfderiv_le_mul_sqrt_of_unit g hEnorm hunit v

end RiemannianEDistOfAbs

section RiemannianEDistOf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  [SigmaCompactSpace M]

theorem norm_mvfderiv_le_of_lipschitzOn_riemannianEDistOf {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {f : M → W}
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt I 𝓘(ℝ, W) f x)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ y ∈ U, ∀ z ∈ U, ‖f y - f z‖ ≤ L * dist y z)
    (v : TangentSpace I x) :
    ‖mvfderiv I f x v‖ ≤ L * Real.sqrt (g.inner x v v) := by
  set w : W := mvfderiv I f x v with hw
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  set u : W := ‖w‖⁻¹ • w with hu
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let A : W →L[ℝ] ℝ := innerSL ℝ u
  have hA : mvfderiv I (fun y => A (f y)) x v = A w := DifferentialGeometry.Analysis.mvfderiv_clm_comp A hf v
  have hAw : A w = ‖w‖ := by
    change inner ℝ u w = ‖w‖
    rw [hu, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [norm_ne_zero_iff.mpr h0]
  have hlipA : ∀ y ∈ U, ∀ z ∈ U, |A (f y) - A (f z)| ≤ L * dist y z := by
    intro y hy z hz
    rw [← map_sub]
    calc |A (f y - f z)| = |inner ℝ u (f y - f z)| := rfl
      _ ≤ ‖u‖ * ‖f y - f z‖ := abs_real_inner_le_norm _ _
      _ = ‖f y - f z‖ := by rw [hnu, one_mul]
      _ ≤ L * dist y z := hlip y hy z hz
  have hfA : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => A (f y)) x :=
    A.hasFDerivAt.differentiableAt.comp_mdifferentiableAt hf
  have h := abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric hU hx hfA hlipA v
  rw [hA, hAw, abs_norm] at h
  exact h

end RiemannianEDistOf

end DifferentialGeometry.Geometry.Comparison
