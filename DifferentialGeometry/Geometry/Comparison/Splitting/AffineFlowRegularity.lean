module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Geometry.Comparison.Soul.SoulFlow
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem cov_gradient_eq_zero_of_hessian_eq_zero
    (g : SmoothRiemannianMetric I M) {b : M → ℝ}
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) (hH : ∀ p, hessFun (I := I) g b p = 0)
    (p : M) (v : TangentSpace I p) :
    (leviCivitaConnection (I := I) g) (fun x => gradientFun (I := I) g b x) p v = 0 := by
  let w := (leviCivitaConnection (I := I) g) (fun x => gradientFun (I := I) g b x) p v
  have hzero : g.inner p w w = 0 := by
    change g.inner p ((leviCivitaConnection (I := I) g) (fun x => gradFun (I := I) g b x) p v) w = 0
    rw [← hessFun_eq_cov_grad (I := I) g hb p v w, hH p]
    rfl
  by_contra hw
  exact (ne_of_gt (g.pos p w hw)) hzero

end Local

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def affineGradientFlow
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (b : M → ℝ) (p : M) (t : ℝ) : M :=
  intrinsicGeodesic (I := I) g hEnorm p (gradientFun (I := I) g b p) t

@[simp] theorem affineGradientFlow_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (b : M → ℝ) (p : M) : affineGradientFlow (I := I) g hEnorm b p 0 = p :=
  intrinsicGeodesic_zero (I := I) g hEnorm p (gradientFun (I := I) g b p)

theorem hasDerivAt_affineFunction_flow
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (p : M) (t : ℝ) :
    HasDerivAt (fun s => b (affineGradientFlow (I := I) g hEnorm b p s)) 1 t := by
  let c := affineGradientFlow (I := I) g hEnorm b p
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm p (gradientFun (I := I) g b p)
  have hgeo : IsGeodesic (I := I) g c :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm p (gradientFun (I := I) g b p)
  have hbc : ContDiff ℝ ∞ (b ∘ c) := contMDiff_iff_contDiff.mp (hb.comp hc)
  have hsecond (s : ℝ) : deriv (deriv (b ∘ c)) s = 0 := by
    have h := Hessian.deriv2_comp_geo_on (I := I) g isOpen_univ hb.contMDiffOn hc hgeo
      (t := s) (mem_univ (c s))
    change deriv (deriv (b ∘ c)) s = hessFun (I := I) g b (c s)
      (mfderiv 𝓘(ℝ, ℝ) I c s 1) (mfderiv 𝓘(ℝ, ℝ) I c s 1) at h
    simpa only [hH, LinearMap.zero_apply] using h
  have hfirst0 : deriv (b ∘ c) 0 = 1 := by
    have hd := deriv_comp_mfderiv_along I b c 0
      (hb.mdifferentiable (by simp) (c 0)) (hc.mdifferentiable (by simp) 0)
    change deriv (b ∘ c) 0 = mvfderiv (I := I) b (c 0)
      (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) : E) at hd
    have hv : (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) : E) =
        (gradientFun (I := I) g b p : E) :=
      intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p (gradientFun (I := I) g b p)
    have hzero : c 0 = p := affineGradientFlow_zero (I := I) g hEnorm b p
    rw [hv] at hd
    erw [hzero] at hd
    rw [← inner_gradientFun (I := I) g b p, hunit p] at hd
    exact hd
  have hdifferentiable : Differentiable ℝ (deriv (b ∘ c)) :=
    (ContDiff.iterate_deriv 1 hbc).differentiable (by simp)
  have hfirst : deriv (b ∘ c) t = 1 :=
    (is_const_of_deriv_eq_zero hdifferentiable hsecond t 0).trans hfirst0
  have hd := (hbc.differentiable (by simp) t).hasDerivAt
  rw [hfirst] at hd
  exact hd

theorem affineFunction_flow_eq_add
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (p : M) (t : ℝ) :
    b (affineGradientFlow (I := I) g hEnorm b p t) = b p + t := by
  have hd (s : ℝ) :=
    (hasDerivAt_affineFunction_flow (I := I) g hEnorm hb hunit hH p s).sub (hasDerivAt_id s)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => by simpa only [sub_self] using (hd s).deriv) t 0
  change b (affineGradientFlow (I := I) g hEnorm b p t) - t =
    b (affineGradientFlow (I := I) g hEnorm b p 0) - 0 at hconst
  rw [affineGradientFlow_zero, sub_zero] at hconst
  exact sub_eq_iff_eq_add.mp hconst

theorem affineGradientFlow_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (p : M) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (affineGradientFlow (I := I) g hEnorm b p) t 1 =
      gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p t) := by
  let c := affineGradientFlow (I := I) g hEnorm b p
  let v : TangentSpace I (c t) := mfderiv 𝓘(ℝ, ℝ) I c t 1
  let w : TangentSpace I (c t) := gradientFun (I := I) g b (c t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm p (gradientFun (I := I) g b p)
  have hv : g.inner (c t) v v = 1 :=
    (Exponential.intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p (gradientFun (I := I) g b p) t).trans
      (hunit p)
  have hw : g.inner (c t) w w = 1 := hunit (c t)
  have hcross : g.inner (c t) w v = 1 := by
    have hd := deriv_comp_mfderiv_along I b c t
      (hb.mdifferentiable (by simp) (c t)) (hc.mdifferentiable (by simp) t)
    change deriv (fun s => b (c s)) t = mvfderiv (I := I) b (c t) v at hd
    rw [← inner_gradientFun (I := I) g b (c t) v] at hd
    exact hd.symm.trans (hasDerivAt_affineFunction_flow (I := I) g hEnorm hb hunit hH p t).deriv
  have hz : g.inner (c t) (v - w) (v - w) = 0 := by
    simp only [map_sub, sub_apply]
    rw [g.symm (c t) v w, hv, hw, hcross]
    ring
  have heq : v - w = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos (c t) (v - w) hne)) hz
  exact sub_eq_zero.mp heq

theorem affineGradientFlow_isMIntegralCurve
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (p : M) :
    IsMIntegralCurve (I := I) (affineGradientFlow (I := I) g hEnorm b p)
      (fun x => gradientFun (I := I) g b x) := by
  intro t
  have hc := (intrinsicGeodesic_contMDiff (I := I) g hEnorm p
    (gradientFun (I := I) g b p)).mdifferentiable (by simp) t
  have hL : mfderiv 𝓘(ℝ, ℝ) I (affineGradientFlow (I := I) g hEnorm b p) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p t)) := by
    apply ContinuousLinearMap.ext_ring
    change mfderiv 𝓘(ℝ, ℝ) I (affineGradientFlow (I := I) g hEnorm b p) t 1 =
      (1 : ℝ) • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p t)
    rw [one_smul]
    exact affineGradientFlow_velocity (I := I) g hEnorm hb hunit hH p t
  rw [← hL]
  exact hc.hasMFDerivAt

theorem affineGradientFlow_add
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (p : M) (s t : ℝ) :
    affineGradientFlow (I := I) g hEnorm b p (t + s) =
      affineGradientFlow (I := I) g hEnorm b (affineGradientFlow (I := I) g hEnorm b p s) t := by
  have h1 := affineGradientFlow_isMIntegralCurve (I := I) g hEnorm hb hunit hH
    (affineGradientFlow (I := I) g hEnorm b p s)
  have h2 := (affineGradientFlow_isMIntegralCurve (I := I) g hEnorm hb hunit hH p).comp_add s
  have h0 : affineGradientFlow (I := I) g hEnorm b
      (affineGradientFlow (I := I) g hEnorm b p s) 0 =
      (affineGradientFlow (I := I) g hEnorm b p ∘ (· + s)) 0 := by
    simp only [affineGradientFlow_zero, Function.comp_apply, zero_add]
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    ((gradientFun_smooth (I := I) g hb).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) h1 h2 h0
  exact (congrFun heq t).symm

def affineFunctionZeroLevelEquiv
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) :
    ({p : M // b p = 0} × ℝ) ≃ M where
  toFun z := affineGradientFlow (I := I) g hEnorm b z.1.1 z.2
  invFun x := (⟨affineGradientFlow (I := I) g hEnorm b x (-b x), by
    rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, add_neg_cancel]⟩, b x)
  left_inv z := by
    rcases z with ⟨⟨y, hy⟩, t⟩
    apply Prod.ext
    · apply Subtype.ext
      change affineGradientFlow (I := I) g hEnorm b
        (affineGradientFlow (I := I) g hEnorm b y t)
        (-b (affineGradientFlow (I := I) g hEnorm b y t)) = y
      rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, hy, zero_add,
        ← affineGradientFlow_add (I := I) g hEnorm hb hunit hH, neg_add_cancel,
        affineGradientFlow_zero]
    · change b (affineGradientFlow (I := I) g hEnorm b y t) = t
      rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, hy, zero_add]
  right_inv x := by
    change affineGradientFlow (I := I) g hEnorm b
      (affineGradientFlow (I := I) g hEnorm b x (-b x)) (b x) = x
    rw [← affineGradientFlow_add (I := I) g hEnorm hb hunit hH, add_neg_cancel,
      affineGradientFlow_zero]

end DifferentialGeometry.Geometry.Comparison.Splitting

end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry.Geometry.Comparison.Splitting

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem affineFunctionZeroLevel_completeSpace
    {X : Type*} [MetricSpace X] [CompleteSpace X] {b : X → ℝ}
    (hb : Continuous b) : CompleteSpace {p : X // b p = 0} :=
  (isClosed_eq hb continuous_const).isComplete.completeSpace_coe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem affineGradientFlow_contMDiff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun z : ℝ × M => affineGradientFlow (I := I) g hEnorm b z.2 z.1) := by
  let V : Cₛ^∞⟮I; E, TangentSpace I⟯ :=
    ⟨fun x => gradientFun (I := I) g b x, gradientFun_smooth (I := I) g hb⟩
  have hc : ∀ p : M, ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve γ V := by
    intro p
    exact ⟨affineGradientFlow (I := I) g hEnorm b p,
      affineGradientFlow_zero (I := I) g hEnorm b p,
      affineGradientFlow_isMIntegralCurve (I := I) g hEnorm hb hunit hH p⟩
  have heq (p : M) : curveAt V hc p = affineGradientFlow (I := I) g hEnorm b p := by
    apply isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (V.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
      (curveAt_integralCurve V hc p)
      (affineGradientFlow_isMIntegralCurve (I := I) g hEnorm hb hunit hH p)
    rw [curveAt_zero, affineGradientFlow_zero]
  simpa only [heq] using Soul.contMDiff_curveAt_joint V hc

theorem affineGradientFlow_slice_contMDiff
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (t : ℝ) :
    ContMDiff I I ∞ (fun p => affineGradientFlow (I := I) g hEnorm b p t) :=
  (affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).comp
    (contMDiff_const.prodMk contMDiff_id)

def affineGradientFlowDiffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) (t : ℝ) : M ≃ₘ⟮I, I⟯ M where
  toEquiv :=
    { toFun := fun p => affineGradientFlow (I := I) g hEnorm b p t
      invFun := fun p => affineGradientFlow (I := I) g hEnorm b p (-t)
      left_inv := fun p => by
        change affineGradientFlow (I := I) g hEnorm b
          (affineGradientFlow (I := I) g hEnorm b p t) (-t) = p
        rw [← affineGradientFlow_add (I := I) g hEnorm hb hunit hH,
          neg_add_cancel, affineGradientFlow_zero]
      right_inv := fun p => by
        change affineGradientFlow (I := I) g hEnorm b
          (affineGradientFlow (I := I) g hEnorm b p (-t)) t = p
        rw [← affineGradientFlow_add (I := I) g hEnorm hb hunit hH,
          add_neg_cancel, affineGradientFlow_zero] }
  contMDiff_toFun := affineGradientFlow_slice_contMDiff (I := I) g hEnorm hb hunit hH t
  contMDiff_invFun := affineGradientFlow_slice_contMDiff (I := I) g hEnorm hb hunit hH (-t)

def affineFunctionZeroLevelHomeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) :
    ({p : M // b p = 0} × ℝ) ≃ₜ M where
  toEquiv := affineFunctionZeroLevelEquiv (I := I) g hEnorm hb hunit hH
  continuous_toFun :=
    (affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    apply Continuous.prodMk _ hb.continuous
    apply Continuous.subtype_mk
    exact (affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).continuous.comp
      (hb.continuous.neg.prodMk continuous_id)

theorem affineFunctionZeroLevel_connectedSpace [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) :
    ConnectedSpace {p : M // b p = 0} := by
  let e := affineFunctionZeroLevelHomeomorph (I := I) g hEnorm hb hunit hH
  have hsurj : Function.Surjective (fun x : M => (e.symm x).1) := by
    intro y
    refine ⟨e (y, 0), ?_⟩
    change (e.symm (e (y, 0))).1 = y
    rw [e.symm_apply_apply]
  exact hsurj.connectedSpace e.symm.continuous.fst

end DifferentialGeometry.Geometry.Comparison.Splitting

end
