module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Metric.TangentNorm
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

public section

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

namespace Geometry.Operator.Gradient

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem mvfderiv_div_apply {F ρ : M → ℝ} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x) (hne : ρ x ≠ 0) (w : TangentSpace I x) :
    mvfderiv (I := I) (fun y => F y / ρ y) x w =
      (ρ x)⁻¹ * mvfderiv (I := I) F x w - F x * (ρ x ^ 2)⁻¹ * mvfderiv (I := I) ρ x w := by
  have hinv : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => (ρ y)⁻¹) x
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(ρ x ^ 2)⁻¹)).comp
        (mfderiv I 𝓘(ℝ, ℝ) ρ x)) :=
    ((hasDerivAt_inv hne).hasFDerivAt.hasMFDerivAt).comp x hρ.hasMFDerivAt
  have hmul := hF.hasMFDerivAt.mul hinv
  have heq : (fun y => F y / ρ y) = F * fun y => (ρ y)⁻¹ := by
    funext y
    simp only [Pi.mul_apply, div_eq_mul_inv]
  have key : mvfderiv (I := I) (F * fun y => (ρ y)⁻¹) x w =
      F x * (mvfderiv (I := I) ρ x w * (-(ρ x ^ 2)⁻¹)) + (ρ x)⁻¹ * mvfderiv (I := I) F x w := by
    unfold mvfderiv
    rw [hmul.mfderiv]
    rfl
  rw [heq, key]
  ring

end Geometry.Operator.Gradient

namespace Geometry.Operator

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem sqrt_gInner_gradFun_div_sub_le (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F ρ : M → ℝ} {x : M} {ε Λ' K r : ℝ}
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hFgrad : Real.sqrt (g.inner x (gradFun g F x) (gradFun g F x)) ≤ 1 + ε)
    (hρgrad : Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ Λ')
    (hρx : |ρ x - 1| ≤ r) (hr : r ≤ 1 / 2) (hFx : |F x| ≤ K) :
    Real.sqrt (g.inner x (gradFun g (fun y => F y / ρ y) x - gradFun g F x)
      (gradFun g (fun y => F y / ρ y) x - gradFun g F x)) ≤ 2 * r * (1 + ε) + 4 * K * Λ' := by
  set D := gradFun g (fun y => F y / ρ y) x - gradFun g F x with hD
  have hρpos : 1 / 2 ≤ ρ x := by linarith [(abs_le.mp hρx).1]
  have hne : ρ x ≠ 0 := by linarith
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hρx
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hFx
  have hΛ0 : 0 ≤ Λ' := (Real.sqrt_nonneg _).trans hρgrad
  have hε0 : 0 ≤ 1 + ε := (Real.sqrt_nonneg _).trans hFgrad
  have hinv1 : |(ρ x)⁻¹ - 1| ≤ 2 * r := by
    have h1 : |(ρ x)⁻¹ - 1| = |ρ x - 1| / ρ x := by
      rw [show (ρ x)⁻¹ - 1 = -(ρ x - 1) / ρ x by field_simp; ring, abs_div, abs_neg,
        abs_of_pos (by linarith : 0 < ρ x)]
    rw [h1, div_le_iff₀ (by linarith)]
    nlinarith
  have hinv2 : |F x * (ρ x ^ 2)⁻¹| ≤ 4 * K := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (ρ x ^ 2)⁻¹)]
    have h4 : (ρ x ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [abs_nonneg (F x)]
  set C := 2 * r * (1 + ε) + 4 * K * Λ' with hC
  have hkey : ∀ w : TangentSpace I x, |g.inner x D w| ≤ C * Real.sqrt (g.inner x w w) := by
    intro w
    have hDw : g.inner x D w = ((ρ x)⁻¹ - 1) * mvfderiv (I := I) F x w -
        F x * (ρ x ^ 2)⁻¹ * mvfderiv (I := I) ρ x w := by
      have h1 := inner_gradientFun g (fun y => F y / ρ y) x w
      have h2 := inner_gradientFun g F x w
      rw [DifferentialGeometry.Geometry.Operator.Gradient.mvfderiv_div_apply hF hρ hne] at h1
      change g.inner x (gradientFun g (fun y => F y / ρ y) x - gradientFun g F x) w = _
      rw [map_sub, sub_apply, h1, h2]
      ring
    have hFw : |mvfderiv (I := I) F x w| ≤ (1 + ε) * Real.sqrt (g.inner x w w) := by
      rw [← inner_gradientFun]
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x _ w).trans
        (mul_le_mul_of_nonneg_right hFgrad (Real.sqrt_nonneg _))
    have hρw : |mvfderiv (I := I) ρ x w| ≤ Λ' * Real.sqrt (g.inner x w w) := by
      rw [← inner_gradientFun]
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x _ w).trans
        (mul_le_mul_of_nonneg_right hρgrad (Real.sqrt_nonneg _))
    rw [hDw]
    have hs := Real.sqrt_nonneg (g.inner x w w)
    calc |((ρ x)⁻¹ - 1) * mvfderiv (I := I) F x w -
          F x * (ρ x ^ 2)⁻¹ * mvfderiv (I := I) ρ x w|
        ≤ |(ρ x)⁻¹ - 1| * |mvfderiv (I := I) F x w| +
          |F x * (ρ x ^ 2)⁻¹| * |mvfderiv (I := I) ρ x w| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ (2 * r) * ((1 + ε) * Real.sqrt (g.inner x w w)) +
          (4 * K) * (Λ' * Real.sqrt (g.inner x w w)) := by
          gcongr
      _ = C * Real.sqrt (g.inner x w w) := by rw [hC]; ring
  have hDD := (le_abs_self _).trans (hkey D)
  have hnn : 0 ≤ g.inner x D D := by
    rw [← hEnorm.inner_eq x D D]
    exact real_inner_self_nonneg
  have hsq := Real.sq_sqrt hnn
  have hs0 := Real.sqrt_nonneg (g.inner x D D)
  have hC0 : 0 ≤ C := by positivity
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompleteSpace M] in
omit [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem edge_quotient_gradient_error (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {A : Set M} {p y : M} {F ρ : M → ℝ} {Δ ε μ : ℝ} {Λ : ℝ≥0}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hε1 : ε < 1 / 100) (hμ1 : μ < 1 / 100)
    (hFL : LipschitzWith (Real.toNNReal (1 + ε)) F)
    (hval : |F y - infDist y A| ≤ μ * Δ)
    (hFs : MDifferentiableAt I 𝓘(ℝ, ℝ) F y)
    (hρ : LipschitzWith Λ ρ) (hρp : ρ p = 1)
    (hρs : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y) (hlam : 100 * Δ * Λ ≤ 1 / 100)
    (hyp : dist y p ≤ 20 * Δ) (hyA : infDist y A ≤ 21 / 2 * Δ) :
    ‖gradFun g (fun z => F z / ρ z) y - gradFun g F y‖ ≤ 100 * Δ * Λ := by
  have hFg : Real.sqrt (g.inner y (gradFun g F y) (gradFun g F y)) ≤
      (Real.toNNReal (1 + ε) : ℝ) := by
    have h := Operator.Gradient.grad_norm_le_lip_ne (I := I) g (u := F) (L := Real.toNNReal (1 + ε))
      (fun a b => by
        rw [DifferentialGeometry.riemannianEDistOf_eq_riemannianEDist g hEnorm,
          ← IsRiemannianManifold.out (I := I)]
        exact hFL.edist_le_mul a b) hFs
    simpa only using h
  rw [Real.coe_toNNReal _ (by linarith)] at hFg
  have hρg : Real.sqrt (g.inner y (gradFun g ρ y) (gradFun g ρ y)) ≤ (Λ : ℝ) := by
    have h := Operator.Gradient.grad_norm_le_lip_ne (I := I) g (u := ρ) (L := Λ)
      (fun a b => by
        rw [DifferentialGeometry.riemannianEDistOf_eq_riemannianEDist g hEnorm,
          ← IsRiemannianManifold.out (I := I)]
        exact hρ.edist_le_mul a b) hρs
    simpa only using h
  have hρclose : |ρ y - 1| ≤ 20 * Δ * Λ := by
    have hh := hρ.dist_le_mul y p
    rw [Real.dist_eq, hρp] at hh
    nlinarith [mul_nonneg hΔ.le Λ.coe_nonneg]
  have hFb : |F y| ≤ 1061 / 100 * Δ := by
    have hh := abs_le.mp hval
    rw [abs_le]
    constructor <;> nlinarith [infDist_nonneg (x := y) (s := A)]
  have hquot := sqrt_gInner_gradFun_div_sub_le g hEnorm hFs hρs hFg hρg hρclose
    (by nlinarith) hFb
  rw [DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm]
  refine hquot.trans ?_
  have hΔΛ : 0 ≤ Δ * Λ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hε1.le hΔΛ]

end Geometry.Operator

end DifferentialGeometry
