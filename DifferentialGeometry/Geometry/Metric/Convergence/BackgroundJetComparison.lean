module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.WeightedPointwise
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Topology.Homotopy.LoopModel

@[expose] public section


set_option autoImplicit false
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame

def backgroundJetBudget (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (order : ℕ) :
    ℝ :=
  Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) *
      (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order * (order : ℝ)) + 2

def backgroundJetSmallness (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (order : ℕ) :
    ℝ :=
  min (1 / 4) (backgroundJetBudget E' order)⁻¹

def backgroundJetConstant (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (order : ℕ) :
    ℝ :=
  Real.sqrt ((2 : ℝ) ^ (2 + order)) *
    (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order)

section Constants

variable (E' : Type*) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (order : ℕ)

theorem two_le_backgroundJetBudget : (2 : ℝ) ≤ backgroundJetBudget E' order := by
  have hCc : (0 : ℝ) ≤ Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order :=
    Convergence.CovariantDerivative.Norm.metric_covariant_derivative_comparison_constant_nonneg (E := E') 2 order
  have hord : (0 : ℝ) ≤ (order : ℝ) := Nat.cast_nonneg order
  have hprod : (0 : ℝ) ≤ Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) *
      (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order * (order : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
  have heq : backgroundJetBudget E' order =
      Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) *
        (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order * (order : ℝ)) + 2 :=
    rfl
  rw [heq]
  linarith

theorem backgroundJetBudget_pos : 0 < backgroundJetBudget E' order :=
  lt_of_lt_of_le (by norm_num) (two_le_backgroundJetBudget E' order)

theorem backgroundJetSmallness_le_inv :
    backgroundJetSmallness E' order ≤ (backgroundJetBudget E' order)⁻¹ :=
  min_le_right _ _

theorem backgroundJetSmallness_pos : 0 < backgroundJetSmallness E' order :=
  lt_min (by norm_num) (inv_pos.mpr (backgroundJetBudget_pos E' order))

theorem two_le_backgroundJetConstant : (2 : ℝ) ≤ backgroundJetConstant E' order := by
  have hCc : (0 : ℝ) ≤ Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order :=
    Convergence.CovariantDerivative.Norm.metric_covariant_derivative_comparison_constant_nonneg (E := E') 2 order
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 + order) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 + order) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsqrt : (2 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := by
          rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) := Real.sqrt_le_sqrt (by norm_num at h4 ⊢; linarith)
  have heq : backgroundJetConstant E' order =
      Real.sqrt ((2 : ℝ) ^ (2 + order)) *
        (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) := rfl
  rw [heq]
  nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ (2 + order))]

theorem backgroundJetConstant_pos : 0 < backgroundJetConstant E' order :=
  lt_of_lt_of_le (by norm_num) (two_le_backgroundJetConstant E' order)

end Constants
section BackgroundChange

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance backgroundJetC2 : IsManifold J 2 N :=
  IsManifold.of_le (n := ∞) (by decide)

omit [SigmaCompactSpace N] in
theorem tensor02CovDerivNormWith_eq_sqrt_normSq0S_iterCov (g : SmoothRiemannianMetric J N)
    (A : TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2) (a : ℕ) (y : N) :
    tensor02CovDerivNormWith (I := J) a A g g y
      = Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) g y (2 + a) (Convergence.CovariantDerivative.iterCov (I := J) g 2 A a y)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := J) g y
  exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov
    (I := J) A g a (x := y) basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := J) g basis hON)

omit [SigmaCompactSpace N] in
theorem iterCov_metricTensorField_succ_eq_diff (h g₁ : SmoothRiemannianMetric J N) (j : ℕ) :
    Convergence.CovariantDerivative.iterCov (I := J) h 2 (metricTensorField (I := J) g₁) (j + 1)
      = Convergence.CovariantDerivative.iterCov (I := J) h 2
          (metricTensorField (I := J) g₁ - metricTensorField (I := J) h) (j + 1) := by
  have hsplit : metricTensorField (I := J) g₁
      = (metricTensorField (I := J) g₁ - metricTensorField (I := J) h)
        + metricTensorField (I := J) h := by
    rw [sub_add_cancel]
  conv_lhs => rw [hsplit]
  rw [Convergence.CovariantDerivative.iterCov_add, Convergence.CovariantDerivative.iterCov_metric_zero, add_zero]

omit [SigmaCompactSpace N] in
theorem iterCov_metricTensorField_succ_eq_neg_diff (h g₁ : SmoothRiemannianMetric J N) (j : ℕ) :
    Convergence.CovariantDerivative.iterCov (I := J) g₁ 2 (metricTensorField (I := J) h) (j + 1)
      = -Convergence.CovariantDerivative.iterCov (I := J) g₁ 2
          (metricTensorField (I := J) g₁ - metricTensorField (I := J) h) (j + 1) := by
  have hsplit : metricTensorField (I := J) h
      = metricTensorField (I := J) g₁
        - (metricTensorField (I := J) g₁ - metricTensorField (I := J) h) :=
    (sub_sub_cancel _ _).symm
  conv_lhs => rw [hsplit]
  rw [Convergence.CovariantDerivative.iterCov_sub, Convergence.CovariantDerivative.iterCov_metric_zero, zero_sub]

omit [SigmaCompactSpace N] in
theorem tensor02CovDerivNormWith_le_of_metric_close
    (order : ℕ) {α : ℝ} (hα : 0 < α) (hα' : α ≤ backgroundJetSmallness E' order)
    (h g₁ : SmoothRiemannianMetric J N) {U : Set N} (hU : IsOpen U)
    (hequiv : ∀ y ∈ U, ∀ v : TangentSpace J y,
      (1 - α) * h.inner y v v ≤ g₁.inner y v v ∧ g₁.inner y v v ≤ (1 + α) * h.inner y v v)
    (hjets : ∀ j ≤ order, ∀ y ∈ U,
      tensor02CovDerivNormWith (I := J) j
        (metricTensorField (I := J) g₁ - metricTensorField (I := J) h) h h y ≤ α)
    (T : TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2) (a : ℕ) (ha : a ≤ order)
    {y : N} (hy : y ∈ U) :
    tensor02CovDerivNormWith (I := J) a T h h y ≤
      backgroundJetConstant E' order *
        ∑ k ∈ Finset.range (a + 1), tensor02CovDerivNormWith (I := J) k T g₁ g₁ y := by
  classical
  have hCc0 : (0 : ℝ) ≤ Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order :=
    Convergence.CovariantDerivative.Norm.metric_covariant_derivative_comparison_constant_nonneg (E := E') 2 order
  have hord0 : (0 : ℝ) ≤ (order : ℝ) := Nat.cast_nonneg order
  have hα4 : α ≤ 1 / 4 := le_trans hα' (min_le_left _ _)
  have hbud2 : (2 : ℝ) ≤ backgroundJetBudget E' order := two_le_backgroundJetBudget E' order
  have hbud0 : 0 < backgroundJetBudget E' order := backgroundJetBudget_pos E' order
  set ε₂ : ℝ := backgroundJetBudget E' order * α with hε₂def
  have hε₂1 : ε₂ ≤ 1 := by
    have h1 : backgroundJetBudget E' order * α
        ≤ backgroundJetBudget E' order * (backgroundJetBudget E' order)⁻¹ :=
      mul_le_mul_of_nonneg_left
        (le_trans hα' (backgroundJetSmallness_le_inv E' order)) hbud0.le
    rw [mul_inv_cancel₀ hbud0.ne'] at h1
    exact h1
  have hε₂ge : 2 * α ≤ ε₂ := by
    rw [hε₂def]
    exact mul_le_mul_of_nonneg_right hbud2 hα.le
  have hε₂0 : 0 < ε₂ := lt_of_lt_of_le (by linarith only [hα]) hε₂ge
  have hαprod : (0 : ℝ) ≤ α * (1 - 2 * α) := mul_nonneg hα.le (by linarith only [hα4])
  set Δ : TensorField.Coordinates.Field.Tensor0SField (I := J) (M := N) (n := ∞) 2 :=
    metricTensorField (I := J) g₁ - metricTensorField (I := J) h with hΔdef
  have hΔnorm : ∀ x ∈ U, ∀ k, k ≤ order →
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x)) ≤ α := by
    intro x hx k hk
    rw [← tensor02CovDerivNormWith_eq_sqrt_normSq0S_iterCov]
    exact hjets k hk x hx
  have hequivA : ∀ x ∈ U, ∀ v : TangentSpace J x,
      (1 + 2 * α)⁻¹ * h.inner x v v ≤ g₁.inner x v v ∧
        g₁.inner x v v ≤ (1 + 2 * α) * h.inner x v v := by
    intro x hx v
    obtain ⟨hlo, hhi⟩ := hequiv x hx v
    have hnn : 0 ≤ h.inner x v v := metric_inner_self_nonneg h x v
    have hpos : (0 : ℝ) < 1 + 2 * α := by linarith only [hα]
    constructor
    · have hkey : (1 : ℝ) ≤ (1 - α) * (1 + 2 * α) := by nlinarith only [hαprod]
      have hcoef : (1 + 2 * α)⁻¹ ≤ 1 - α := by
        calc (1 + 2 * α)⁻¹ = 1 * (1 + 2 * α)⁻¹ := (one_mul _).symm
          _ ≤ ((1 - α) * (1 + 2 * α)) * (1 + 2 * α)⁻¹ :=
              mul_le_mul_of_nonneg_right hkey (le_of_lt (inv_pos.mpr hpos))
          _ = 1 - α := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      exact le_trans (mul_le_mul_of_nonneg_right hcoef hnn) hlo
    · exact le_trans hhi (mul_le_mul_of_nonneg_right (by linarith only [hα.le]) hnn)
  have hgKA : ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ order →
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + j)
        (Convergence.CovariantDerivative.iterCov (I := J) h 2 (metricTensorField (I := J) g₁) j x)) ≤ 2 * α := by
    intro x hx j hj1 hjp
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hrw : Convergence.CovariantDerivative.iterCov (I := J) h 2 (metricTensorField (I := J) g₁) (j' + 1)
        = Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ (j' + 1) := by
      rw [hΔdef]
      exact iterCov_metricTensorField_succ_eq_diff h g₁ j'
    rw [hrw]
    exact le_trans (hΔnorm x hx (j' + 1) hjp) (by linarith only [hα.le])
  have hstepA := Convergence.CovariantDerivative.Norm.iterated_covariant_derivative_norm_comparison_bound (I := J) (q₂ := 2)
    hU g₁ h Δ order (2 * α) (by linarith only [hα.le])
      (by linarith only [hα4]) hequivA hgKA
  have hgKB : ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ order →
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) g₁ x (2 + j)
        (Convergence.CovariantDerivative.iterCov (I := J) g₁ 2 (metricTensorField (I := J) h) j x)) ≤ ε₂ := by
    intro x hx j hj1 hjp
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hrw : Convergence.CovariantDerivative.iterCov (I := J) g₁ 2 (metricTensorField (I := J) h) (j' + 1)
        = -Convergence.CovariantDerivative.iterCov (I := J) g₁ 2 Δ (j' + 1) := by
      rw [hΔdef]
      exact iterCov_metricTensorField_succ_eq_neg_diff h g₁ j'
    rw [hrw]
    simp only [ContMDiffSection.coe_neg, Pi.neg_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg]
    refine le_trans (hstepA x hx (j' + 1) (Nat.succ_pos _) hjp) ?_
    have hsum : (∑ k ∈ Finset.range (j' + 1),
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x)))
          ≤ (order : ℝ) * α := by
      have hb : ∀ k ∈ Finset.range (j' + 1),
          Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x)) ≤ α := by
        intro k hk
        exact hΔnorm x hx k (by have := Finset.mem_range.mp hk; omega)
      have h1 := Finset.sum_le_card_nsmul (Finset.range (j' + 1)) _ α hb
      rw [Finset.card_range, nsmul_eq_mul] at h1
      refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ hα.le)
      exact_mod_cast (by omega : j' + 1 ≤ order)
    have htop : Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + (j' + 1))
        (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ (j' + 1) x)) ≤ α := hΔnorm x hx (j' + 1) hjp
    have hfac : Real.sqrt ((1 + 2 * α) ^ (2 + (j' + 1)))
        ≤ Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) := by
      refine Real.sqrt_le_sqrt ?_
      calc (1 + 2 * α) ^ (2 + (j' + 1)) ≤ (3 / 2 : ℝ) ^ (2 + (j' + 1)) :=
            pow_le_pow_left₀ (by linarith only [hα.le]) (by linarith only [hα4]) _
        _ ≤ (3 / 2 : ℝ) ^ (2 + order) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfac0 : (0 : ℝ) ≤ Real.sqrt ((1 + 2 * α) ^ (2 + (j' + 1))) := Real.sqrt_nonneg _
    have hsum0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (j' + 1),
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x)) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hbracket : Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + (j' + 1))
          (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ (j' + 1) x)) +
            2 * α * Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
              ∑ k ∈ Finset.range (j' + 1),
                Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x))
          ≤ α * (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
              (order : ℝ)) := by
      have hmul : 2 * α * Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
          (∑ k ∈ Finset.range (j' + 1),
            Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x)))
          ≤ 2 * α * Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
              ((order : ℝ) * α) :=
        mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα.le) hCc0)
      nlinarith only [htop, hmul, mul_nonneg (mul_nonneg hCc0 hord0) hαprod]
    have hbracket0 : (0 : ℝ) ≤ α * (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant
        (E := E') 2 order * (order : ℝ)) :=
      mul_nonneg hα.le (add_nonneg zero_le_one (mul_nonneg hCc0 hord0))
    have hchain : Real.sqrt ((1 + 2 * α) ^ (2 + (j' + 1))) *
          (Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + (j' + 1))
            (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ (j' + 1) x)) +
              2 * α * Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
                ∑ k ∈ Finset.range (j' + 1),
                  Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) h x (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) h 2 Δ k x)))
        ≤ Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) *
            (α * (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
              (order : ℝ))) :=
      le_trans (mul_le_mul_of_nonneg_left hbracket hfac0)
        (mul_le_mul_of_nonneg_right hfac hbracket0)
    refine le_trans hchain ?_
    have hbudeq : backgroundJetBudget E' order =
        Real.sqrt ((3 / 2 : ℝ) ^ (2 + order)) *
          (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order * (order : ℝ))
          + 2 := rfl
    rw [hε₂def, hbudeq]
    rw [mul_comm α (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
      (order : ℝ)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) hα.le
  have hequivB : ∀ x ∈ U, ∀ v : TangentSpace J x,
      (1 + ε₂)⁻¹ * g₁.inner x v v ≤ h.inner x v v ∧
        h.inner x v v ≤ (1 + ε₂) * g₁.inner x v v := by
    intro x hx v
    obtain ⟨hlo, hhi⟩ := hequiv x hx v
    have hnn : 0 ≤ h.inner x v v := metric_inner_self_nonneg h x v
    have hpos : (0 : ℝ) < 1 + ε₂ := by linarith only [hε₂0]
    constructor
    · have hup : g₁.inner x v v ≤ (1 + ε₂) * h.inner x v v :=
        le_trans hhi (mul_le_mul_of_nonneg_right (by linarith only [hα.le, hε₂ge]) hnn)
      have hmul := mul_le_mul_of_nonneg_left hup (le_of_lt (inv_pos.mpr hpos))
      rwa [inv_mul_cancel_left₀ hpos.ne'] at hmul
    · have hstep : 2 * α * (1 - α) ≤ ε₂ * (1 - α) :=
        mul_le_mul_of_nonneg_right hε₂ge (by linarith only [hα4])
      have hcoef : (1 : ℝ) ≤ (1 + ε₂) * (1 - α) :=
        by nlinarith only [hstep, hαprod]
      have h1 : h.inner x v v ≤ ((1 + ε₂) * (1 - α)) * h.inner x v v := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hnn
      have h2 := mul_le_mul_of_nonneg_left hlo hpos.le
      exact h1.trans (by simpa only [mul_assoc] using h2)
  have hstepB := Convergence.CovariantDerivative.Norm.iterated_covariant_derivative_norm_comparison_bound (I := J) (q₂ := 2)
    hU h g₁ T order ε₂ hε₂0.le hε₂1 hequivB hgKB
  have hN0 : ∀ k : ℕ, (0 : ℝ) ≤ tensor02CovDerivNormWith (I := J) k T g₁ g₁ y := by
    intro k
    rw [tensor02CovDerivNormWith_eq_sqrt_normSq0S_iterCov]
    exact Real.sqrt_nonneg _
  have hKeq : backgroundJetConstant E' order =
      Real.sqrt ((2 : ℝ) ^ (2 + order)) *
        (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) := rfl
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · have hz : tensor02CovDerivNormWith (I := J) 0 T h h y
        ≤ Real.sqrt ((1 + ε₂) ^ 2) * tensor02CovDerivNormWith (I := J) 0 T g₁ g₁ y :=
      TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv (I := J) g₁ h y 2
        (le_add_of_nonneg_right hε₂0.le) (hequivB y hy) (T y)
    have hfac : Real.sqrt ((1 + ε₂) ^ 2) ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) := by
      refine Real.sqrt_le_sqrt ?_
      calc (1 + ε₂) ^ 2 ≤ (2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hε₂0]) (by linarith only [hε₂1]) 2
        _ ≤ (2 : ℝ) ^ (2 + order) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsumone : ∑ k ∈ Finset.range (0 + 1),
        tensor02CovDerivNormWith (I := J) k T g₁ g₁ y
          = tensor02CovDerivNormWith (I := J) 0 T g₁ g₁ y := by simp
    rw [hsumone, hKeq]
    refine le_trans hz ?_
    have hs0 := hN0 0
    have hstep1 : Real.sqrt ((1 + ε₂) ^ 2) * tensor02CovDerivNormWith (I := J) 0 T g₁ g₁ y
        ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) *
          tensor02CovDerivNormWith (I := J) 0 T g₁ g₁ y :=
      mul_le_mul_of_nonneg_right hfac hs0
    have hstep2 : Real.sqrt ((2 : ℝ) ^ (2 + order)) *
          tensor02CovDerivNormWith (I := J) 0 T g₁ g₁ y
        ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) *
            (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) *
            tensor02CovDerivNormWith (I := J) 0 T g₁ g₁ y := by
      nlinarith only [mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg ((2 : ℝ) ^ (2 + order))) hCc0) hs0]
    exact hstep1.trans hstep2
  · have hmain := hstepB y hy a hapos ha
    rw [tensor02CovDerivNormWith_eq_sqrt_normSq0S_iterCov]
    refine le_trans hmain ?_
    have hfac : Real.sqrt ((1 + ε₂) ^ (2 + a)) ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) := by
      refine Real.sqrt_le_sqrt ?_
      calc (1 + ε₂) ^ (2 + a) ≤ (2 : ℝ) ^ (2 + a) :=
            pow_le_pow_left₀ (by linarith only [hε₂0]) (by linarith only [hε₂1]) _
        _ ≤ (2 : ℝ) ^ (2 + order) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfac0 : (0 : ℝ) ≤ Real.sqrt ((1 + ε₂) ^ (2 + a)) := Real.sqrt_nonneg _
    have hconv : ∀ k : ℕ,
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := J) g₁ y (2 + k) (Convergence.CovariantDerivative.iterCov (I := J) g₁ 2 T k y))
          = tensor02CovDerivNormWith (I := J) k T g₁ g₁ y :=
      fun k => (tensor02CovDerivNormWith_eq_sqrt_normSq0S_iterCov g₁ T k y).symm
    simp only [hconv]
    have hsplit : ∑ k ∈ Finset.range (a + 1),
          tensor02CovDerivNormWith (I := J) k T g₁ g₁ y
        = (∑ k ∈ Finset.range a, tensor02CovDerivNormWith (I := J) k T g₁ g₁ y)
          + tensor02CovDerivNormWith (I := J) a T g₁ g₁ y :=
      Finset.sum_range_succ _ _
    have hpart0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range a,
        tensor02CovDerivNormWith (I := J) k T g₁ g₁ y :=
      Finset.sum_nonneg fun k _ => hN0 k
    have hbracket :
        tensor02CovDerivNormWith (I := J) a T g₁ g₁ y +
            ε₂ * Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
              ∑ k ∈ Finset.range a, tensor02CovDerivNormWith (I := J) k T g₁ g₁ y
          ≤ (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) *
              ∑ k ∈ Finset.range (a + 1),
                tensor02CovDerivNormWith (I := J) k T g₁ g₁ y := by
      rw [hsplit]
      nlinarith only [hN0 a, hpart0, mul_nonneg hCc0 hpart0,
        mul_nonneg (mul_nonneg hCc0 (sub_nonneg.mpr hε₂1)) hpart0, mul_nonneg hCc0 (hN0 a)]
    have hbracket0 : (0 : ℝ) ≤
        (1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) *
          ∑ k ∈ Finset.range (a + 1),
            tensor02CovDerivNormWith (I := J) k T g₁ g₁ y := by
      have hs0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (a + 1),
          tensor02CovDerivNormWith (I := J) k T g₁ g₁ y :=
        Finset.sum_nonneg fun k _ => hN0 k
      exact mul_nonneg (add_nonneg zero_le_one hCc0) hs0
    calc Real.sqrt ((1 + ε₂) ^ (2 + a)) *
          (tensor02CovDerivNormWith (I := J) a T g₁ g₁ y +
            ε₂ * Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order *
              ∑ k ∈ Finset.range a, tensor02CovDerivNormWith (I := J) k T g₁ g₁ y)
        ≤ Real.sqrt ((1 + ε₂) ^ (2 + a)) *
            ((1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) *
              ∑ k ∈ Finset.range (a + 1),
                tensor02CovDerivNormWith (I := J) k T g₁ g₁ y) :=
          mul_le_mul_of_nonneg_left hbracket hfac0
      _ ≤ Real.sqrt ((2 : ℝ) ^ (2 + order)) *
            ((1 + Convergence.CovariantDerivative.Norm.metricCovariantDerivativeComparisonConstant (E := E') 2 order) *
              ∑ k ∈ Finset.range (a + 1),
                tensor02CovDerivNormWith (I := J) k T g₁ g₁ y) :=
          mul_le_mul_of_nonneg_right hfac hbracket0
      _ = backgroundJetConstant E' order *
            ∑ k ∈ Finset.range (a + 1),
              tensor02CovDerivNormWith (I := J) k T g₁ g₁ y := by
          rw [hKeq, mul_assoc]

end BackgroundChange

theorem _root_.DifferentialGeometry.Geometry.Metric.exists_round_transport_parameters (order : ℕ) (horder : 2 ≤ order) :
    ∃ epsR eps' eps : ℝ,
      0 < epsR ∧ epsR ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order ∧
      0 < eps' ∧ eps' ≤ 1 / 2 ∧ 0 ≤ eps ∧
      Geometry.Metric.backgroundJetConstant DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order * ((order : ℝ) + 1) * eps ≤ eps' - epsR ∧
      order ≤ ⌈epsR⁻¹⌉₊ ∧ ⌈eps'⁻¹⌉₊ ≤ order := by
  have hord : (0 : ℝ) < (order : ℝ) := by exact_mod_cast (by omega : 0 < order)
  have hK : 0 < Geometry.Metric.backgroundJetConstant DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order * ((order : ℝ) + 1) :=
    mul_pos (Geometry.Metric.backgroundJetConstant_pos DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order) (by positivity)
  have hsmall_pos : 0 < Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order / 2 := by
    have := Geometry.Metric.backgroundJetSmallness_pos DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order
    linarith
  have hhalf_inv_pos : 0 < (2 * (order : ℝ))⁻¹ := by positivity
  have h2inv : (2 * (order : ℝ))⁻¹ ≤ (order : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity : (0 : ℝ) < 2 * order) hord).mpr (by linarith)
  have hmin_le : min ((2 * (order : ℝ))⁻¹) (Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order / 2)
      ≤ (order : ℝ)⁻¹ :=
    (min_le_left _ _).trans h2inv
  have hinv_ge : (order : ℝ) ≤ (min ((2 * (order : ℝ))⁻¹)
      (Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order / 2))⁻¹ := by
    have := (inv_le_inv₀ (inv_pos.mpr hord) (lt_min hhalf_inv_pos hsmall_pos)).mpr hmin_le
    rwa [inv_inv] at this
  refine ⟨min ((2 * (order : ℝ))⁻¹) (Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order / 2),
    (order : ℝ)⁻¹,
    ((order : ℝ)⁻¹ - min ((2 * (order : ℝ))⁻¹) (Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order / 2)) /
      (Geometry.Metric.backgroundJetConstant DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order * ((order : ℝ) + 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min hhalf_inv_pos hsmall_pos
  · exact (min_le_right _ _).trans (le_of_lt (by
      have := Geometry.Metric.backgroundJetSmallness_pos DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order
      linarith))
  · exact inv_pos.mpr hord
  · rw [← inv_eq_one_div]
    exact (inv_le_inv₀ hord (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast horder)
  · exact div_nonneg (sub_nonneg.mpr hmin_le) hK.le
  · rw [mul_div_cancel₀ _ hK.ne']
  · calc order = ⌈(order : ℝ)⌉₊ := (Nat.ceil_natCast order).symm
      _ ≤ ⌈(min ((2 * (order : ℝ))⁻¹)
            (Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order / 2))⁻¹⌉₊ := Nat.ceil_mono hinv_ge
  · rw [inv_inv, Nat.ceil_natCast]

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

open Filter Set
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Coordinates.Frame

section WeightedPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [SigmaCompactSpace M] in
theorem eventually_strict_weighted_error_norm_on_scaled_ball_of_uniform_perturbation
    (g : ℝ → SmoothRiemannianMetric I M)
    (A B : ℝ → TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (A' : ℕ → ℝ → TensorField.Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (p : M) (R : ℝ) {K : Set M} (hK : IsCompact K)
    {J L : Set ℝ}
    (hregular : ∀ y ∈ K, ∃ V : Set E, IsOpen V ∧ extChartAt I y y ∈ V ∧
      V ⊆ (extChartAt I y).target ∧
      (∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun z : ℝ × E => Coordinates.chartGramOnE (I := I) (g z.1) y i j z.2) (L ×ˢ V)) ∧
      (∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun z : ℝ × E => A z.1 ((extChartAt I y).symm z.2)
          (fun j => chartBasisVecFiber (I := I) y (slots j) ((extChartAt I y).symm z.2)))
          (J ×ˢ V)) ∧
      (∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun z : ℝ × E => B z.1 ((extChartAt I y).symm z.2)
          (fun j => chartBasisVecFiber (I := I) y (slots j) ((extChartAt I y).symm z.2)))
          (L ×ˢ V)))
    (hperturb : ∀ y ∈ K, ∃ V : Set E, IsOpen V ∧ extChartAt I y y ∈ V ∧
      V ⊆ (extChartAt I y).target ∧ ∀ slots : Fin 2 → Fin (Module.finrank ℝ E),
      ∀ Q : Set E, IsCompact Q → Q ⊆ V → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ τ ∈ J, ∀ z ∈ Q,
        ‖iteratedFDeriv ℝ r (fun w => (A' n τ - A τ) ((extChartAt I y).symm w)
          (fun j => chartBasisVecFiber (I := I) y (slots j) ((extChartAt I y).symm w))) z‖ ≤ ε)
    (center : ℕ → M) (hcenter : Tendsto center atTop (𝓝 p))
    (t Q c alpha beta : ℕ → ℝ) {t₀ Q₀ c₀ alpha₀ beta₀ : ℝ}
    (hQ₀ : 0 < Q₀) (hc : ∀ n, 0 < c n) (hc₀ : 0 < c₀)
    (htlim : Tendsto t atTop (𝓝 t₀)) (hQlim : Tendsto Q atTop (𝓝 Q₀))
    (hclim : Tendsto c atTop (𝓝 c₀)) (halim : Tendsto alpha atTop (𝓝 alpha₀))
    (hblim : Tendsto beta atTop (𝓝 beta₀))
    {lo hi eps : ℝ} (order : ℕ)
    (hcontain : ∀ n, riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R ⊆ K)
    (hsource : ∀ n s, s ∈ Icc lo hi → t n + s / Q n ∈ J)
    (hmodel : ∀ n s, s ∈ Icc lo hi → s / c n ∈ L)
    (hsource₀ : ∀ s ∈ Icc lo hi, t₀ + s / Q₀ ∈ J)
    (hmodel₀ : ∀ s ∈ Icc lo hi, s / c₀ ∈ L)
    (hstrict : ∀ s ∈ Icc lo hi,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric c₀ hc₀ (g 0)) p R,
        tensor02CovDerivNormWith (I := I) order
          (alpha₀ • A (t₀ + s / Q₀) - beta₀ • B (s / c₀))
          (scaleMetric c₀ hc₀ (g (s / c₀))) (scaleMetric c₀ hc₀ (g (s / c₀))) y < eps) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc lo hi,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R,
        tensor02CovDerivNormWith (I := I) order
          (alpha n • A' n (t n + s / Q n) - beta n • B (s / c n))
          (scaleMetric (c n) (hc n) (g (s / c n)))
          (scaleMetric (c n) (hc n) (g (s / c n))) y < eps := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let f (n : ℕ) (s : ℝ) (y : M) := tensor02CovDerivNormWith (I := I) order
    (alpha n • A' n (t n + s / Q n) - beta n • B (s / c n))
    (scaleMetric (c n) (hc n) (g (s / c n))) (scaleMetric (c n) (hc n) (g (s / c n))) y
  change ∀ᶠ n in atTop, ∀ s ∈ Icc lo hi,
    ∀ y ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R, f n s y < eps
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬ (∀ s ∈ Icc lo hi,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R,
        f n s y < eps) := by
    simpa only [Filter.Frequently, not_not] using hnot
  obtain ⟨ns, hns, hbad⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hbad' (n : ℕ) : ∃ s ∈ Icc lo hi,
      ∃ y ∈ riemannianClosedBallOf (scaleMetric (c (ns n)) (hc (ns n)) (g 0)) (center (ns n)) R,
        eps ≤ f (ns n) s y := by
    have hh := hbad n
    push Not at hh
    exact hh
  choose s hs y hy hbadnorm using hbad'
  obtain ⟨w, hw, phi, hphi, hwlim⟩ := (isCompact_Icc.prod hK).tendsto_subseq
    (x := fun n => (s n, y n)) (fun n => ⟨hs n, hcontain (ns n) (hy n)⟩)
  let pick := ns ∘ phi
  have hpick : Tendsto pick atTop atTop := hns.comp hphi.tendsto_atTop
  have hslim : Tendsto (fun n => s (phi n)) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hwlim
  have hylim : Tendsto (fun n => y (phi n)) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hwlim
  have hwball := DifferentialGeometry.Geometry.Metric.mem_riemannianClosedBallOf_scaleMetric_of_tendsto (g 0) (fun n => center (pick n))
    (fun n => y (phi n)) (hcenter.comp hpick) hylim (fun n => c (pick n))
    (fun n => hc (pick n)) hc₀ (hclim.comp hpick) R (fun n => hy (phi n))
  obtain ⟨V, hV, hwV, hVt, hgram, hA, hB⟩ := hregular w.2 hw.2
  obtain ⟨V', hV', hwV', _hV't, hunif⟩ := hperturb w.2 hw.2
  have hsourcelim : Tendsto (fun n => t (pick n) + s (phi n) / Q (pick n)) atTop
      (𝓝 (t₀ + w.1 / Q₀)) := (htlim.comp hpick).add (hslim.div (hQlim.comp hpick) hQ₀.ne')
  have hmodellim : Tendsto (fun n => s (phi n) / c (pick n)) atTop (𝓝 (w.1 / c₀)) :=
    hslim.div (hclim.comp hpick) hc₀.ne'
  have hnorm := weighted_error_covariant_norm_tendsto_at_point_of_uniform_perturbation
    g A B A' w.2 (hV.inter hV') ⟨hwV, hwV'⟩ (inter_subset_left.trans hVt)
    (fun i j => (hgram i j).mono (prod_mono Subset.rfl inter_subset_left))
    (fun slots => (hA slots).mono (prod_mono Subset.rfl inter_subset_left))
    (fun slots => (hB slots).mono (prod_mono Subset.rfl inter_subset_left))
    (fun slots Q' hQ' hQ'V r ε hε =>
      hunif slots Q' hQ' (hQ'V.trans inter_subset_right) r ε hε)
    pick hpick (fun n => t (pick n) + s (phi n) / Q (pick n))
    (fun n => s (phi n) / c (pick n))
    (fun n => hsource (pick n) (s (phi n)) (hs (phi n)))
    (fun n => hmodel (pick n) (s (phi n)) (hs (phi n)))
    (hsource₀ w.1 hw.1) (hmodel₀ w.1 hw.1) hsourcelim hmodellim
    (fun n => c (pick n)) (fun n => alpha (pick n)) (fun n => beta (pick n))
    (fun n => hc (pick n)) hc₀ (hclim.comp hpick) (halim.comp hpick) (hblim.comp hpick)
    (fun n => y (phi n)) hylim order
  have hge := ge_of_tendsto hnorm (Filter.Eventually.of_forall (fun n => hbadnorm (phi n)))
  exact (not_le_of_gt (hstrict w.1 hw.1 w.2 hwball)) hge


end WeightedPerturbation

end DifferentialGeometry.Geometry.Metric
