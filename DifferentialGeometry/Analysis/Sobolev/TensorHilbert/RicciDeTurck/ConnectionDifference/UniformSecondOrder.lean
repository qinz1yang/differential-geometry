module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.UniformFirstDerivative
public import DifferentialGeometry.Geometry.Metric.Volume.UniformComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Metric.Volume
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def connectionDifferenceH2NormBound
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) : ℝ :=
  let R₁ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.revJetOneC (E := E) Λ
  let R₂ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.revJetTwoC (E := E) Λ
  let R₃ := Parabolic.DeTurckRicci.RHS.revJetThreeC (E := E) Λ
  let A₀ := 3 / 2 * Λ ^ 3 * R₁
  let A₁ := 3 / 2 * Λ ^ 4 * (R₂ + Λ * R₁ ^ 2)
  let A₂ :=
    3 / 2 * Λ ^ 5 * R₃ +
      9 / 2 * Λ ^ 6 * R₁ * R₂ +
      3 * Λ ^ 7 * R₁ ^ 3
  Real.sqrt
    (((3 : ℝ) ^ 3 * A₀ ^ 2 + (3 : ℝ) ^ 4 * A₁ ^ 2 +
        (3 : ℝ) ^ 5 * A₂ ^ 2) *
      (volCompareC (E := E) Λ *
        ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal))

noncomputable def connFixGridC (Λ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then Parabolic.DeTurckRicci.RHS.connectionDifferenceZeroSqC (E := E) Λ
  else if j = 1 then Parabolic.DeTurckRicci.RHS.connectionDifferenceOneSqC (E := E) Λ
  else Parabolic.DeTurckRicci.RHS.connectionDifferenceTwoC (E := E) Λ

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma connFixGridC_nonneg (Λ : ℝ) (j : ℕ) :
    0 ≤ connFixGridC (E := E) Λ j := by
  unfold connFixGridC
  split
  · unfold Parabolic.DeTurckRicci.RHS.connectionDifferenceZeroSqC
    positivity
  · split
    · unfold Parabolic.DeTurckRicci.RHS.connectionDifferenceOneSqC
      positivity
    · unfold Parabolic.DeTurckRicci.RHS.connectionDifferenceTwoC
      positivity

omit [SigmaCompactSpace M] in
theorem exists_uniform_connectionDifferenceSection_iteratedCovGrad_fiberNormSq_bound
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ F : ℕ → ℝ, (∀ j, 0 ≤ F j) ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        ∀ j, j < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤
            F j := by
  refine ⟨connFixGridC (E := E) Λ, connFixGridC_nonneg (E := E) Λ, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3 j hj x
  have hcomp : ∀ (y : M) (v : TangentSpace I y),
      Λ⁻¹ * gBase.inner y v v ≤ g₀.inner y v v ∧
        g₀.inner y v v ≤ Λ * gBase.inner y v v :=
    fun y v => hEq.2 y (Set.mem_univ y) v
  by_cases hj0 : j = 0
  · subst j
    simpa [connFixGridC] using
      (Parabolic.DeTurckRicci.RHS.uniformConnectionDifferenceZero (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 x)
  by_cases hj1 : j = 1
  · subst j
    simpa [connFixGridC] using
      (Parabolic.DeTurckRicci.RHS.uniformConnectionDifferenceOne (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 x)
  have hj2 : j = 2 := by omega
  subst j
  simpa [connFixGridC] using
    (Parabolic.DeTurckRicci.RHS.uniformConnectionDifferenceTwo (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2 hjet3 x)

theorem exists_uniform_connectionDifferenceSection_jet_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2) ≤ F ^ 2 := by
  classical
  let R₁ : ℝ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.revJetOneC (E := E) Λ
  let R₂ : ℝ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.revJetTwoC (E := E) Λ
  let R₃ : ℝ := Parabolic.DeTurckRicci.RHS.revJetThreeC (E := E) Λ
  let A₀ : ℝ := 3 / 2 * Λ ^ 3 * R₁
  let A₁ : ℝ := 3 / 2 * Λ ^ 4 * (R₂ + Λ * R₁ ^ 2)
  let A₂ : ℝ :=
    3 / 2 * Λ ^ 5 * R₃ +
      9 / 2 * Λ ^ 6 * R₁ * R₂ +
      3 * Λ ^ 7 * R₁ ^ 3
  let C₀ : ℝ := (3 : ℝ) ^ 3 * A₀ ^ 2
  let C₁ : ℝ := (3 : ℝ) ^ 4 * A₁ ^ 2
  let C₂ : ℝ := (3 : ℝ) ^ 5 * A₂ ^ 2
  let V : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    positivity
  have hV : 0 ≤ V := by
    dsimp [V, volCompareC]
    positivity
  refine ⟨connectionDifferenceH2NormBound (E := E) (I := I) (M := M) gBase Λ,
    Real.sqrt_nonneg _, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3
  have hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v :=
    fun x v => hEq.2 x (Set.mem_univ x) v
  have hpt₀ := Parabolic.DeTurckRicci.RHS.uniformConnectionDifferenceZero (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1
  have hpt₁ := Parabolic.DeTurckRicci.RHS.uniformConnectionDifferenceOne (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1 hjet2
  have hpt₂ := Parabolic.DeTurckRicci.RHS.uniformConnectionDifferenceTwo (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1 hjet2 hjet3
  have hpt₀' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 0) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 0
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤ C₀ := by
    simpa only [C₀, A₀, R₁, Parabolic.DeTurckRicci.RHS.connectionDifferenceZeroSqC, hDim, Nat.cast_ofNat] using hpt₀
  have hpt₁' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 1) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 1
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤ C₁ := by
    simpa only [C₁, A₁, R₁, R₂, Parabolic.DeTurckRicci.RHS.connectionDifferenceOneSqC, hDim, Nat.cast_ofNat] using hpt₁
  have hpt₂' : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 2) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 2
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)).toSection x) ≤ C₂ := by
    simpa only [C₂, A₂, R₁, R₂, R₃, Parabolic.DeTurckRicci.RHS.connectionDifferenceTwoC, hDim, Nat.cast_ofNat] using hpt₂
  have hvol := (volumeReal_cross (I := I) (M := M) gBase g₀ hEq).1
  have hvolV :
      ((riemannianVolumeMeasure (I := I) (M := M) g₀) Set.univ).toReal ≤ V := by
    simpa only [V] using hvol
  have hnorm₀ :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 0
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 ≤ C₀ * V := by
    refine (Integration.L2.Tensor.norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 1 (2 + 0)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 0
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)) C₀ ?_).trans ?_
    · exact hpt₀'
    · exact mul_le_mul_of_nonneg_left hvolV hC₀
  have hnorm₁ :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 1
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 ≤ C₁ * V := by
    refine (Integration.L2.Tensor.norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 1 (2 + 1)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 1
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)) C₁ ?_).trans ?_
    · exact hpt₁'
    · exact mul_le_mul_of_nonneg_left hvolV hC₁
  have hnorm₂ :
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 2
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2 ≤ C₂ * V := by
    refine (Integration.L2.Tensor.norm_le_of_pointwise_fiberNormSq_bound_rs
      (I := I) (M := M) g₀ 1 (2 + 2)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 2
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)) C₂ ?_).trans ?_
    · exact hpt₂'
    · exact mul_le_mul_of_nonneg_left hvolV hC₂
  let f : ℕ → ℝ := fun j =>
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) gBase g₀)‖ ^ 2
  change (∑ j ∈ Finset.range 3, f j) ≤
    connectionDifferenceH2NormBound (E := E) (I := I) (M := M) gBase Λ ^ 2
  have hf₀ : f 0 ≤ C₀ * V := by simpa only [f] using hnorm₀
  have hf₁ : f 1 ≤ C₁ * V := by simpa only [f] using hnorm₁
  have hf₂ : f 2 ≤ C₂ * V := by simpa only [f] using hnorm₂
  calc
    ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 := by
      norm_num [Finset.sum_range_succ]
    _ ≤ C₀ * V + C₁ * V + C₂ * V :=
      add_le_add (add_le_add hf₀ hf₁) hf₂
    _ = (C₀ + C₁ + C₂) * V := by ring
    _ = connectionDifferenceH2NormBound (E := E) (I := I) (M := M) gBase Λ ^ 2 := by
      change (C₀ + C₁ + C₂) * V = Real.sqrt ((C₀ + C₁ + C₂) * V) ^ 2
      rw [Real.sq_sqrt (mul_nonneg (add_nonneg (add_nonneg hC₀ hC₁) hC₂) hV)]

end DifferentialGeometry.Analysis.Sobolev

end
