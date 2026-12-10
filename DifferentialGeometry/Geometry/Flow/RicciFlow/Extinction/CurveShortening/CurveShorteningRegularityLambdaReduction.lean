module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityLambdaReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity.Defs
public import DifferentialGeometry.Analysis.Calculus.GrowthBounds

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E] [CompleteSpace E] [t2M : T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
variable {B : RicciBackground (I := I) (M := M) D a b}

def curveShorteningRegularityLambdaEstimateAt (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ lambda δ r₀ : ℝ) (A : ℕ → ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
    ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ →
      c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        r ≤ c.length B.family.metric lambda tstar →
        (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
          c.arcLength B.family.metric lambda p q tstar = r →
          c.arcTotalCurvature B.family.metric lambda p q tstar ≤ δ) →
        ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + δ * r ^ 2 →
          c.normSq B.family.metric lambda
            (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x t ≤
              A m * (t - tstar) ^ (-((m : ℤ) + 1))

def curveShorteningRegularityLambdaUniformEstimate (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ δ r₀ : ℝ) (A : ℕ → ℝ) : Prop :=
  ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
    curveShorteningRegularityLambdaEstimateAt B L₀ Θ₀ lambda δ r₀ A

def CurveShorteningRegularityLambdaFrontier (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) : Prop :=
  ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
    0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
      curveShorteningRegularityLambdaUniformEstimate B L₀ Θ₀ δ r₀ A

theorem curveShorteningRegularityLambdaUniformEstimate_iff_raw
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ δ r₀ : ℝ) (A : ℕ → ℝ) :
    curveShorteningRegularityLambdaUniformEstimate B L₀ Θ₀ δ r₀ A ↔
      (∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
        ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
          ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
            c.length B.family.metric lambda a ≤ L₀ →
            c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
            ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ →
              r ≤ c.length B.family.metric lambda tstar →
              (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
                c.arcLength B.family.metric lambda p q tstar = r →
                c.arcTotalCurvature B.family.metric lambda p q tstar ≤ δ) →
              ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + δ * r ^ 2 →
                c.normSq B.family.metric lambda
                  (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda))
                  x t ≤ A m * (t - tstar) ^ (-((m : ℤ) + 1))) :=
  Iff.rfl

theorem curveShorteningRegularityLambda_estimateAt_mono
    (B : RicciBackground (I := I) (M := M) D a b) {L₀ Θ₀ lambda δ r₀ : ℝ} {A : ℕ → ℝ}
    (h : curveShorteningRegularityLambdaEstimateAt B L₀ Θ₀ lambda δ r₀ A)
    {δ' r₀' : ℝ} {A' : ℕ → ℝ} (hδ : δ' ≤ δ) (hr : r₀' ≤ r₀) (hA : ∀ m, A m ≤ A' m) :
    curveShorteningRegularityLambdaEstimateAt B L₀ Θ₀ lambda δ' r₀' A' := by
  intro T haT hTb J hJ c hc hlen hcurv tstar htstar r hrpos hrle hlenr harc m x t htJ
    htstar_lt_t hwin
  have harc' : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
      c.arcLength B.family.metric lambda p q tstar = r →
      c.arcTotalCurvature B.family.metric lambda p q tstar ≤ δ :=
    fun p q hpq hpq1 heq => (harc p q hpq hpq1 heq).trans hδ
  have hwin' : t ≤ tstar + δ * r ^ 2 := by
    have h : δ' * r ^ 2 ≤ δ * r ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg r)
    linarith only [hwin, h]
  have hmain := h T haT hTb J hJ c hc hlen hcurv tstar htstar r hrpos (le_trans hrle hr)
    hlenr harc' m x t htJ htstar_lt_t hwin'
  exact hmain.trans (mul_le_mul_of_nonneg_right (hA m)
    (zpow_nonneg (by linarith only [htstar_lt_t] : (0 : ℝ) ≤ t - tstar) _))

theorem curveShorteningRegularityLambdaFrontier_of_input
    {L₀ Θ₀ : ℝ} (K : CurveShorteningRegularityInput B L₀ Θ₀) :
    CurveShorteningRegularityLambdaFrontier B L₀ Θ₀ :=
  ⟨K.delta, K.radius, K.coefficient, K.delta_pos, K.delta_lt_one, K.radius_pos, K.radius_le_one,
    K.coefficient_pos, K.product⟩

theorem curveShorteningRegularityLambdaFrontier_exists_uniformEstimate {L₀ Θ₀ : ℝ}
    (h : CurveShorteningRegularityLambdaFrontier B L₀ Θ₀) :
    ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
        curveShorteningRegularityLambdaUniformEstimate B L₀ Θ₀ δ r₀ A := h

theorem curveShorteningRegularityLambdaFrontier_of_exists_uniformEstimate {L₀ Θ₀ : ℝ}
    (h : ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
        curveShorteningRegularityLambdaUniformEstimate B L₀ Θ₀ δ r₀ A) :
    CurveShorteningRegularityLambdaFrontier B L₀ Θ₀ := h

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
