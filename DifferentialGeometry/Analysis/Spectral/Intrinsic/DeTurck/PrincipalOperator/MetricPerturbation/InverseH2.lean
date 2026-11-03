module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecificLimits.Normed
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.H2
public import DifferentialGeometry.Analysis.Calculus.Inverse.NeumannSeries
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.H2

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

abbrev InverseH2.metricH2 (g : SmoothRiemannianMetric I M) :=
  DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g

abbrev InverseH2.rank4H2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 4 (2 : ℝ)

abbrev InverseH2.rank4End (g : SmoothRiemannianMetric I M) :=
  InverseH2.rank4H2 (I := I) (M := M) g →L[ℝ] InverseH2.rank4H2 (I := I) (M := M) g

private local instance InverseH2.rank4EndNorm
    (g : SmoothRiemannianMetric I M) :
    NormedAddCommGroup (InverseH2.rank4End (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance InverseH2.rank4EndSpace
    (g : SmoothRiemannianMetric I M) :
    NormedSpace ℝ (InverseH2.rank4End (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedSpace

private lemma inv_add_le_two
    {R : Type*} [NormedRing R] [CompleteSpace R]
    (B : R) (hnorm1 : ‖(1 : R)‖ ≤ 1)
    (hhalf : ‖B‖ ≤ (1 : ℝ) / 2) :
    ‖Ring.inverse (1 + B)‖ ≤ 2 := by
  have hcorr := Analysis.Calculus.norm_inverse_one_add_sub_one_le B hnorm1 hhalf
  calc
    ‖Ring.inverse (1 + B)‖ =
        ‖(Ring.inverse (1 + B) - 1) + 1‖ := by
      congr 1
      abel
    _ ≤ ‖Ring.inverse (1 + B) - 1‖ + ‖(1 : R)‖ :=
      norm_add_le _ _
    _ ≤ 2 * ‖B‖ + 1 := add_le_add hcorr hnorm1
    _ ≤ 2 := by linarith

noncomputable def inverseMetricPerturbationCorrectionH2
    (g : SmoothRiemannianMetric I M)
    (T : InverseH2.metricH2 (I := I) (M := M) g) :
    InverseH2.rank4End (I := I) (M := M) g :=
  Ring.inverse (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T) - 1

theorem inverseMetricPerturbationCorrectionH2_mul
    (g : SmoothRiemannianMetric I M)
    (T : InverseH2.metricH2 (I := I) (M := M) g)
    (hT : ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ < 1) :
    (1 + inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T) *
        (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T) = 1 := by
  let B := metricPerturbationOperatorH2 (I := I) (M := M) g T
  have hneg : ‖-B‖ < 1 := by
    simpa only [norm_neg, B] using hT
  have hu : IsUnit (1 + B) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -B) hneg
    simpa only [sub_neg_eq_add] using h
  rw [inverseMetricPerturbationCorrectionH2]
  change (1 + (Ring.inverse (1 + B) - 1)) * (1 + B) = 1
  have hone : 1 + (Ring.inverse (1 + B) - 1) =
      Ring.inverse (1 + B) := by
    abel
  rw [hone]
  exact Ring.inverse_mul_cancel (1 + B) hu

theorem exists_inverseMetricPerturbationCorrectionH2_norm_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ T : InverseH2.metricH2 (I := I) (M := M) g, ‖T‖ ≤ ρ →
        ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ ≤ (1 : ℝ) / 2 ∧
          ‖inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T‖ ≤ C * ‖T‖ := by
  obtain ⟨C₀, hC₀, hpert⟩ :=
    metricPerturbationOperatorH2_norm_bound (I := I) (M := M) hDim g
  let ρ : ℝ := (2 * (C₀ + 1))⁻¹
  let C : ℝ := 2 * C₀
  have hden : 0 < 2 * (C₀ + 1) := by
    positivity
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T hT
  have hCrho : C₀ * ρ ≤ (1 : ℝ) / 2 := by
    dsimp only [ρ]
    rw [mul_inv_le_iff₀ hden]
    nlinarith
  have hsmall :
      ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ ≤ (1 : ℝ) / 2 := by
    calc
      _ ≤ C₀ * ‖T‖ := hpert T
      _ ≤ C₀ * ρ := mul_le_mul_of_nonneg_left hT hC₀
      _ ≤ _ := hCrho
  refine ⟨hsmall, ?_⟩
  calc
    ‖inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T‖ ≤
        2 * ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ := by
      have hnorm1 :
          ‖(1 : InverseH2.rank4End (I := I) (M := M) g)‖ ≤ 1 := by
        change ‖ContinuousLinearMap.id ℝ
          (InverseH2.rank4H2 (I := I) (M := M) g)‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
      exact Analysis.Calculus.norm_inverse_one_add_sub_one_le
        (metricPerturbationOperatorH2 (I := I) (M := M) g T) hnorm1 hsmall
    _ ≤ 2 * (C₀ * ‖T‖) :=
      mul_le_mul_of_nonneg_left (hpert T) (by norm_num)
    _ = C * ‖T‖ := by
      dsimp only [C]
      ring

theorem exists_inverseMetricPerturbationCorrectionH2_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ T U : InverseH2.metricH2 (I := I) (M := M) g,
        ‖T‖ ≤ ρ → ‖U‖ ≤ ρ →
          ‖inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T -
              inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g U‖ ≤
            C * ‖T - U‖ := by
  obtain ⟨C₀, hC₀, hpert⟩ :=
    metricPerturbationOperatorH2_norm_bound (I := I) (M := M) hDim g
  let ρ : ℝ := (2 * (C₀ + 1))⁻¹
  let C : ℝ := 4 * C₀
  have hden : 0 < 2 * (C₀ + 1) := by
    positivity
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hCrho : C₀ * ρ ≤ (1 : ℝ) / 2 := by
    dsimp only [ρ]
    rw [mul_inv_le_iff₀ hden]
    nlinarith
  have hsmall :
      ∀ T : InverseH2.metricH2 (I := I) (M := M) g, ‖T‖ ≤ ρ →
        ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ ≤ (1 : ℝ) / 2 := by
    intro T hT
    calc
      _ ≤ C₀ * ‖T‖ := hpert T
      _ ≤ C₀ * ρ := mul_le_mul_of_nonneg_left hT hC₀
      _ ≤ _ := hCrho
  have hnorm1 :
      ‖(1 : InverseH2.rank4End (I := I) (M := M) g)‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℝ
      (InverseH2.rank4H2 (I := I) (M := M) g)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U hT hU
  have hhalfT := hsmall T hT
  have hhalfU := hsmall U hU
  have hltT :
      ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ < 1 :=
    hhalfT.trans_lt (by norm_num)
  have hltU :
      ‖metricPerturbationOperatorH2 (I := I) (M := M) g U‖ < 1 :=
    hhalfU.trans_lt (by norm_num)
  have hunitT :
      IsUnit (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T) := by
    have h := isUnit_one_sub_of_norm_lt_one
      (x := -metricPerturbationOperatorH2 (I := I) (M := M) g T) (by
        simpa only [norm_neg] using hltT)
    simpa only [sub_neg_eq_add] using h
  have hunitU :
      IsUnit (1 + metricPerturbationOperatorH2 (I := I) (M := M) g U) := by
    have h := isUnit_one_sub_of_norm_lt_one
      (x := -metricPerturbationOperatorH2 (I := I) (M := M) g U) (by
        simpa only [norm_neg] using hltU)
    simpa only [sub_neg_eq_add] using h
  have hinvT :
      ‖Ring.inverse
          (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T)‖ ≤ 2 :=
    inv_add_le_two
      (metricPerturbationOperatorH2 (I := I) (M := M) g T) hnorm1 hhalfT
  have hinvU :
      ‖Ring.inverse
          (1 + metricPerturbationOperatorH2 (I := I) (M := M) g U)‖ ≤ 2 :=
    inv_add_le_two
      (metricPerturbationOperatorH2 (I := I) (M := M) g U) hnorm1 hhalfU
  have hmid :
      ‖(1 + metricPerturbationOperatorH2 (I := I) (M := M) g U) -
          (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T)‖ ≤
        C₀ * ‖T - U‖ := by
    calc
      _ = ‖metricPerturbationOperatorH2 (I := I) (M := M) g U -
          metricPerturbationOperatorH2 (I := I) (M := M) g T‖ := by
        congr 1
        abel
      _ = ‖metricPerturbationOperatorH2 (I := I) (M := M) g (U - T)‖ := by
        rw [map_sub]
      _ = ‖metricPerturbationOperatorH2 (I := I) (M := M) g (T - U)‖ := by
        have hsub : U - T = -(T - U) := by abel
        rw [hsub, map_neg, norm_neg]
      _ ≤ C₀ * ‖T - U‖ := hpert (T - U)
  have hcorr :
      inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T -
          inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g U =
        Ring.inverse (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T) -
          Ring.inverse (1 + metricPerturbationOperatorH2 (I := I) (M := M) g U) := by
    rw [inverseMetricPerturbationCorrectionH2, inverseMetricPerturbationCorrectionH2]
    abel
  rw [hcorr, Ring.inverse_sub_inverse
    (show IsUnit (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T) ↔
        IsUnit (1 + metricPerturbationOperatorH2 (I := I) (M := M) g U) from
      ⟨fun _ => hunitU, fun _ => hunitT⟩)]
  let X : InverseH2.rank4End (I := I) (M := M) g :=
    Ring.inverse (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T)
  let Y : InverseH2.rank4End (I := I) (M := M) g :=
    (1 + metricPerturbationOperatorH2 (I := I) (M := M) g U) -
      (1 + metricPerturbationOperatorH2 (I := I) (M := M) g T)
  let Z : InverseH2.rank4End (I := I) (M := M) g :=
    Ring.inverse (1 + metricPerturbationOperatorH2 (I := I) (M := M) g U)
  have hX : ‖X‖ ≤ 2 := by
    simpa only [X] using hinvT
  have hY : ‖Y‖ ≤ C₀ * ‖T - U‖ := by
    simpa only [Y] using hmid
  have hZ : ‖Z‖ ≤ 2 := by
    simpa only [Z] using hinvU
  change ‖X * Y * Z‖ ≤ C * ‖T - U‖
  calc
    _ ≤ ‖X * Y‖ * ‖Z‖ :=
      norm_mul_le (X * Y) Z
    _ ≤ (‖X‖ * ‖Y‖) * ‖Z‖ :=
      mul_le_mul_of_nonneg_right
        (norm_mul_le X Y)
        (norm_nonneg _)
    _ ≤ (2 * ‖Y‖) * ‖Z‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
        (norm_nonneg _)
    _ ≤ (2 * (C₀ * ‖T - U‖)) * ‖Z‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hY (by norm_num))
        (norm_nonneg _)
    _ ≤ (2 * (C₀ * ‖T - U‖)) * 2 := by
      exact mul_le_mul_of_nonneg_left hZ
        (mul_nonneg (by norm_num) (mul_nonneg hC₀ (norm_nonneg _)))
    _ = C * ‖T - U‖ := by
      dsimp only [C]
      ring

end DifferentialGeometry.RicciFlow.IntrinsicSpectral

end
