module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Energy.Absorption
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Solution.Pointwise
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.Absorption

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Solution

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def IsAdaptedBackgroundLowRegularitySolution (g₀ g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters) {T : ℝ} (hT : 0 < T)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ) : Prop :=
  IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap ∧
    Energy.HasGalerkinEnergyThreeBoundBackground (I := I) (M := M) g₀ g_bg Ctop₂ Kr2 Kr1 Kcap ∧
    ∃ A B : ℝ, Energy.HasEnergyLadderAbsorptionConstantsBackground (I := I) (M := M) g₀ g_bg A B ∧
      Ctop₂ * Kcap ≤ A ∧ Kr2 + Kr1 ≤ B ∧
      ∃ ε : ℝ, 0 < ε ∧
        A * (K.threshold / (1 - K.threshold) ^ 2) +
          B * LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize + ε < 1

namespace IsAdaptedBackgroundLowRegularitySolution

variable {g₀ g_bg : SmoothRiemannianMetric I M} {K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters}
  {T Rcap Ctop₂ Kr2 Kr1 Kcap : ℝ} {hT : 0 < T} {hT1 : T ≤ 1}
  {u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
    ((1 : ℕ) : ℝ) T}
  {gforce : timeL2
    (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}

theorem toIsBackgroundLowRegularitySolution
    (h : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    LowRegularity.Uniform.Bounds.IsBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K
      (And.left h).bounds hT u gforce :=
  (And.left h).solve

theorem toHasGalerkinEnergyThreeBoundBackground
    (h : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    Energy.HasGalerkinEnergyThreeBoundBackground (I := I) (M := M) g₀ g_bg Ctop₂ Kr2 Kr1 Kcap :=
  h.2.1

theorem exists_absorption_constants_and_margin
    (h : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ A B : ℝ, Energy.HasEnergyLadderAbsorptionConstantsBackground (I := I) (M := M) g₀ g_bg A B ∧
      Ctop₂ * Kcap ≤ A ∧ Kr2 + Kr1 ≤ B ∧
      ∃ ε : ℝ, 0 < ε ∧
        A * (K.threshold / (1 - K.threshold) ^ 2) +
          B * LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize + ε < 1 :=
  h.2.2

theorem absorb
    (h : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ ε : ℝ, 0 < ε ∧
      Ctop₂ * (Kcap * (K.threshold / (1 - K.threshold) ^ 2)) +
          Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize +
          Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize + ε < 1 := by
  obtain ⟨A, B, _hgate, hA, hB, ε, hε, hbudget⟩ := h.exists_absorption_constants_and_margin
  have hR : 0 ≤ LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize :=
    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg
      K.outer_pos K.realize_pos).le
  have hdom := Energy.energyLadder_absorption_coefficient_le hA hB h.1.threshold_nonneg hR
  exact ⟨ε, hε, by linarith only [hdom, hbudget]⟩

end IsAdaptedBackgroundLowRegularitySolution

theorem adaptedBackground_of_given
    {g₀ g_bg : SmoothRiemannianMetric I M} {K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters}
    {T Rcap : ℝ} {hT : 0 < T}
    {u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T}
    {gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (hsolve : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap)
    {A B : ℝ} (hgate : Energy.HasEnergyLadderAbsorptionConstantsBackground (I := I) (M := M) g₀ g_bg A B)
    (hbudget : ∃ ε : ℝ, 0 < ε ∧
      A * (K.threshold / (1 - K.threshold) ^ 2) +
        B * LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize + ε < 1) :
    ∃ Ctop₂ Kr2 Kr1 Kcap : ℝ,
      IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
        u gforce Rcap Ctop₂ Kr2 Kr1 Kcap := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hrung, hA, hB⟩ := hgate.2.2.1
  exact ⟨Ctop₂, Kr2, Kr1, Kcap, hsolve, hrung,
    A, B, hgate, hA, hB, hbudget⟩

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Solution

end
