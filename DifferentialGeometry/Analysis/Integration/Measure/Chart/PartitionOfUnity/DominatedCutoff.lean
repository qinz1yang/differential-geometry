module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
public import DifferentialGeometry.Analysis.Calculus.SmoothStretch

@[expose] public section

noncomputable section

open Bundle Manifold Set Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Integral
namespace Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace dominatedCutoffProfile

@[simp] theorem _root_.DifferentialGeometry.Analysis.smoothStep.zero : DifferentialGeometry.Analysis.smoothStep 0 = 0 := by
  unfold DifferentialGeometry.Analysis.smoothStep
  have h : (4 : ℝ) * 0 - 1 ≤ 0 := by norm_num
  exact Real.smoothTransition.zero_of_nonpos h

theorem _root_.DifferentialGeometry.Analysis.smoothStep.le_one (t : ℝ) : DifferentialGeometry.Analysis.smoothStep t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem _root_.DifferentialGeometry.Analysis.smoothStep.le_four_mul {t : ℝ} (ht : 0 ≤ t) : DifferentialGeometry.Analysis.smoothStep t ≤ 4 * t := by
  by_cases h : t ≤ 1/4
  · rw [DifferentialGeometry.Analysis.smoothStep_of_le h]
    linarith
  · have h' : (1 : ℝ)/4 < t := lt_of_not_ge h
    have h1 : (1 : ℝ) < 4 * t := by linarith
    have h2 : DifferentialGeometry.Analysis.smoothStep t ≤ 1 := Analysis.smoothStep.le_one t
    linarith

end dominatedCutoffProfile

theorem exists_chartAtlasPOU_dominated_cutoff
    [T2Space M] [SigmaCompactSpace M]
    (α : M) :
    ∃ (χ : C^∞⟮I, M; ℝ⟯) (K : ℝ) (ε : ℝ), 0 < K ∧ 0 < ε ∧
      (∀ x : M, 0 ≤ χ x ∧ χ x ≤ K * (chartAtlasPOU I M α : M → ℝ) x) ∧
      (∀ x : M, ((chartAtlasPOU I M α : M → ℝ) x ≥ ε) → χ x = 1) ∧
      tsupport (χ : M → ℝ) ⊆ tsupport (chartAtlasPOU I M α : M → ℝ) := by
  classical
  set ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α with hρ_def
  have hρ_contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ : M → ℝ) := ρ.contMDiff
  have hχ_contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => DifferentialGeometry.Analysis.smoothStep ((ρ : M → ℝ) x)) :=
    DifferentialGeometry.Analysis.contDiff_smoothStep.comp_contMDiff hρ_contMDiff
  refine ⟨⟨fun x => DifferentialGeometry.Analysis.smoothStep ((ρ : M → ℝ) x), hχ_contMDiff⟩,
          4, 1/2, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro x
    refine ⟨?_, ?_⟩
    · exact DifferentialGeometry.Analysis.smoothStep_nonneg _
    · have hρ_nonneg : 0 ≤ (ρ : M → ℝ) x := by
        exact (chartAtlasPOU I M).nonneg α x
      exact Analysis.smoothStep.le_four_mul hρ_nonneg
  · intro x hx
    exact DifferentialGeometry.Analysis.smoothStep_of_ge hx
  · have h_zero : DifferentialGeometry.Analysis.smoothStep 0 = 0 := Analysis.smoothStep.zero
    have h_subset : tsupport (DifferentialGeometry.Analysis.smoothStep ∘ (ρ : M → ℝ)) ⊆
        tsupport (ρ : M → ℝ) :=
      tsupport_comp_subset h_zero (ρ : M → ℝ)
    exact h_subset

end Measure
end Integral
end DifferentialGeometry
