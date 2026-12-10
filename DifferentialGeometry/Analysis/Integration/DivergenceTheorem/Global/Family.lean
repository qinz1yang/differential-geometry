module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Family

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_smul_laplacian_sub_eq_zero_family
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (t : ℝ) :
    ∫ x, (f x * ΔG (I := I) (g_fam t) ⟨_, hh⟩ x -
            h x * ΔG (I := I) (g_fam t) ⟨_, hf⟩ x)
        ∂(riemannianMeasureFamily (I := I) (M := M) g_fam t) = 0 := by
  rw [riemannianMeasureFamily_def]
  exact Green.green_second_integral_smul_laplacian_sub_eq_zero (I := I) (g_fam t) hf hh



end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
