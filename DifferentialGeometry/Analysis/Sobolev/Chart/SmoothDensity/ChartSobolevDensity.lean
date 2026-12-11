module

public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.TransitionDiffeo
public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.Defs

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

namespace Chart.SmoothDensity

variable {d : ℕ}

local notation "EucD" => EuclideanSpace ℝ (Fin d)

variable [NeZero d]

theorem _root_.DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder.wkpNorm_comp_le
    {kmax : ℕ}
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {Ω Ω' : Set EucD} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (Φ : ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder d Ω Ω' kmax)
    (k : ℕ) (hk : k ≤ kmax)
    {u : EucD → ℝ} (hu : Sobolev.Euclidean.MemWkp (d := d) k p u Ω')
    (hu_compactSupport : HasCompactSupport u)
    (hu_support : tsupport u ⊆ Ω') :
    Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p (fun x => u (Φ.toFun x)) Ω ≤
      ENNReal.ofReal (Φ.wkpCompositionConstant k p) *
        Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p u Ω' := by
  have hd : d ≠ 0 := NeZero.ne d
  have h_omega₀ : ∀ (j : ℕ), j < k + 1 → ¬ j ≤ k → False := by
    intro j hj hnot
    omega
  have h_omega₁ : ∀ ⦃j : ℕ⦄, j < 0 + 1 → ¬ j < k + 1 → False := by
    intro j hj hnot
    omega
  have hderiv : ∀ i ≤ k, ∀ x : EucD, ‖iteratedFDeriv ℝ i Φ.toFun x‖ ≤ Φ.derivBound :=
    fun i hi x => Φ.iter_deriv_bounded_at i (hi.trans hk) x
  have h := (Sobolev.Euclidean.wkpNorm_comp_le_of_bounded_derivatives_with_constant
    hΩ hΩ' Φ.deriv_bound_pos Φ.jacobian_lower_bound_pos Φ.toFun_smooth hderiv
    Φ.bijOn.injOn Φ.bijOn.image_eq Φ.jacobian_lower hp_one hp_top
    hu hu_compactSupport hu_support).2
  simpa [ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder.wkpCompositionConstant,
    Sobolev.Euclidean.wkpCompositionConstantOfBounds, ChartTransition.TransitionDiffeo.SmoothDiffeoBoundedAtOrder.derivBoundMaxOne] using h

end Chart.SmoothDensity

namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma chartPushed_chartPullback_self
    [T2Space M] [SigmaCompactSpace M]
    (α : M) (χ : EuclN → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushed (I := I) (M := M)
        (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α
        (chartPullback I α χ) y =
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) ((extChartAt I α).symm (toEuclidean.symm y)) *
      χ y :=
  chartPushed_chartPullback_apply_of_mem (I := I) (M := M)
    (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M) α χ hy

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
